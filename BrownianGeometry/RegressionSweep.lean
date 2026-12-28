import BrownianGeometry.Regression
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The swept parallelogram

An edge of length b in direction t and a step of length r in direction ξ.
The first coordinate is distance along the edge, the second is the
remaining step length. Including endpoints makes the parameter rectangle
compact. The integral is unchanged by its null boundary. -/

open MeasureTheory Set Real Topology Metric
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

namespace Edge

variable (z : ℂ) (t : Circle) (b r : ℝ) (ξ : Circle)

def rectangle := Complex.measurableEquivRealProd ⁻¹' (Icc 0 b ×ˢ Icc 0 r)

lemma compact_rectangle : IsCompact (rectangle b r) :=
  isCompact_Icc.reProdIm isCompact_Icc

def frame (t ξ : Circle) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (t : ℂ) + Complex.imCLM.smulRight (ξ : ℂ)

theorem frame_apply (u : ℂ) :
    frame t ξ u = u.re • (t : ℂ) + u.im • (ξ : ℂ) := rfl

theorem frame_det : (frame t ξ).det = -normalComponent t ξ := by
  change LinearMap.det (frame t ξ).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    frame_apply, normalComponent]
  ring

def start (z : ℂ) (t : Circle) (r : ℝ) (ξ : Circle) (u : ℂ) :=
  z - r • (ξ : ℂ) + frame t ξ u

lemma end_eq (u : ℂ) : start z t r ξ u + r • (ξ : ℂ) =
    z + u.re • (t : ℂ) + u.im • (ξ : ℂ) := by
  rw [start, frame_apply]
  abel

lemma start_injective (hn : normalComponent t ξ ≠ 0) :
    Function.Injective (start z t r ξ) := by
  have hd : LinearMap.det (frame t ξ).toLinearMap ≠ 0 := by
    change (frame t ξ).det ≠ 0
    rw [frame_det]
    exact neg_ne_zero.mpr hn
  intro u v e
  apply ((frame t ξ).toLinearMap.equivOfDetNeZero hd).injective
  exact add_left_cancel e

def sweep : Set (ℂ × Circle) :=
  (fun p : ℂ × Circle => (start z t r p.2 p.1, p.2)) '' (rectangle b r ×ˢ univ)

lemma compact_sweep : IsCompact (sweep z t b r) := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  apply ((compact_rectangle _ _).prod isCompact_univ).image
  simp only [start, frame_apply]
  fun_prop

lemma mem_sweep (x : ℂ) :
    (x, ξ) ∈ sweep z t b r ↔ x ∈ start z t r ξ '' rectangle b r := by
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu, _⟩, he⟩
    change (start z t r v u, v) = (x,ξ) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨_, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u,ξ), ⟨hu, mem_univ _⟩, rfl⟩

/-- A transverse intersection contributes the sign of the right normal
projection. The quotient is zero for a parallel step. -/
def crossing (p : ℂ × Circle) : ℝ :=
  (sweep z t b r).indicator (fun q => normalComponent t q.2 / |normalComponent t q.2|) p

lemma crossing_bound (p : ℂ × Circle) : ‖crossing z t b r p‖ ≤ 1 := by
  by_cases hp : p ∈ sweep z t b r
  · rw [crossing, indicator_of_mem hp, Real.norm_eq_abs, abs_div, abs_abs]
    exact div_self_le_one _
  · simp [crossing, hp]

lemma sweep_integral (g : ℂ → ℝ) :
    (∫ x, crossing z t b r (x,ξ) * g (x + r • (ξ : ℂ))) =
      ∫ p in rectangle b r, normalComponent t ξ *
        g (z + p.re • (t : ℂ) + p.im • (ξ : ℂ)) := by
  by_cases hn : normalComponent t ξ = 0
  · simp [crossing, indicator, hn]
  let S := start z t r ξ '' rectangle b r
  have hs : MeasurableSet S :=
    ((compact_rectangle _ _).image (continuous_const.add (frame t ξ).continuous)).measurableSet
  let f := fun x => normalComponent t ξ / |normalComponent t ξ| * g (x + r • (ξ : ℂ))
  have fe (x : ℂ) : crossing z t b r (x,ξ) * g (x + r • (ξ : ℂ)) = S.indicator f x := by
    unfold crossing
    by_cases h : x ∈ S
    · rw [indicator_of_mem ((mem_sweep z t b r ξ x).mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt (mem_sweep z t b r ξ x).mp h), indicator_of_notMem h, zero_mul]
  simp_rw [fe]
  rw [integral_indicator hs]
  unfold S
  rw [
    integral_image_eq_integral_abs_det_fderiv_smul volume (compact_rectangle b r).measurableSet
      (f := start z t r ξ) (f' := fun _ => frame t ξ)
      (fun _ _ => ((frame t ξ).hasFDerivAt.const_add _).hasFDerivWithinAt)
      (start_injective z t r ξ hn).injOn f]
  apply integral_congr_ae
  filter_upwards with p
  unfold f
  rw [frame_det, abs_neg, end_eq, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (abs_ne_zero.mpr hn)]

theorem sweep_integral_coords (h : ℂ → ℝ) (hm : Measurable h)
    (hb : ∀ x, ‖h x‖ ≤ 1) :
    (∫ x, crossing z t b r (x,ξ) * h (x + r • (ξ : ℂ))) =
      ∫ a in Icc 0 b, ∫ s in Icc 0 r, normalComponent t ξ *
        h (z + a • (t : ℂ) + s • (ξ : ℂ)) := by
  let f := fun p : ℝ × ℝ => normalComponent t ξ *
    h (z + p.1 • (t : ℂ) + p.2 • (ξ : ℂ))
  have m : Measurable f := by unfold f; fun_prop
  haveI : IsFiniteMeasure ((volume.prod volume).restrict (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  have hi : IntegrableOn f (Icc 0 b ×ˢ Icc 0 r) (volume.prod volume) := by
    refine (integrable_const (1 : ℝ)).mono' m.aestronglyMeasurable (ae_of_all _ ?_)
    intro p
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (projection_bound _ _)).trans (hb _)
  rw [sweep_integral]
  refine Eq.trans ?_ (setIntegral_prod f hi)
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding f (Icc 0 b ×ˢ Icc 0 r)

end Edge

end
end BrownianGeometry
