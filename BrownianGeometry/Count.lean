import BrownianGeometry.SupportMap

/-!
# The normalization of the signed count

Choose a start by normalized area independently of the motion.
Discard the trial when the closed disk fails to fit. For sufficiently
small radii no such trial can cross the given polygonal path.
-/

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal

namespace BrownianGeometry
namespace Jordan
noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {e : ℂ ≃ₜ ℂ} {y z : ℂ}

def trials (μ : Measure W) (e : ℂ ≃ₜ ℂ) : Measure (ℂ × W) :=
  (volume (region e))⁻¹ • (volume.restrict (region e)).prod μ

theorem area_pos (e : ℂ ≃ₜ ℂ) : 0 < (volume (region e)).toReal :=
  ENNReal.toReal_pos ((isOpen_region e).measure_pos volume ⟨_,origin_mem e⟩).ne'
    (bounded_region e).measure_lt_top.ne

theorem trials_probability (μ : Measure W) [IsProbabilityMeasure μ] (e : ℂ ≃ₜ ℂ) :
    IsProbabilityMeasure (trials μ e) := by
  haveI : IsFiniteMeasure (volume.restrict (region e)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (bounded_region e).measure_lt_top⟩
  constructor
  rw [trials,Measure.smul_apply,smul_eq_mul,← univ_prod_univ,Measure.prod_prod,
    Measure.restrict_apply_univ,measure_univ,mul_one]
  exact ENNReal.inv_mul_cancel ((isOpen_region e).measure_pos volume ⟨_,origin_mem e⟩).ne'
    (bounded_region e).measure_lt_top.ne

theorem trials_rectangle (e : ℂ ≃ₜ ℂ) (μ : Measure W) [IsProbabilityMeasure μ]
    {D : Set ℂ} (hd : MeasurableSet D) (A : Set W) :
    trials μ e (D ×ˢ A) = volume (D ∩ region e) / volume (region e) * μ A := by
  haveI : IsFiniteMeasure (volume.restrict (region e)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact (bounded_region e).measure_lt_top⟩
  rw [trials,Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.restrict_apply hd,
    div_eq_mul_inv,← mul_assoc,mul_comm (volume _ )⁻¹]

open Classical in
def retained (X : ℝ → W → ℂ) (p : Walk (region e) y z) (r : ℝ) (w : ℂ × W) :=
  if closedBall w.1 r ⊆ region e then p.score (rightArc e) X r w else 0

private theorem agrees_score (X : ℝ → W → ℂ) (p : Walk (region e) y z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), retained X p r = p.score (rightArc e) X r := by
  induction p with
  | edge z t b hb hi =>
    let f := fun a : ℝ => z + a • (t : ℂ)
    have hc : IsCompact (f '' Icc 0 b) := isCompact_Icc.image (by unfold f; fun_prop)
    obtain ⟨δ,hd,hδ⟩ := hc.exists_cthickening_subset_open (isOpen_region e) (image_subset_iff.mpr hi)
    filter_upwards [Ioc_mem_nhdsGT (half_pos hd)] with r hr
    have fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ region e := by
      intro a ha
      refine (closedBall_subset_closedBall (by linarith [hr.2] : 2*r ≤ δ)).trans ?_
      exact (closedBall_subset_cthickening (mem_image_of_mem f ha) δ).trans hδ
    funext w
    unfold retained
    split
    · rfl
    next hx =>
      have ze : Edge.crossing z t b r (w.1,direction X r w.2) = 0 :=
        indicator_of_notMem (mt (Edge.clear z t b r fit) hx) _
      change 0 = Edge.crossing z t b r (w.1,direction X r w.2) * _
      rw [ze,zero_mul]
  | join p q hp hq =>
    filter_upwards [hp,hq] with r hr hs
    funext w
    rw [Walk.score_join,Pi.add_apply,← hr,← hs]
    unfold retained
    rw [Walk.score_join,Pi.add_apply]
    split <;> simp

/-- The expected signed count with uniform starting point, as on page 2. -/
def Counts (μ : Measure W) (X : ℝ → W → ℂ) (e : ℂ ≃ₜ ℂ) (v : ℂ → ℝ) : Prop :=
  ∀ y ∈ region e, ∀ z ∈ region e, ∀ p : Walk (region e) y z,
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      v z - v y = 4 * (volume (region e)).toReal / r^2 *
        (∫ w, retained X p r w ∂trials μ e)

omit [IsProbabilityMeasure μ] in
theorem CrossingMap.counts (g : CrossingMap μ X e) :
    Counts μ X e (Complex.im ∘ g.H) := by
  intro y hy z hz p
  filter_upwards [g.gain hy hz p,agrees_score X p] with r gain agree
  rw [Function.comp_apply,Function.comp_apply,gain,agree,trials,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul]
  have area := (area_pos e).ne'
  field_simp

omit [IsProbabilityMeasure μ] in
theorem Counts.unique {u v : ℂ → ℝ} (hu : Counts μ X e u) (hv : Counts μ X e v) :
    ∃ c : ℝ, ∀ z ∈ region e, v z = u z + c := by
  refine ⟨v (e.symm 0) - u (e.symm 0),fun z hz => ?_⟩
  have hx := origin_mem e
  obtain ⟨p⟩ := Walk.between (isOpen_region e) (connected_region e) hx hz
  obtain ⟨r,h₁,h₂⟩ := ((hu _ hx _ hz p).and (hv _ hx _ hz p)).exists
  linarith [h₁.trans h₂.symm]

theorem signed_count (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ) :
    IsProbabilityMeasure (trials μ e) ∧
    ∃ H, BijOn H (region e) verticalStrip ∧ (∀ z ∈ region e, DifferentiableAt ℂ H z) ∧
      (∀ z, (H z).re = arcProbability μ X (region e) (rightArc e) z) ∧
      Counts μ X e (Complex.im ∘ H) ∧
      ∀ v, Counts μ X e v → ∃ c : ℝ, ∀ z ∈ region e, v z = (H z).im + c := by
  obtain ⟨g⟩ := crossing_map e h
  exact ⟨trials_probability μ e, g.H, g.bijective h,g.strip.diff,g.probability,g.counts,
    fun _ hv => g.counts.unique hv⟩


end
end Jordan
end BrownianGeometry
