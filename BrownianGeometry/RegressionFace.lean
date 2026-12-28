import BrownianGeometry.RegressionRetained

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! # Balance on a face
The boundary count of a counterclockwise face is one if the step leaves
the face and minus one if it enters. In these variables the claim holds
for any measurable face separated by twice the step length from the
complement. -/

variable {A D : Set ℂ} {z : ℂ}

/-- The net outward crossing of a face, weighted by the actual exit. -/
def faceCount (Ω A D : Set ℂ) (r : ℝ) (X : ℝ → W → ℂ) (p : ℂ × W) :=
  flux D (fun v : Circle => r • (v : ℂ)) (p.1, direction X r p.2) * arcMark Ω A p.1 X p.2

namespace PlanarMotion

section
variable [MeasurableSpace Circle] [BorelSpace Circle]

lemma uniform_arc_average (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r) (fit : closedBall z r ⊆ Ω) :
    (∫ v, arcProbability μ X Ω A (z + r • (v : ℂ)) ∂directionLaw) =
      arcProbability μ X Ω A z := by
  have he := h.retained_direction ho bound ha hr fit
    (measurable_const (a := (1 : ℝ))) (fun _ => by simp)
  simp only [one_mul] at he
  rw [← he]
  let Y := fun w => domainHit Ω (z, trajectory X w)
  have hy : Measurable Y :=
    (measurable_domainHit ho).comp (measurable_const.prodMk h.trajectory_measurable)
  have eq : arcMark Ω A z X = (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext w
    unfold arcMark
    by_cases hw : domainHit Ω (z, trajectory X w) ∈ A <;> simp [Y, hw]
  rw [eq, integral_indicator_const _ (hy ha), smul_eq_mul, mul_one]
  rfl

end

lemma face_integrable (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hd : MeasurableSet D) (r : ℝ) :
    Integrable (faceCount Ω A D r X) ((volume.restrict Ω).prod μ) := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bound.measure_lt_top⟩
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have mf : Measurable (D.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hd
  have hm : Measurable (faceCount Ω A D r X) := by
    have mv : Measurable (fun p : ℂ × W => (direction X r p.2 : ℂ)) :=
      hc.measurable.comp ((h.direction_measurable _).comp measurable_snd)
    refine ((mf.comp measurable_fst).sub (mf.comp
      (measurable_fst.add (measurable_const.smul mv)))).mul ?_
    exact (measurable_const.indicator ha).comp ((measurable_domainHit ho).comp
      (measurable_fst.prodMk (h.trajectory_measurable.comp measurable_snd)))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  by_cases hx : p.1 ∈ D <;>
    by_cases hy : p.1 + r • (direction X r p.2 : ℂ) ∈ D <;>
    by_cases hp : domainHit Ω (p.1, trajectory X p.2) ∈ A <;>
    simp [faceCount, flux, arcMark, hx, hy, hp, -Complex.real_smul]

theorem face_balance (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hd : MeasurableSet D) (hr : 0 < r)
    (fit : ∀ a ∈ D, closedBall a (2*r) ⊆ Ω) :
    (∫ p, faceCount Ω A D r X p ∂(volume.restrict Ω).prod μ) = 0 := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  let d := fun v : Circle => r • (v : ℂ)
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have md : Measurable d := (continuous_const.smul hc).measurable
  have cd (x : ℂ) (v : Circle) (hx : x ∈ D ∨ x + d v ∈ D) :
      closedBall x r ⊆ Ω := by
    rcases hx with hx | hx
    · exact (closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans (fit x hx)
    · intro u hu
      apply fit _ hx
      apply mem_closedBall.mpr
      refine (dist_triangle u x _).trans ?_
      have he : dist x (x + d v) = r := by
        simp [d, dist_eq_norm, Real.norm_of_nonneg hr.le]
      linarith [mem_closedBall.mp hu]
  have sub : D ⊆ Ω := fun x hx => fit x hx (mem_closedBall_self (by positivity))
  have mh := h.prob_measurable ho ha
  have bh := h.prob_bound ho ha
  have mf : Measurable (D.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hd
  have mg : Measurable (flux D d) :=
    (mf.comp measurable_fst).sub (mf.comp (measurable_fst.add (md.comp measurable_snd)))
  have bg (p : ℂ × Circle) : ‖flux D d p‖ ≤ 1 := by
    by_cases hx : p.1 ∈ D <;> by_cases hy : p.1 + d p.2 ∈ D <;> simp [flux, hx, hy]
  let f := fun p : ℂ × Circle => flux D d p * arcProbability μ X Ω A (p.1 + d p.2)
  have eq (x : ℂ) : (∫ w, faceCount Ω A D r X (x,w) ∂μ) =
      ∫ v, f (x,v) ∂directionLaw := by
    by_cases hx : closedBall x r ⊆ Ω
    · exact h.retained_direction ho bound ha hr hx
        (mg.comp (measurable_const.prodMk measurable_id)) (fun v => bg (x,v))
    · have zero (v : Circle) : flux D d (x,v) = 0 := by
        obtain ⟨nx, ny⟩ := not_or.mp (mt (cd x v) hx)
        simp [flux, nx, ny]
      change (∫ w, flux D d (x, direction X r w) * arcMark Ω A x X w ∂μ) = _
      simp [zero, f]
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bound.measure_lt_top⟩
  have hi : Integrable f ((volume.restrict Ω).prod directionLaw) := by
    have hmf : Measurable f :=
      mg.mul (mh.comp (measurable_fst.add (md.comp measurable_snd)))
    refine (integrable_const (1 : ℝ)).mono' hmf.aestronglyMeasurable (ae_of_all _ ?_)
    intro p
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bg _)).trans (bh _)
  rw [integral_prod _ (h.face_integrable ho bound ha hd r)]
  simp_rw [eq]
  rw [← integral_prod f hi, Measure.restrict_prod_eq_prod_univ,
    ← integral_indicator (ho.measurableSet.prod MeasurableSet.univ)]
  refine Eq.trans ?_ (flux_integral_zero (area := volume) (ν := directionLaw) hd
    (bound.subset sub).measure_lt_top.ne mh bh md (fun x hx =>
      h.uniform_arc_average ho bound ha hr
        ((closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans (fit x hx))))
  apply integral_congr_ae
  filter_upwards with p
  by_cases hx : p.1 ∈ Ω
  · rw [indicator_of_mem (show p ∈ Ω ×ˢ (univ : Set Circle) from ⟨hx, mem_univ _⟩)]
  · have no : ¬ (p.1 ∈ D ∨ p.1 + d p.2 ∈ D) :=
      fun hp => hx (cd _ _ hp (mem_closedBall_self hr.le))
    obtain ⟨nx, ny⟩ := not_or.mp no
    simp [hx, flux, nx, ny]

end PlanarMotion

end
end BrownianGeometry
