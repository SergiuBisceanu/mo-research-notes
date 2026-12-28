import BrownianGeometry.RegressionProjection

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! Brownian realization of the two circles and of the exact density
on page 3. No conditional expectations or angular symmetry laws are
postulated. -/

variable {A : Set ℂ} {z : ℂ}

/-- The retained-step indicator for the path started at z. -/
def arcMark (Ω A : Set ℂ) (z : ℂ) (X : ℝ → W → ℂ) (w : W) : ℝ :=
  A.indicator (fun _ => 1) (domainHit Ω (z, trajectory X w))

namespace PlanarMotion

lemma prob_measurable (h : PlanarMotion F μ X) (ho : IsOpen Ω) (ha : MeasurableSet A) :
    Measurable (arcProbability μ X Ω A) := by
  have hm := h.payoff_measurable ho (measurable_const (a := (1 : ℂ)) |>.indicator ha)
  rw [← h.arc_eq ho ha] at hm
  exact Complex.continuous_re.measurable.comp hm

lemma prob_bound (h : PlanarMotion F μ X) (ho : IsOpen Ω) (ha : MeasurableSet A)
    (z : ℂ) : ‖arcProbability μ X Ω A z‖ ≤ 1 := by
  rw [← Complex.norm_real, congrFun (h.arc_eq ho ha) z]
  apply payoff_bound
  exact unit_ind_bound A

lemma mark_integrable (h : PlanarMotion F μ X) (ho : IsOpen Ω) (ha : MeasurableSet A)
    (z : ℂ) : Integrable (arcMark Ω A z X) μ := by
  have hY : Measurable (arcMark Ω A z X) :=
    (measurable_const.indicator ha).comp ((measurable_domainHit ho).comp
      (measurable_const.prodMk h.trajectory_measurable))
  refine (integrable_const (1 : ℝ)).mono' hY.aestronglyMeasurable (ae_of_all _ ?_)
  intro w
  unfold arcMark
  by_cases hw : domainHit Ω (z, trajectory X w) ∈ A <;> simp [hw]

lemma mark_integral (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A) (hr : 0 < r)
    (fit : closedBall z r ⊆ Ω) {B : Set W}
    (hB : MeasurableSet[(h.stop_circleTime r).measurableSpace] B) :
    (∫ w in B, arcMark Ω A z X w ∂μ) =
      ∫ w in B, arcProbability μ X Ω A (z + r • (direction X r w : ℂ)) ∂μ := by
  have eq := h.weighted_restart ho bound hr fit (measurable_const.indicator hB)
    (unit_ind_bound B) (measurable_const.indicator ha) (unit_ind_bound A)
  have mb := (h.stop_circleTime r).measurableSpace_le B hB
  rw [integral_mul_ind B mb, integral_mul_ind B mb, ← h.arc_eq ho ha] at eq
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    unfold arcMark
    by_cases hw : domainHit Ω (z, trajectory X w) ∈ A <;> simp [hw]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (h.hit_direction hr)] with w hw
    rw [hw, Complex.real_smul]

variable [MeasurableSpace Circle] [BorelSpace Circle]

lemma radial_prob_measurable (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (ha : MeasurableSet A) (z : ℂ) (r : ℝ) :
    Measurable (fun t : Circle => arcProbability μ X Ω A (z + r • (t : ℂ))) := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  exact (h.prob_measurable ho ha).comp
    (continuous_const.add (continuous_const.smul hc)).measurable

lemma mark_conditional (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A) (hr : 0 < r)
    (le : s ≤ r) (fit : closedBall z r ⊆ Ω) :
    μ[arcMark Ω A z X | pairSigma (direction X s) (direction X r)] =ᵐ[μ]
      fun w => arcProbability μ X Ω A (z + r • (direction X r w : ℂ)) := by
  have hp := ((h.direction_observable s).mono (h.observed_earlier hr le) le_rfl).prodMk
    (h.direction_observable r)
  have hm : pairSigma (direction X s) (direction X r) ≤ m :=
    hp.comap_le.trans (h.stop_circleTime r).measurableSpace_le
  have hy : Measurable[pairSigma (direction X s) (direction X r)]
      (fun w => (direction X s w, direction X r w)) := Measurable.of_comap_le le_rfl
  have hg := (h.radial_prob_measurable ho ha z r).comp hy.snd
  have hi : Integrable (fun w => arcProbability μ X Ω A
      (z + r • (direction X r w : ℂ))) μ :=
    (integrable_const (1 : ℝ)).mono' (hg.mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ (fun _ => h.prob_bound ho ha _))
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm (h.mark_integrable ho ha z)
    (fun _ _ _ => hi.integrableOn)
    (fun B hB _ => (h.mark_integral ho bound ha hr fit (hp.comap_le B hB)).symm)
    hg.aestronglyMeasurable).symm

/-- All two-radius assumptions of the signed crossing calculation
follow from the planar motion and containment of the closed disk. -/
theorem circle_law (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (fit : closedBall z r ⊆ Ω) (t : Circle) :
    CircleLaw μ directionLaw (direction X) (normalComponent t)
      (fun u x => arcProbability μ X Ω A (z + u • (x : ℂ))) (arcMark Ω A z X) r := by
  refine ⟨projection_measurable t, projection_bound t, h.mark_integrable ho ha z,
    fun u _ => h.radial_prob_measurable ho ha z u, fun _ _ _ => h.prob_bound ho ha _,
    fun _ hu => h.direction_law hu.1, ?_⟩
  intro u hu a hu'
  exact ⟨h.direction_measurable _, h.direction_measurable _, h.direction_exchange hu'.1 hu'.2,
    h.projected_regression t hu'.1 hu'.2,
    h.mark_conditional ho bound ha hu.1 hu'.2 ((closedBall_subset_closedBall hu.2).trans fit)⟩

/-- The expected local signed crossing density for the actual Brownian
exit probability is the derivative in the right normal direction. -/
theorem chord_density (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r) (fit : closedBall z r ⊆ Ω) (t : Circle) :
    chordDensity directionLaw (normalComponent t)
      (fun u x => arcProbability μ X Ω A (z + u • (x : ℂ))) r =
      fderiv ℝ (arcProbability μ X Ω A) z (rightNormal t) := by
  have hz := fit (mem_closedBall_self hr.le)
  have hd := ((h.arc_smooth ho bound ha).contDiffAt (ho.mem_nhds hz)).differentiableAt
    (by simp)
  exact (h.circle_law ho bound ha fit t).chordDensity_eq_derivative
    ⟨hr, le_rfl⟩ hd.hasFDerivAt

end PlanarMotion

end
end BrownianGeometry
