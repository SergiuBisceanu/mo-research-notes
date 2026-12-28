import BrownianGeometry.Payoff
import BrownianGeometry.Smoothing

open MeasureTheory Set Metric
open scoped ContDiff

namespace BrownianGeometry.PlanarMotion

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω A : Set ℂ}

/-- Smoothness of the expected payoff evaluated at first exit. -/
theorem payoff_smooth (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) {f : ℂ → ℂ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    ContDiffOn ℝ ∞ (exitPayoff μ X Ω f) Ω :=
  contDiffOn_of_circleAverage ho (h.payoff_measurable ho hf)
    (fun z _ => payoff_bound X Ω hb z) (h.payoff_circle ho bound hf hb)

/-- The horizontal coordinate in the paper. No regularity of the arc
or of the domain boundary enters the interior calculation. -/
theorem arc_smooth (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A) :
    ContDiffOn ℝ ∞ (arcProbability μ X Ω A) Ω := by
  have hc : ContDiffOn ℝ ∞ (fun z => (arcProbability μ X Ω A z : ℂ)) Ω := by
    rw [h.arc_eq ho ha]
    apply h.payoff_smooth ho bound (measurable_const.indicator ha) (M := 1)
    intro z
    by_cases hz : z ∈ A <;> simp [hz]
  exact Complex.reCLM.contDiff.comp_contDiffOn hc

end BrownianGeometry.PlanarMotion
