import BrownianGeometry.Regularity
import BrownianGeometry.Polarity
import BrownianGeometry.Strip

/-!
The strip exit used for all starting positions is a measurable function of
the original Brownian path. A vertical translation changes the height by
the same amount, path by path.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

def verticalStrip : Set ℂ := {z | z.re ∈ Ioo 0 1}

theorem isOpen_verticalStrip : IsOpen verticalStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

def wallLabels : Fin 3 → Set ℂ :=
  ![{z | z.re = 1}, {z | z.re = 0 ∧ 0 < z.im}, {z | z.re = 0 ∧ z.im < 0}]

theorem wallLabels_measurable (j : Fin 3) : MeasurableSet (wallLabels j) := by
  have re := Complex.continuous_re.measurable
  have im := Complex.continuous_im.measurable
  fin_cases j
  · exact measurableSet_eq_fun re measurable_const
  · exact (measurableSet_eq_fun re measurable_const).inter (measurableSet_lt measurable_const im)
  · exact (measurableSet_eq_fun re measurable_const).inter (measurableSet_lt im measurable_const)

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}

def stripExit (X : ℝ → W → ℂ) (s : ℂ) (w : W) :=
  domainHit verticalStrip (s, trajectory X w)

def stripLaw (μ : Measure W) (X : ℝ → W → ℂ) (s : ℂ) :=
  μ.map (stripExit X s)

namespace PlanarMotion

theorem stripExit_measurable (h : PlanarMotion F μ X) (s : ℂ) : Measurable (stripExit X s) :=
  (measurable_domainHit isOpen_verticalStrip).comp
    (measurable_const.prodMk h.trajectory_measurable)

theorem stripExit_eq (h : PlanarMotion F μ X) (s : ℂ) :
    ∀ᵐ w ∂μ, stripExit X s w =
      s + X (exitTime verticalStrip (fun t => s + X t w)) w :=
  h.paths.mono fun _ hw => domainHit_eq isOpen_verticalStrip hw.1

theorem stripExit_translate (h : PlanarMotion F μ X) {s t : ℂ} (st : s.re = t.re) :
    ∀ᵐ w ∂μ, (stripExit X s w).re = (stripExit X t w).re ∧
      (stripExit X s w).im - s.im = (stripExit X t w).im - t.im := by
  filter_upwards [h.stripExit_eq s, h.stripExit_eq t] with w hw hw'
  have eq : exitTime verticalStrip (fun u => s + X u w) =
      exitTime verticalStrip (fun u => t + X u w) := by
    unfold exitTime
    congr 1
    ext u
    simp [verticalStrip, st]
  rw [hw, hw', eq]
  simp [st]

end PlanarMotion
end
end BrownianGeometry
