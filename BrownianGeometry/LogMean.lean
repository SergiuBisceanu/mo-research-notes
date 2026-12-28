import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! # The angular mean of log distance

On a disk missing the pole, divide the displacement by its value at
the center. The quotient lies within distance one of one. Its principal
logarithm therefore gives a single smooth branch on a larger open disk.
Taking the real part of its angular mean gives the log distance identity.
-/

open Filter MeasureTheory Metric Set Real Topology

namespace BrownianGeometry

/-- Only the angular mean theorem for continuously differentiable maps
on a neighbourhood of this closed disk is needed. -/
theorem log_distance_circle {b z : ℂ} {s : ℝ} (outside : b ∉ closedBall z |s|)
    (mean : ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → closedBall z |s| ⊆ U →
      (∀ u ∈ U, ContDiffAt ℂ 1 f u) → circleAverage f z s = f z) :
    circleAverage (fun u => log ‖u - b‖) z s = log ‖z - b‖ := by
  have far : |s| < ‖z - b‖ := by
    rwa [← dist_eq_norm,dist_comm,← not_le,← mem_closedBall]
  have nz : z - b ≠ 0 := norm_pos_iff.mp ((abs_nonneg s).trans_lt far)
  let U := ball z ‖z - b‖
  let Q := fun u : ℂ => (u - b) / (z - b)
  let G := fun u : ℂ => Complex.log (Q u) + ↑(log ‖z - b‖)
  have fit : closedBall z |s| ⊆ U := closedBall_subset_ball far
  have right (u : ℂ) (hu : u ∈ U) : Q u ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,show Q u - 1 = (u - z) / (z - b) by
      unfold Q
      rw [← div_self nz, ← sub_div, sub_sub_sub_cancel_right]]
    rw [norm_div,div_lt_one (norm_pos_iff.mpr nz),← dist_eq_norm]
    exact hu
  have smooth (u : ℂ) (hu : u ∈ U) : ContDiffAt ℂ 1 G u := by
    have q : ContDiffAt ℂ 1 Q u := (contDiffAt_id.sub contDiffAt_const).div_const _
    exact ((Complex.contDiffAt_log (right _ hu)).comp u q).add contDiffAt_const
  have eq : EqOn (Complex.reCLM ∘ G) (fun u => log ‖u - b‖) U := by
    intro u hu
    have n : u - b ≠ 0 := fun h =>
      Complex.slitPlane_ne_zero (right _ hu) (by simp only [Q,h,zero_div])
    simp only [Function.comp_apply,Complex.reCLM_apply,G,Complex.add_re,Complex.log_re,
      Complex.ofReal_re,Q,norm_div,Real.log_div (norm_ne_zero_iff.mpr n)
        (norm_ne_zero_iff.mpr nz),sub_add_cancel]
  have integrable : CircleIntegrable G z s :=
    (continuousOn_of_forall_continuousAt
      (fun _ hu => (smooth _ (fit (sphere_subset_closedBall hu))).continuousAt)).circleIntegrable'
  rw [← circleAverage_congr_sphere (eq.mono (sphere_subset_closedBall.trans fit)),
    Complex.reCLM.circleAverage_comp_comm integrable,mean isOpen_ball fit smooth]
  exact eq (fit (mem_closedBall_self (abs_nonneg s)))

/-- Annular form, with the two inequalities written out so that this
module is independent of the probabilistic stopping argument. -/
theorem annulusLog_circle_of_mean {b z : ℂ} {r R s : ℝ} (hr : 0 < r)
    (fit : closedBall z |s| ⊆ {u : ℂ | r < ‖u - b‖ ∧ ‖u - b‖ < R})
    (mean : ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → closedBall z |s| ⊆ U →
      (∀ u ∈ U, ContDiffAt ℂ 1 f u) → circleAverage f z s = f z) :
    circleAverage (fun u => log ‖u - b‖) z s = log ‖z - b‖ := by
  refine log_distance_circle (fun hb => ?_) mean
  have pos := hr.trans (fit hb).1
  simp at pos

/-- Version accepting the angular mean theorem in derivative form. -/
theorem annulusLog_circle_of_angular {b z : ℂ} {r R s : ℝ} (hr : 0 < r)
    (fit : closedBall z |s| ⊆ {u : ℂ | r < ‖u - b‖ ∧ ‖u - b‖ < R})
    (mean : ∀ {f : ℂ → ℂ}, (∀ u ∈ closedBall z |s|, DifferentiableAt ℂ f u) →
      ContinuousOn (deriv f) (ball z |s|) → circleAverage f z s = f z) :
    circleAverage (fun u => log ‖u - b‖) z s = log ‖z - b‖ := by
  refine annulusLog_circle_of_mean hr fit ?_
  intro U f _ sub hc
  refine mean (fun u hu => (hc u (sub hu)).differentiableAt le_rfl) ?_
  intro u hu
  have sm := hc u (sub (ball_subset_closedBall hu))
  have ct := (sm.fderiv_right (m := 0) (by simp)).continuousAt
  exact (ct.clm_apply (continuousAt_const (y := (1 : ℂ)))).continuousWithinAt

end BrownianGeometry
