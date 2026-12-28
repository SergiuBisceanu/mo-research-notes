import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angular mean

In polar coordinates the angular derivative equals the radial derivative
multiplied by i times the radius. Its integral over a turn vanishes. -/

open MeasureTheory Set Real Topology Filter Metric Complex

namespace BrownianGeometry
noncomputable section

namespace Angular

variable {c : ℂ} {R r : ℝ} {f : ℂ → ℂ}

def radial (f : ℂ → ℂ) (c : ℂ) (r θ : ℝ) :=
  deriv f (circleMap c r θ) * Complex.exp (θ * I)

lemma radial_deriv (θ : ℝ) (hd : DifferentiableAt ℂ f (circleMap c r θ)) :
    HasDerivAt (fun s => f (circleMap c s θ)) (radial f c r θ) r := by
  have he : HasDerivAt (fun s : ℝ => circleMap c s θ) (Complex.exp (θ * I)) r := by
    simpa [circleMap] using
      (((hasDerivAt_id r).ofReal_comp.mul_const (Complex.exp (θ * I))).const_add c)
  exact hd.hasDerivAt.comp r he

lemma angular_deriv (θ : ℝ) (hd : DifferentiableAt ℂ f (circleMap c r θ)) :
    HasDerivAt (fun t => f (circleMap c r t)) (I * r * radial f c r θ) θ := by
  refine (hd.hasDerivAt.comp θ (hasDerivAt_circleMap c r θ)).congr_deriv ?_
  rw [circleMap_zero, radial]
  ring

lemma radial_integral (hr : 0 < r)
    (hd : ∀ θ : ℝ, DifferentiableAt ℂ f (circleMap c r θ))
    (hi : IntervalIntegrable (radial f c r) volume 0 (2*π)) :
    (∫ θ in (0:ℝ)..2*π, radial f c r θ) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [mul_zero, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f (circleMap c r t)) (fun θ _ => angular_deriv _ (hd θ))
      (hi.const_mul _)]
  rw [(periodic_circleMap c r).eq, sub_self]

lemma on_disk (hs : 0 ≤ r) (hu : r ≤ R) (θ : ℝ) : circleMap c r θ ∈ closedBall c R :=
  closedBall_subset_closedBall hu (circleMap_mem_closedBall c hs θ)

lemma radius_deriv (hr : r ∈ Ioo 0 R) (hd : ∀ z ∈ closedBall c R, DifferentiableAt ℂ f z)
    (hc : ContinuousOn (deriv f) (ball c R)) :
    HasDerivAt (fun s => ∫ θ in (0:ℝ)..2*π, f (circleMap c s θ)) 0 r := by
  obtain ⟨pos,lt⟩ := hr
  let u := (r + R) / 2
  have ru : r < u := by unfold u; linarith
  have hu : u < R := by unfold u; linarith
  obtain ⟨C,hC⟩ := (isCompact_closedBall c u).exists_bound_of_continuousOn
    (hc.mono (closedBall_subset_ball hu))
  let δ := min r (u-r)
  have pd : 0 < δ := lt_min pos (sub_pos.mpr ru)
  have fit (s : ℝ) (hs : s ∈ ball r δ) (θ : ℝ) : circleMap c s θ ∈ closedBall c u := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    exact on_disk (by linarith [min_le_left r (u-r)]) (by linarith [min_le_right r (u-r)]) θ
  have inR (s : ℝ) (hs : s ∈ ball r δ) (θ : ℝ) : DifferentiableAt ℂ f (circleMap c s θ) :=
    hd _ (closedBall_subset_closedBall hu.le (fit s hs θ))
  have cont (s : ℝ) (hs : s ∈ ball r δ) : Continuous (fun θ => f (circleMap c s θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (inR s hs θ).continuousAt.comp (continuous_circleMap c s).continuousAt
  have dc : Continuous (radial f c r) :=
    (hc.comp_continuous (continuous_circleMap c r)
      (fun θ => closedBall_subset_ball hu (fit _ (mem_ball_self pd) θ))).mul
      (by fun_prop)
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ => f (circleMap c s θ)) (F' := radial f c)
    (μ := volume) (a := 0) (b := 2*π) (bound := fun _ => C) pd
    ((eventually_mem_set.mpr (ball_mem_nhds r pd)).mono
      (fun s hs => (cont s hs).aestronglyMeasurable))
    ((cont _ (mem_ball_self pd)).intervalIntegrable _ _)
    dc.aestronglyMeasurable
    (ae_of_all _ (fun θ _ s hs => by
      simpa [radial, norm_mul] using hC _ (fit s hs θ)))
    intervalIntegrable_const
    (ae_of_all _ (fun θ _ s hs => radial_deriv θ (inR _ hs θ)))
  exact hh.2.congr_deriv (radial_integral pos (inR _ (mem_ball_self pd)) hh.1)


lemma angular_continuous (hf : ContinuousOn f (closedBall c R)) :
    ContinuousOn (fun s => ∫ θ in (0:ℝ)..2*π, f (circleMap c s θ)) (Icc 0 R) := by
  let g := fun s : Icc (0:ℝ) R => fun θ => f (circleMap c s.1 θ)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp_continuous (f := fun p : (Icc (0:ℝ) R) × ℝ => circleMap c p.1.1 p.2)
      (by unfold circleMap; fun_prop) (fun p => on_disk p.1.2.1 p.1.2.2 _)
  have he := continuous_parametric_integral_of_continuous (μ := volume) hc
    (isCompact_Icc (a := 0) (b := 2*π))
  apply continuousOn_iff_continuous_restrict.mpr
  simp only [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)]
  simpa only [integral_Icc_eq_integral_Ioc] using he

end Angular

/-- The angular mean of a complex C¹ function on a closed disk.
The radial derivative vanishes after angular integration. Continuity
then gives equality of the means at the two endpoint radii. -/
theorem angular_mean {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (h : ∀ z ∈ closedBall c |R|, ContDiffAt ℂ 1 f z) : circleAverage f c R = f c := by
  have hd : ∀ z ∈ closedBall c |R|, DifferentiableAt ℂ f z :=
    fun z hz => (h z hz).differentiableAt_one
  have hf : ContinuousOn f (closedBall c |R|) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hi : ContDiffOn ℂ 1 f (ball c |R|) :=
    fun z hz => (h z (ball_subset_closedBall hz)).contDiffWithinAt
  have hc := (hi.deriv_of_isOpen isOpen_ball (m := 0) (by simp)).continuousOn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℂ)) (abs_nonneg R) (Angular.angular_continuous hf)
    (fun _ hr => Angular.radius_deriv hr hd hc) intervalIntegrable_const
  have eq := sub_eq_zero.mp (he.symm.trans intervalIntegral.integral_zero)
  rw [← circleAverage_abs_radius, ← circleAverage_zero (f := f) (c := c)]
  rw [circleAverage_def, circleAverage_def, eq]

end
end BrownianGeometry
