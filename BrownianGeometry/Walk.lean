import BrownianGeometry.Angular
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sampling by first exits from disks

Given uniform transitions in the source, the bounded complex moments on
a target disk can be evaluated without a Brownian time change.
-/

open Filter Metric Set MeasureTheory Real Topology

namespace BrownianGeometry

variable {W : Type*} [MeasurableSpace W] {μ : Measure W}

/-- A walk inside the preimage of a disk. The step law only specifies
uniform sampling on circles in the source. -/
structure SourceWalk (μ : Measure W) (U : Set ℂ) (a : ℂ) (x : ℕ → W → ℂ)
    (r : ℕ → W → ℝ) : Prop where
  start : ∀ᵐ w ∂μ, x 0 w = a
  measurable : ∀ n, Measurable (x n)
  inside : ∀ n, ∀ᵐ w ∂μ, closedBall (x n w) |r n w| ⊆ U
  step : ∀ n (f : ℂ → ℂ), ContinuousOn f U → (∃ C, ∀ z ∈ U, ‖f z‖ ≤ C) →
    (∫ w, f (x (n+1) w) ∂μ) = ∫ w, circleAverage f (x n w) (r n w) ∂μ

variable {U : Set ℂ} {a : ℂ} {x : ℕ → W → ℂ} {r : ℕ → W → ℝ}

theorem SourceWalk.average [IsProbabilityMeasure μ] (hw : SourceWalk μ U a x r)
    {f : ℂ → ℂ} (hd : ∀ z ∈ U, ContDiffAt ℂ 1 f z)
    (hbound : ∃ C, ∀ z ∈ U, ‖f z‖ ≤ C) (n : ℕ) :
    (∫ w, f (x n w) ∂μ) = f a := by
  induction n with
  | zero =>
    rw [integral_congr_ae (g := fun _ => f a) (hw.start.mono fun _ h => congrArg f h)]
    simp
  | succ n ih =>
    rw [hw.step n f (fun z hz => (hd z hz).continuousAt.continuousWithinAt) hbound, ← ih]
    apply integral_congr_ae
    filter_upwards [hw.inside n] with w hs
    exact angular_mean fun z hz => hd z (hs hz)

/-- Start at a and stop at first contact with a circle about H a.
For the source walk, the stopped values are a limit, with no derivative
condition at the endpoint. All strictly positive complex moments vanish. -/
theorem SourceWalk.circle_moment [IsProbabilityMeasure μ] (hw : SourceWalk μ U a x r)
    {H : ℂ → ℂ} {Y : W → ℂ} {R : ℝ} (hU : MeasurableSet U)
    (hd : ∀ z ∈ U, ContDiffAt ℂ 1 H z)
    (hR : ∀ z ∈ U, ‖H z - H a‖ ≤ R)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => H (x n w)) atTop (𝓝 (Y w)))
    (k : ℕ) (hk : k ≠ 0) : (∫ w, (Y w - H a)^k ∂μ) = 0 := by
  let f := fun z => (H z - H a)^k
  have hf : ∀ z ∈ U, ContDiffAt ℂ 1 f z := fun z hz =>
    ((hd z hz).sub contDiffAt_const).pow _
  have bound : ∀ z ∈ U, ‖f z‖ ≤ R^k := by
    intro z hz
    dsimp [f]
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR z hz) _
  have hin (n : ℕ) : ∀ᵐ w ∂μ, x n w ∈ U :=
    (hw.inside n).mono fun _ h => h (mem_closedBall_self (abs_nonneg _))
  have hav (n : ℕ) : (∫ w, f (x n w) ∂μ) = 0 := by
    rw [hw.average hf ⟨_, bound⟩ n]
    simp [f, hk]
  have hc : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hm (n : ℕ) : AEStronglyMeasurable (fun w => f (x n w)) μ := by
    classical
    have hg := hc.measurable_piecewise (continuous_const (y := (0 : ℂ))).continuousOn hU
    refine (hg.comp (hw.measurable n)).aestronglyMeasurable.congr ?_
    filter_upwards [hin n] with w h
    simp [h]
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun w => (Y w - H a)^k) (fun _ => R^k) hm (integrable_const _)
    (fun n => (hin n).mono fun _ h => bound _ h)
    (hl.mono fun _ h => (h.sub_const _).pow _)
  simp_rw [hav] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end BrownianGeometry
