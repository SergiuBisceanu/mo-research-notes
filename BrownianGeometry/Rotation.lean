import BrownianGeometry.Exit
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Rotational invariance and finite circle exits. -/
open MeasureTheory Metric Set Real Topology Filter

namespace BrownianGeometry

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]

/-- Rotational invariance of the driving paths, expressed by
measure-preserving rotations of the sample space. -/
def Isotropic (μ : Measure W) (B : ℝ → W → ℂ) : Prop :=
  ∀ θ : ℝ, ∃ g : W → W, MeasurePreserving g μ μ ∧
    ∀ᵐ w ∂μ, ∀ t ≥ 0, B t (g w) = (Circle.exp θ : ℂ) * B t w

noncomputable def hit (B : ℝ → W → ℂ) (R : ℝ) (w : W) : ℂ :=
  B (exitTime (ball 0 R) (fun t => B t w)) w

omit [MeasurableSpace W] in
theorem hit_rotates {B : ℝ → W → ℂ} {θ : ℝ} {w w' : W} (R : ℝ)
    (rot : ∀ t ≥ 0, B t w' = (Circle.exp θ : ℂ) * B t w)
    (ht : 0 ≤ exitTime (ball 0 R) (fun t => B t w)) :
    hit B R w' = (Circle.exp θ : ℂ) * hit B R w := by
  have he : exitTime (ball 0 R) (fun t => B t w') =
      exitTime (ball 0 R) (fun t => B t w) := by
    unfold exitTime
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_compl_iff, mem_ball, dist_zero_right]
    by_cases h : 0 ≤ t
    · simp [rot t h]
    · simp [h]
  unfold hit
  rw [he, rot _ ht]

private theorem angular_average (f : ℂ → ℂ) (a : ℂ) {R : ℝ} {y : ℂ} (h : ‖y‖ = R) :
    (2 * π)⁻¹ • (∫ θ in 0..2*π, f (a + (Circle.exp θ : ℂ) * y)) =
    circleAverage f a R := by
  rw [circleAverage_eq_integral_add (Complex.arg y)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [circleMap]
  rw [← h, Complex.ofReal_add, add_mul, Complex.exp_add, Circle.coe_exp,
    mul_left_comm (↑‖y‖ : ℂ), Complex.norm_mul_exp_arg_mul_I]

theorem Isotropic.first_step {B : ℝ → W → ℂ}
    (iso : Isotropic μ B) (hB : HorizontalMarginals μ B 0)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => B t w) (Ici 0) ∧ B 0 w = 0)
    {R : ℝ} (pos : 0 < R) (hm : Measurable (hit B R)) (a : ℂ)
    {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ w, f (a + hit B R w) ∂μ) = circleAverage f a R := by
  have he := hB.exit_ae isOpen_ball (mem_ball_self pos) hc
    (R := R) (fun z hz => (Complex.abs_re_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hz).le))
  have hs : ∀ᵐ w ∂μ, ‖hit B R w‖ = R := by
    filter_upwards [he] with w h
    have hm' : hit B R w ∈ frontier (ball 0 R) := h.2.1
    rwa [frontier_ball _ pos.ne', mem_sphere, dist_zero_right] at hm'
  let F := fun w θ => f (a + (Circle.exp θ : ℂ) * hit B R w)
  have heq (θ : ℝ) : (∫ w, F w θ ∂μ) = ∫ w, f (a + hit B R w) ∂μ := by
    obtain ⟨g, hg, hr⟩ := iso θ
    have hf' : Measurable (fun w => f (a + hit B R w)) :=
      hf.comp (measurable_const.add hm)
    calc
      _ = ∫ w, f (a + hit B R (g w)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hr, he] with w hw hx
        dsimp only [F]
        rw [hit_rotates R hw hx.1.le]
      _ = _ := by
        have h := integral_map (μ := μ) hg.measurable.aemeasurable
          (hf'.aestronglyMeasurable (μ := μ.map g))
        rw [hg.map_eq] at h
        exact h.symm
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hme : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry
      apply hf.comp
      fun_prop
    exact (integrable_const M).mono' hme.aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have h := integral_integral_swap hi
  simp_rw [heq] at h
  have hp : 0 < 2 * π := by positivity
  calc
    _ = (2 * π)⁻¹ • (∫ _ : ℝ, (∫ w, f (a + hit B R w) ∂μ) ∂ν) := by
      rw [integral_const]
      have hv : ν.real univ = 2 * π := by simp [ν, Real.volume_real_Ioc, hp.le]
      rw [hv, inv_smul_smul₀ hp.ne']
    _ = ∫ w, (2 * π)⁻¹ • (∫ θ, F w θ ∂ν) ∂μ := by rw [← h, integral_smul]
    _ = ∫ _ : W, circleAverage f a R ∂μ := by
      apply integral_congr_ae
      filter_upwards [hs] with w hw
      have ha := angular_average f a hw
      rw [intervalIntegral.integral_of_le hp.le] at ha
      exact ha
    _ = _ := by simp

end BrownianGeometry
