import BrownianGeometry.Steps
import BrownianGeometry.ExitFunction
import BrownianGeometry.RestartExit

/-! # Exit probabilities are circle means

Restart the motion at the first contact with a smaller circle.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {Ω : Set ℂ} {f : ℂ → ℂ} {M : ℝ}

noncomputable def exitPayoff (μ : Measure W) (X : ℝ → W → ℂ) (Ω : Set ℂ)
    (f : ℂ → ℂ) (z : ℂ) := ∫ w, f (domainHit Ω (z, trajectory X w)) ∂μ

namespace PlanarMotion

theorem trajectory_measurable (h : PlanarMotion F μ X) : Measurable (trajectory X) :=
  measurable_pi_lambda _ fun s => ((h.adapted s).mono (F.le s)).measurable

variable [IsProbabilityMeasure μ]

theorem payoff_measurable (h : PlanarMotion F μ X) (ho : IsOpen Ω) (hf : Measurable f) :
    Measurable (exitPayoff μ X Ω f) := by
  let g := fun p : ℂ × W => f (domainHit Ω (p.1, trajectory X p.2))
  have hg : Measurable g := hf.comp ((measurable_domainHit ho).comp
    (measurable_fst.prodMk (h.trajectory_measurable.comp measurable_snd)))
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem payoff_bound (X : ℝ → W → ℂ) (Ω : Set ℂ) (hb : ∀ z, ‖f z‖ ≤ M) (z : ℂ) :
    ‖exitPayoff μ X Ω f z‖ ≤ M := by
  unfold exitPayoff
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun w => f (domainHit Ω (z, trajectory X w))) (ae_of_all _ fun _ => hb _)

theorem payoff_restart (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Ω) {T : W → ℝ} (stop : IsStoppingTime F T) (nn : ∀ w, 0 ≤ T w)
    (inside : ∀ᵐ w ∂μ, MapsTo (fun t => z + X t w) (Icc 0 (T w)) Ω) :
    exitPayoff μ X Ω f z = ∫ w, exitPayoff μ X Ω f (z + X (T w) w) ∂μ := by
  have cen : Measurable[stop.measurableSpace] (fun w => z + X (T w) w) :=
    measurable_const.add (measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) stop nn)
  have hg := hf.comp (measurable_domainHit ho)
  refine Eq.trans ?_ (h.restart_test stop nn cen hg (fun _ => hb _))
  apply integral_congr_ae
  obtain ⟨R, bd⟩ := (isBounded_iff_subset_closedBall z).mp bound
  filter_upwards [h.paths, inside, h.gaussian.escapes R] with w hw hi he
  let b := fun t => z + X t w
  let u := fun s => X (T w + s) w - X (T w) w
  have hu : ContinuousOn u (Ici 0) :=
    (hw.1.comp (continuous_const.add continuous_id).continuousOn
      (fun _ ht => add_nonneg (nn w) ht)).sub continuousOn_const
  have h₀ : b 0 ∈ Ω := by simpa [b, hw.2] using hz
  have esc : ∃ t, 0 ≤ t ∧ b t ∉ Ω := by
    obtain ⟨t, ht, out⟩ := he
    refine ⟨t, ht, fun hx => out.not_ge ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [b, dist_eq_norm] using mem_closedBall.mp (bd hx)
  have ht := exit_restart ho (show ContinuousOn b (Ici 0) from continuousOn_const.add hw.1)
    h₀ esc (nn w) hi
  have eq : (fun s => z + X (T w) w + u s) = fun s => b (T w + s) := by
    funext s
    unfold b u
    abel
  change f (domainHit Ω (z, trajectory X w)) =
    f (domainHit Ω (z + X (T w) w, restart X T w))
  have first : domainHit Ω (z, trajectory X w) = b (exitTime Ω b) :=
    domainHit_eq ho hw.1
  have second : domainHit Ω (z + X (T w) w, restart X T w) =
      (z + X (T w) w) + u (exitTime Ω (fun s => z + X (T w) w + u s)) :=
    domainHit_eq ho hu
  rw [first, second, eq, ← ht]
  congr 1
  exact (congrFun eq _).symm

theorem payoff_circle (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M)
    (z : ℂ) (R : ℝ) (pos : 0 < R) (fit : closedBall z R ⊆ Ω) :
    circleAverage (exitPayoff μ X Ω f) z R = exitPayoff μ X Ω f z := by
  let T := fun w => exitTime (ball 0 R) (fun s => X s w)
  have stop : IsStoppingTime F T := h.gaussian.stopping_exit h.complete isOpen_ball h.adapted
    (h.paths.mono fun _ hw => hw.1) (R := R)
    (fun s hs => (Complex.abs_re_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hs).le))
  rw [← h.uniform_hit pos z (h.payoff_measurable ho hf) (payoff_bound _ _ hb)]
  symm
  apply h.payoff_restart ho bound hf hb (fit (mem_closedBall_self pos.le)) stop
    (fun _ => exitTime_nonneg _ _)
  obtain ⟨L, bd⟩ := (isBounded_iff_subset_closedBall z).mp bound
  filter_upwards [h.paths, h.gaussian.escapes L] with w hw he
  let b := fun t => z + X t w
  have eq : T w = exitTime (ball z R) b := by
    unfold T exitTime
    congr 1
    ext t
    simp [b, mem_ball, dist_eq_norm]
  rw [eq]
  refine before_small_exit (b := b) (continuousOn_const.add hw.1)
    (by simp [b, hw.2]) pos ?_ fit
  obtain ⟨t, ht, out⟩ := he
  refine ⟨t, ht, fun hx => out.not_ge ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa [b, dist_eq_norm] using mem_closedBall.mp (bd hx)

end PlanarMotion

/-- The probability of exiting through A from z. -/
noncomputable def arcProbability (μ : Measure W) (X : ℝ → W → ℂ) (Ω A : Set ℂ)
    (z : ℂ) : ℝ := μ.real {w | domainHit Ω (z, trajectory X w) ∈ A}

variable [IsProbabilityMeasure μ] {A : Set ℂ}

omit [IsProbabilityMeasure μ] in
theorem PlanarMotion.arc_eq (h : PlanarMotion F μ X) (ho : IsOpen Ω) (ha : MeasurableSet A) :
    (fun z => (arcProbability μ X Ω A z : ℂ)) =
      exitPayoff μ X Ω (A.indicator (fun _ => (1 : ℂ))) := by
  funext z
  let Y := fun w => domainHit Ω (z, trajectory X w)
  have hy : Measurable Y :=
    (measurable_domainHit ho).comp (measurable_const.prodMk h.trajectory_measurable)
  change (μ.real (Y ⁻¹' A) : ℂ) = ∫ w, A.indicator (fun _ => (1 : ℂ)) (Y w) ∂μ
  have eq : (fun w => A.indicator (fun _ => (1 : ℂ)) (Y w)) =
      (Y ⁻¹' A).indicator (fun _ => (1 : ℂ)) := by
    funext w
    by_cases hw : Y w ∈ A <;> simp [hw]
  rw [eq, integral_indicator_const _ (hy ha)]
  simp

theorem PlanarMotion.arc_circle (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (z : ℂ) (R : ℝ) (pos : 0 < R) (fit : closedBall z R ⊆ Ω) :
    circleAverage (fun u => (arcProbability μ X Ω A u : ℂ)) z R =
      (arcProbability μ X Ω A z : ℂ) := by
  rw [h.arc_eq ho ha, congrFun (h.arc_eq ho ha) z]
  apply h.payoff_circle ho bound (measurable_const.indicator ha) (M := 1) _ z R pos fit
  intro u
  by_cases hu : u ∈ A <;> simp [hu]

end BrownianGeometry
