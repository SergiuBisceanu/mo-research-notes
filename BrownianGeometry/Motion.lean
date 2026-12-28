import BrownianGeometry.Stopping
import BrownianGeometry.Rotation
import BrownianGeometry.Markov

/-! # The source of a uniform step

The model below lists deterministic-time assumptions for a standard planar
motion from zero on a complete filtered space with sample rotations.
Neither optional stopping nor invariance at random times is assumed.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}

/-- Symmetric realization of a planar Brownian motion. The filtration is
complete. Isotropy is expressed by rotations on the underlying space. -/
structure PlanarMotion (F : Filtration ℝ m) (μ : Measure W) (X : ℝ → W → ℂ) : Prop where
  complete : KnowsNullEvents F μ
  adapted : Adapted F X
  paths : ∀ᵐ w ∂μ, ContinuousOn (fun s => X s w) (Ici 0) ∧ X 0 w = 0
  gaussian : HorizontalMarginals μ X 0
  rotations : Isotropic μ X
  stationary : ∀ t ≥ 0, μ.map (restart X (fun _ => t)) = μ.map (trajectory X)
  independent : ∀ t ≥ 0, Indep (F t)
    (MeasurableSpace.comap (restart X (fun _ => t)) inferInstance) μ

namespace PlanarMotion

variable [IsProbabilityMeasure μ]

theorem uniform_hit (h : PlanarMotion F μ X) {R : ℝ} (pos : 0 < R)
    (a : ℂ) {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ w, f (a + hit X R w) ∂μ) = circleAverage f a R := by
  refine h.rotations.first_step h.gaussian h.paths pos ?_ a hf hb
  apply h.gaussian.measurable_exitPoint h.complete isOpen_ball h.adapted
    (h.paths.mono fun _ hw => hw.1) (R := R)
  intro z hz
  exact (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)

variable {T : W → ℝ} {D : Type*} [MeasurableSpace D] {Y : W → D}

/-- Randomize the starting time and all data observed up to it. -/
theorem joint (h : PlanarMotion F μ X) (stop : IsStoppingTime F T)
    (nn : ∀ w, 0 ≤ T w) (past : Measurable[stop.measurableSpace] Y) :
    μ.map (fun w => (Y w, restart X T w)) =
      (μ.map Y).prod (μ.map (trajectory X)) := by
  obtain ⟨hl, hi⟩ := strong_markov_real stop nn
    (fun t _ => ((h.adapted t).mono (F.le t)).measurable)
    (h.paths.mono fun _ hw => hw.1) h.stationary h.independent
  have hm : Measurable Y := past.mono stop.measurableSpace_le le_rfl
  rw [← hl.map_eq, ← indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hl.aemeasurable_fst]
  exact (Indep_iff _ _ μ).mpr fun a b ha hb =>
    (Indep_iff _ _ μ).mp hi a b (past.comap_le a ha) hb

theorem restart_test (h : PlanarMotion F μ X) (stop : IsStoppingTime F T)
    (nn : ∀ w, 0 ≤ T w) (past : Measurable[stop.measurableSpace] Y)
    {g : D × PlanarTrajectory → ℂ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ z, ‖g z‖ ≤ M) :
    (∫ w, g (Y w, restart X T w) ∂μ) =
      ∫ w, ∫ w', g (Y w, trajectory X w') ∂μ ∂μ := by
  have hm : Measurable Y := past.mono stop.measurableSpace_le le_rfl
  have ha : Measurable (trajectory X) :=
    measurable_pi_lambda _ fun s => ((h.adapted s).mono (F.le s)).measurable
  have ht := (strong_markov_real stop nn
    (fun t _ => ((h.adapted t).mono (F.le t)).measurable)
    (h.paths.mono fun _ hw => hw.1) h.stationary h.independent).1.aemeasurable_fst
  have hi : Integrable g ((μ.map Y).prod (μ.map (trajectory X))) :=
    (integrable_const M).mono' hg.aestronglyMeasurable (ae_of_all _ hb)
  rw [← integral_map (hm.aemeasurable.prodMk ht) hg.aestronglyMeasurable,
    h.joint stop nn past, integral_prod _ hi, integral_map hm.aemeasurable
    hi.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with w
  exact integral_map ha.aemeasurable
    ((hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

/-- An observation after a random circle step. The function J evaluates
a first hit on a trajectory. Only its measurability and its agreement on
the original motion are needed here. -/
theorem random_step (h : PlanarMotion F μ X) (stop : IsStoppingTime F T)
    (nn : ∀ w, 0 ≤ T w) {C : W → ℂ} (center : Measurable[stop.measurableSpace] C)
    {r : W → ℝ} (radius : Measurable[stop.measurableSpace] r) (pos : ∀ᵐ w ∂μ, 0 < r w)
    {J : ℝ × PlanarTrajectory → ℂ} (hJ : Measurable J)
    (same : ∀ R > 0, ∀ᵐ w ∂μ, J (R, trajectory X w) = hit X R w)
    {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ w, f (C w + J (r w, restart X T w)) ∂μ) =
      ∫ w, circleAverage f (C w) (r w) ∂μ := by
  let g := fun z : (ℂ × ℝ) × PlanarTrajectory => f (z.1.1 + J (z.1.2, z.2))
  have hg : Measurable g := by unfold g; fun_prop
  have eq := h.restart_test stop nn (center.prodMk radius) hg (fun _ => hb _)
  refine eq.trans (integral_congr_ae ?_)
  filter_upwards [pos] with w hw
  refine Eq.trans ?_ (h.uniform_hit hw (C w) hf hb)
  apply integral_congr_ae
  filter_upwards [same _ hw] with u hu
  simp [g, hu]

end PlanarMotion
end BrownianGeometry
