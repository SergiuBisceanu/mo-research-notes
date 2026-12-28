import BrownianGeometry.Markov
import BrownianGeometry.Exit
import BrownianGeometry.Stopping
import Mathlib.MeasureTheory.Function.FactorsThrough

open Set Metric MeasureTheory Topology Filter
open scoped NNReal ENNReal

/-!
# Exit location as a measurable function of the start and the increments

On the subspace of continuous increments, each observation of the translated
path is measurable for the cylinder σ-algebra. Apply the exit-point theorem
there, then extend through the inclusion of that subspace by measurable
factorization. The continuous subspace itself need not be a cylinder event.
-/

namespace BrownianGeometry

noncomputable section

private abbrev ExitInput := {p : ℂ × PlanarTrajectory // Continuous p.2}

private def translated (t : ℝ) (p : ℂ × PlanarTrajectory) : ℂ :=
  p.1 + p.2 t.toNNReal

private def rawExit (Ω : Set ℂ) (p : ℂ × PlanarTrajectory) : ℂ :=
  translated (exitTime Ω (fun s ↦ translated s p)) p

private theorem extend_exit {Ω : Set ℂ} (ho : IsOpen Ω) :
    ∃ f : ℂ × PlanarTrajectory → ℂ, Measurable f ∧
      (fun p : ExitInput ↦ rawExit Ω p.val) = f ∘ Subtype.val := by
  let X := fun t (p : ExitInput) ↦ translated t p.val
  have hz : Measurable (fun p : ExitInput ↦ p.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hb (t : ℝ≥0) : Measurable (fun p : ExitInput ↦ p.val.2 t) :=
    (measurable_pi_apply t).comp (measurable_snd.comp measurable_subtype_coe)
  have ha : Adapted (⊤ : Filtration ℝ (inferInstance : MeasurableSpace ExitInput)) X :=
    fun t ↦ (hz.add (hb t.toNNReal)).stronglyMeasurable
  have hc (p : ExitInput) : ContinuousOn (fun s ↦ X s p) (Ici 0) :=
    (continuous_const.add (p.property.comp continuous_real_toNNReal)).continuousOn
  exact Measurable.exists_eq_measurable_comp
    (f := @Subtype.val _ (fun p : ℂ × PlanarTrajectory ↦ Continuous p.2))
    (measurable_exitPoint ho ha hc)

open Classical in
/-- The first exit of the translated path. On a continuous path that
    never exits, the time is zero by the convention of exitTime. -/
def domainHit (Ω : Set ℂ) : ℂ × PlanarTrajectory → ℂ :=
  if ho : IsOpen Ω then (extend_exit ho).choose else rawExit Ω

theorem measurable_domainHit {Ω : Set ℂ} (ho : IsOpen Ω) : Measurable (domainHit Ω) := by
  rw [domainHit, dif_pos ho]
  exact (extend_exit ho).choose_spec.1

theorem domainHit_eq {Ω : Set ℂ} (ho : IsOpen Ω) {z : ℂ} {b : ℝ → ℂ}
    (hb : ContinuousOn b (Ici 0)) :
    domainHit Ω (z, fun t : ℝ≥0 ↦ b t) = z + b (exitTime Ω (fun s ↦ z + b s)) := by
  let p : ExitInput :=
    ⟨(z, fun t ↦ b t), hb.comp_continuous NNReal.continuous_coe fun t ↦ t.2⟩
  have eq (s : ℝ) (hs : 0 ≤ s) : translated s p.val = z + b s := by
    change z + b s.toNNReal = z + b s
    rw [Real.toNNReal_of_nonneg hs]
    rfl
  have time : exitTime Ω (fun s ↦ translated s p.val) = exitTime Ω (fun s ↦ z + b s) := by
    unfold exitTime
    congr 1
    ext s
    by_cases hs : 0 ≤ s
    · simp [eq s hs]
    · simp [hs]
  rw [domainHit, dif_pos ho]
  refine (congrFun (extend_exit ho).choose_spec.2 p).symm.trans ?_
  change rawExit Ω p.val = _
  rw [rawExit, time]
  exact eq _ (exitTime_nonneg _ _)

end
end BrownianGeometry
