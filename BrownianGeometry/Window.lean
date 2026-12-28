import BrownianGeometry.Payoff
import BrownianGeometry.Target
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Restarting at a circle chosen in the image

A window is an open relation between the current source point and the
increment. For a fixed starting point it specifies an ordinary exit time.
The relation lets us restart at a *new* source point even when the map has
several inverse branches. Only fixed-time coordinates of trajectories are
measurable a priori. We construct a measurable restart on the entire product
which agrees with the pathwise restart on every continuous path.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

structure Window where
  region : Set (ℂ × ℂ)
  open_region : IsOpen region
  proper : regionᶜ.Nonempty

namespace Window

def fromPoint (D : Window) (z : ℂ) := {u | (z,u) ∈ D.region}

theorem isOpen_fromPoint (D : Window) (z : ℂ) : IsOpen (D.fromPoint z) :=
  D.open_region.preimage (continuous_const.prodMk continuous_id)

abbrev State := ℂ × PlanarTrajectory

private abbrev Input := {p : State // Continuous p.2}

private def path (t : ℝ) (p : Input) : ℂ := p.val.2 t.toNNReal

private def clock (D : Window) (p : Input) : ℝ :=
  exitTime (D.fromPoint p.val.1) (fun s => path s p)

private theorem measurable_clock (D : Window) : Measurable D.clock := by
  let g (t : ℝ) (p : Input) : ℂ := ↑(infDist (p.val.1, path t p) D.regionᶜ)
  let A := {w : ℂ | 0 < w.re}
  have ho : IsOpen A := isOpen_lt continuous_const Complex.continuous_re
  have hc (p : Input) : ContinuousOn (fun s => g s p) (Ici 0) :=
    (Complex.continuous_ofReal.comp ((continuous_infDist_pt _).comp
      (continuous_const.prodMk (p.property.comp continuous_real_toNNReal)))).continuousOn
  have ha : Adapted (⊤ : Filtration ℝ (inferInstance : MeasurableSpace Input)) g := by
    intro t
    have hm : Measurable (path t) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_subtype_coe)
    exact (Complex.continuous_ofReal.measurable.comp
      ((continuous_infDist_pt _).measurable.comp
        ((measurable_fst.comp measurable_subtype_coe).prodMk hm))).stronglyMeasurable
  have eq (p : Input) : exitTime A (fun s => g s p) = D.clock p := by
    unfold clock exitTime
    congr 1
    ext t
    simp [A, g, ← infDist_pos_iff_notMem_closure D.proper,
      D.open_region.isClosed_compl.closure_eq, fromPoint]
  have h := measurable_exitTime ho ha hc
  simp_rw [eq] at h
  exact h

private theorem extend (D : Window) (u : ℝ) :
    ∃ f : State → ℂ, Measurable f ∧
      (fun p : Input => path (D.clock p + u) p) = f ∘ Subtype.val := by
  have joint := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := path) (fun p => p.property.comp continuous_real_toNNReal)
    (fun t => ((measurable_pi_apply t.toNNReal).comp
      (measurable_snd.comp measurable_subtype_coe)).stronglyMeasurable)
  exact Measurable.exists_eq_measurable_comp
    (f := @Subtype.val State (fun p => Continuous p.2))
    (joint.measurable.comp ((D.measurable_clock.add_const u).prodMk measurable_id))

def advance (D : Window) (p : State) : State :=
  let v := (D.extend 0).choose p
  (p.1 + v, fun u => (D.extend u).choose p - v)

theorem measurable_advance (D : Window) : Measurable D.advance :=
  (measurable_fst.add (D.extend 0).choose_spec.1).prodMk
    (measurable_pi_lambda _ fun t => (D.extend t).choose_spec.1.sub (D.extend 0).choose_spec.1)

theorem advance_eq (D : Window) (z : ℂ) {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0)) :
    let T := exitTime (D.fromPoint z) b
    D.advance (z, fun u : ℝ≥0 => b u) =
      (z + b T, fun u : ℝ≥0 => b (T + u) - b T) := by
  intro T
  let p : Input := ⟨(z, fun t => b t), hb.comp_continuous NNReal.continuous_coe fun t => t.2⟩
  have eq : D.clock p = T := by
    unfold clock T exitTime
    congr 1
    ext t
    by_cases ht : 0 ≤ t
    · simp [path, p, ht]
    · simp [ht]
  have eval (u : ℝ) (hu : 0 ≤ u) : (D.extend u).choose p.val = b (T+u) := by
    have h := congrFun (D.extend u).choose_spec.2 p
    change path (D.clock p + u) p = (D.extend u).choose p.val at h
    rw [← h, eq]
    change b (T + u).toNNReal = _
    rw [Real.toNNReal_of_nonneg (add_nonneg (exitTime_nonneg _ _) hu)]
    rfl
  change D.advance p.val = _
  have ev0 := eval 0 le_rfl
  rw [add_zero] at ev0
  simp only [advance, ev0, fun u : ℝ≥0 => eval u u.2]
  rfl

def samples (D : Window) (H : ℂ → ℂ) (p : State) (n : ℕ) :=
  H (D.advance^[n] p).1

theorem measurable_samples (D : Window) {H : ℂ → ℂ} (hm : Measurable H) :
    Measurable (D.samples H) :=
  measurable_pi_lambda _ fun n => hm.comp (D.measurable_advance.iterate n).fst

end Window
end
end BrownianGeometry
