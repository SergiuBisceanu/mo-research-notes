import BrownianGeometry.Markov
import BrownianGeometry.Exit
import BrownianGeometry.Stopping
import Mathlib.MeasureTheory.Function.FactorsThrough

open Set Metric MeasureTheory Topology Filter
open scoped NNReal ENNReal

/-!
# A circle hit as a measurable function of the radius and the path

A cylinder event can inspect only countably many times. Work first on the
subspace of continuous paths, where the first contact is detectable by dense
sampling on compact intervals. Factor the resulting time and position through
the inclusion into the whole path space. No measurability of the continuous
subspace itself is required.
-/

namespace BrownianGeometry

noncomputable section

private abbrev CircleInput := {p : ℝ × PlanarTrajectory // Continuous p.2}

private def observed (t : ℝ) (p : CircleInput) : ℂ := p.val.2 t.toNNReal

/-- Subtracting the radius turns a variable disk into a fixed half-plane. -/
private def gap (t : ℝ) (p : CircleInput) : ℂ := ↑(‖observed t p‖ - p.val.1)

private def firstPair (p : CircleInput) : ℝ × ℂ :=
  let t := exitTime (ball 0 p.val.1) (fun s ↦ observed s p)
  (t, observed t p)

private theorem measurable_firstPair : Measurable firstPair := by
  have hc (p : CircleInput) : Continuous (fun t ↦ observed t p) :=
    p.property.comp continuous_real_toNNReal
  have hm (t : ℝ) : Measurable (observed t) :=
    (measurable_pi_apply t.toNNReal).comp (measurable_snd.comp measurable_subtype_coe)
  have hg : Adapted (⊤ : Filtration ℝ (inferInstance : MeasurableSpace CircleInput)) gap :=
    fun t ↦ (Complex.continuous_ofReal.measurable.comp
      ((hm t).norm.sub (measurable_fst.comp measurable_subtype_coe))).stronglyMeasurable
  let L := {w : ℂ | w.re < 0}
  have openL : IsOpen L := isOpen_lt Complex.continuous_re continuous_const
  have cont (p : CircleInput) : ContinuousOn (fun t ↦ gap t p) (Ici 0) :=
    (Complex.continuous_ofReal.comp ((hc p).norm.sub continuous_const)).continuousOn
  have eq (p : CircleInput) :
      exitTime L (fun t ↦ gap t p) = exitTime (ball 0 p.val.1) (fun t ↦ observed t p) := by
    unfold exitTime
    congr 1
    ext t
    simp [gap, L, mem_ball, dist_zero_right]
  have time := measurable_exitTime openL hg cont
  simp_rw [eq] at time
  have joint :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := observed) hc (fun t ↦ (hm t).stronglyMeasurable)
  exact time.prodMk (joint.measurable.comp (time.prodMk measurable_id))

private theorem extend_firstPair :
    ∃ f : ℝ × PlanarTrajectory → ℝ × ℂ, Measurable f ∧ firstPair = f ∘ Subtype.val :=
  Measurable.exists_eq_measurable_comp (f := @Subtype.val _ (fun p : ℝ × PlanarTrajectory ↦
    Continuous p.2)) measurable_firstPair

/-- On continuous paths these are the first exit time and point in the
    convention of exitTime. The extension off that subspace is arbitrary. -/
def circleHitTime (p : ℝ × PlanarTrajectory) : ℝ := (extend_firstPair.choose p).1

def circleHit (p : ℝ × PlanarTrajectory) : ℂ := (extend_firstPair.choose p).2

theorem measurable_circleHitTime : Measurable circleHitTime :=
  extend_firstPair.choose_spec.1.fst

theorem measurable_circleHit : Measurable circleHit :=
  extend_firstPair.choose_spec.1.snd

theorem circleHitTime_eq {R : ℝ} {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0)) :
    circleHitTime (R, fun t : ℝ≥0 ↦ b t) = exitTime (ball 0 R) b := by
  let p : CircleInput :=
    ⟨(R, fun t ↦ b t), hb.comp_continuous NNReal.continuous_coe fun t ↦ t.2⟩
  have eq := congrArg Prod.fst (congrFun extend_firstPair.choose_spec.2 p).symm
  refine eq.trans ?_
  change exitTime (ball 0 R) (fun s ↦ b s.toNNReal) = exitTime (ball 0 R) b
  unfold exitTime
  congr 1
  ext s
  by_cases hs : 0 ≤ s
  · simp [max_eq_left hs]
  · simp [hs]

theorem circleHit_eq {R : ℝ} {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0)) :
    circleHit (R, fun t : ℝ≥0 ↦ b t) = b (exitTime (ball 0 R) b) := by
  let p : CircleInput :=
    ⟨(R, fun t ↦ b t), hb.comp_continuous NNReal.continuous_coe fun t ↦ t.2⟩
  have eq := congrFun extend_firstPair.choose_spec.2 p
  have he : circleHit (R, fun t : ℝ≥0 ↦ b t) = b (circleHitTime (R, fun t : ℝ≥0 ↦ b t)).toNNReal := by
    change (extend_firstPair.choose p.val).2 = b (extend_firstPair.choose p.val).1.toNNReal
    change firstPair p = extend_firstPair.choose p.val at eq
    rw [← eq]
    rfl
  rw [he, circleHitTime_eq hb, Real.toNNReal_of_nonneg (exitTime_nonneg _ _)]
  rfl

/-- The extension is an actual first hit on each continuous escaping path. -/
theorem circleHit_spec {R : ℝ} {b : PlanarTrajectory} (hb : Continuous b)
    (start : b 0 = 0) (pos : 0 < R) (escape : ∃ t, R ≤ ‖b t‖) :
    0 < circleHitTime (R, b) ∧ circleHit (R, b) = b (circleHitTime (R, b)).toNNReal ∧
      ‖circleHit (R, b)‖ = R ∧ ∀ t : ℝ≥0, ↑t < circleHitTime (R, b) → ‖b t‖ < R := by
  let c : ℝ → ℂ := fun t ↦ b t.toNNReal
  have hc : ContinuousOn c (Ici 0) := (hb.comp continuous_real_toNNReal).continuousOn
  have eq : (fun t : ℝ≥0 ↦ c t) = b := by ext t; simp [c]
  have time := circleHitTime_eq (R := R) hc
  have point := circleHit_eq (R := R) hc
  rw [eq] at time point
  obtain ⟨t, ht⟩ := escape
  have h₀ : c 0 ∈ ball 0 R := by simpa [c, start] using pos
  have he : ∃ s, 0 ≤ s ∧ c s ∉ ball 0 R :=
    ⟨t, t.2, by simpa [c, mem_ball, dist_zero_right] using ht⟩
  obtain ⟨hp, hit, inner⟩ := first_exit isOpen_ball hc h₀ he
  rw [time, point]
  rw [frontier_ball _ pos.ne', mem_sphere, dist_zero_right] at hit
  refine ⟨hp, rfl, hit, fun u hu ↦ ?_⟩
  simpa [c, mem_ball, dist_zero_right] using inner (show (u : ℝ) ∈ Ico 0 _ from ⟨u.2, hu⟩)

/-- Identify the sample with a first contact given by any other clock. -/
theorem circleHit_of_first {R t : ℝ} {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0))
    (ht : 0 ≤ t) (edge : ‖b t‖ = R) (inner : ∀ s ∈ Ico 0 t, ‖b s‖ < R) :
    circleHitTime (R, fun u : ℝ≥0 ↦ b u) = t ∧
      circleHit (R, fun u : ℝ≥0 ↦ b u) = b t := by
  have eq : exitTime (ball 0 R) b = t := by
    let E := Ici (0 : ℝ) ∩ b ⁻¹' (ball 0 R)ᶜ
    have mem : t ∈ E := ⟨ht, by simp [mem_ball, dist_zero_right, edge]⟩
    refine le_antisymm (csInf_le (show BddBelow E from ⟨0, fun _ hs ↦ hs.1⟩) mem)
      (le_csInf (show E.Nonempty from ⟨t, mem⟩) fun s hs ↦ le_of_not_gt fun h ↦ hs.2 ?_)
    simpa [mem_ball, dist_zero_right] using inner s ⟨hs.1, h⟩
  rw [circleHitTime_eq hb, circleHit_eq hb, eq]
  exact ⟨rfl, rfl⟩

/-- At a restart the radius refers to displacement from the current point.
    The local first-hit clock measures elapsed time. -/
theorem circleHit_restart {W : Type*} {B : ℝ → W → ℂ} {T : W → ℝ} {w : W}
    {R t : ℝ} (hb : ContinuousOn (fun s ↦ B s w) (Ici 0))
    (hT : 0 ≤ T w) (ht : T w ≤ t) (edge : dist (B t w) (B (T w) w) = R)
    (inner : ∀ s ∈ Ico (T w) t, dist (B s w) (B (T w) w) < R) :
    circleHitTime (R, restart B T w) = t - T w ∧
      circleHit (R, restart B T w) = B t w - B (T w) w := by
  let b := fun u ↦ B (T w + u) w - B (T w) w
  have hc : ContinuousOn b (Ici 0) :=
    (hb.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hu ↦ add_nonneg hT hu)).sub continuousOn_const
  have last : ‖b (t - T w)‖ = R := by
    simpa [b, dist_eq_norm] using edge
  have before (u) (hu : u ∈ Ico 0 (t - T w)) : ‖b u‖ < R := by
    unfold b
    rw [← dist_eq_norm]
    exact inner _ ⟨le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩
  have eq := circleHit_of_first hc (sub_nonneg.mpr ht) last before
  have endpt : b (t - T w) = B t w - B (T w) w := by simp [b]
  exact ⟨eq.1, eq.2.trans endpt⟩

end
end BrownianGeometry
