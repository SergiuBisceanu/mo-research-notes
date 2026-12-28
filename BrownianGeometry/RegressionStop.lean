import BrownianGeometry.Regularity
import BrownianGeometry.Differentials

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! The first contacts at nested radii, with testing against any bounded
observable of the past. This is the strong Markov identity used both for
the payoff at the domain boundary and for the angular moments. -/

def circleTime (X : ℝ → W → ℂ) (s : ℝ) (w : W) :=
  exitTime (ball 0 s) (fun u => X u w)

def hitAngle (X : ℝ → W → ℂ) (s : ℝ) (w : W) : AddCircle (2 * π) :=
  Complex.arg (hit X s w)

def direction (X : ℝ → W → ℂ) (s : ℝ) (w : W) := (hitAngle X s w).toCircle

namespace PlanarMotion

omit [IsProbabilityMeasure μ] in
theorem stop_circleTime (h : PlanarMotion F μ X) (s : ℝ) :
    IsStoppingTime F (circleTime X s) :=
  h.gaussian.stopping_exit h.complete isOpen_ball h.adapted
    (h.paths.mono fun _ hw => hw.1) (R := s)
    (fun z hz => (Complex.abs_re_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hz).le))

omit [IsProbabilityMeasure μ] in
theorem hit_observable (h : PlanarMotion F μ X) (s : ℝ) :
    Measurable[(h.stop_circleTime s).measurableSpace] (hit X s) :=
  measurable_nonneg_stoppedValue_ae h.complete h.adapted
    (h.paths.mono fun _ hw => hw.1) (h.stop_circleTime s) (fun _ => exitTime_nonneg _ _)

omit [IsProbabilityMeasure μ] in
theorem angle_observable (h : PlanarMotion F μ X) (s : ℝ) :
    Measurable[(h.stop_circleTime s).measurableSpace] (hitAngle X s) :=
  (AddCircle.continuous_mk' (2 * π)).measurable.comp
    (Complex.measurable_arg.comp (h.hit_observable s))

omit [IsProbabilityMeasure μ] in
theorem angle_measurable (h : PlanarMotion F μ X) (s : ℝ) : Measurable (hitAngle X s) :=
  (h.angle_observable s).mono (h.stop_circleTime s).measurableSpace_le le_rfl

omit [IsProbabilityMeasure μ] in
theorem hit_norm (h : PlanarMotion F μ X) (hs : 0 < s) :
    ∀ᵐ w ∂μ, ‖hit X s w‖ = s := by
  have he := h.gaussian.exit_ae isOpen_ball (mem_ball_self hs) h.paths
    (R := s) (fun z hz => (Complex.abs_re_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hz).le))
  filter_upwards [he] with w hw
  have hh : hit X s w ∈ frontier (ball 0 s) := hw.2.1
  rwa [frontier_ball _ hs.ne', mem_sphere, dist_zero_right] at hh

omit [IsProbabilityMeasure μ] in
theorem hit_direction (h : PlanarMotion F μ X) (hs : 0 < s) :
    ∀ᵐ w ∂μ, hit X s w = (s : ℂ) * (direction X s w : ℂ) := by
  filter_upwards [h.hit_norm hs] with w hw
  unfold direction hitAngle
  rw [AddCircle.toCircle_apply_mk, div_self (show 2 * π ≠ 0 by positivity),
    one_mul, Circle.coe_exp]
  simpa only [hw] using (Complex.norm_mul_exp_arg_mul_I (hit X s w)).symm

theorem angle_uniform (h : PlanarMotion F μ X) (hs : 0 < s) :
    μ.map (hitAngle X s) = haarAddCircle := by
  have hu := h.image_exit isOpen_ball (mem_ball_self hs) isBounded_ball
    (H := id) hs (fun _ _ => contDiffAt_id) (fun _ hz => (mem_ball.mp hz).le)
    ((h.hit_norm hs).mono fun _ hw => ⟨continuousAt_id, by simpa [hit, out] using hw⟩)
    measurable_id
  simpa [hitAngle, hit, out] using hu

theorem weighted_restart (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) {z : ℂ} (hs : 0 < s) (fit : closedBall z s ⊆ Ω)
    {D : W → ℂ} (past : Measurable[(h.stop_circleTime s).measurableSpace] D)
    {L : ℝ} (db : ∀ w, ‖D w‖ ≤ L)
    {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ w, D w * f (domainHit Ω (z, trajectory X w)) ∂μ) =
      ∫ w, D w * exitPayoff μ X Ω f (z + hit X s w) ∂μ := by
  let T := circleTime X s
  have nn (w) : 0 ≤ T w := exitTime_nonneg _ _
  have cen := past.prodMk (measurable_const (a := z) |>.add (h.hit_observable s))
  let g := fun p : (ℂ × ℂ) × PlanarTrajectory =>
    if ‖p.1.1‖ ≤ L then p.1.1 * f (domainHit Ω (p.1.2, p.2)) else 0
  have hg : Measurable g := by
    have hm := measurable_domainHit ho
    unfold g
    exact Measurable.ite (measurableSet_le measurable_fst.fst.norm measurable_const)
      (measurable_fst.fst.mul (hf.comp (hm.comp (measurable_fst.snd.prodMk measurable_snd))))
      measurable_const
  have gp (p : (ℂ × ℂ) × PlanarTrajectory) : ‖g p‖ ≤ L * M := by
    unfold g
    obtain ⟨w, _⟩ := h.paths.exists
    have hl := (norm_nonneg _).trans (db w)
    have hm := (norm_nonneg _).trans (hb 0)
    split
    · rw [norm_mul]
      exact mul_le_mul ‹_› (hb _) (norm_nonneg _) hl
    · rw [norm_zero]
      exact mul_nonneg hl hm
  refine Eq.trans ?_ ((h.restart_test (h.stop_circleTime s) nn cen hg gp).trans ?_)
  · apply integral_congr_ae
    obtain ⟨R, bd⟩ := (isBounded_iff_subset_closedBall z).mp bound
    filter_upwards [h.paths, h.gaussian.escapes R] with w hw he
    let b := fun t => z + X t w
    let u := fun t => X (T w + t) w - X (T w) w
    have hu : ContinuousOn u (Ici 0) :=
      (hw.1.comp (continuous_const.add continuous_id).continuousOn
        (fun _ ht => add_nonneg (nn w) ht)).sub continuousOn_const
    have hc : ContinuousOn b (Ici 0) := continuousOn_const.add hw.1
    have h₀ : b 0 = z := by simp [b, hw.2]
    have esc : ∃ t, 0 ≤ t ∧ b t ∉ Ω := by
      obtain ⟨t, ht, out⟩ := he
      refine ⟨t, ht, fun hx => out.not_ge ?_⟩
      refine (Complex.abs_re_le_norm _).trans ?_
      simpa [b, dist_eq_norm] using mem_closedBall.mp (bd hx)
    have ht : T w = exitTime (ball z s) b := by
      unfold T circleTime exitTime
      congr 1
      ext t
      simp [b, mem_ball, dist_eq_norm]
    have inside : MapsTo b (Icc 0 (T w)) Ω :=
      ht.symm ▸ before_small_exit hc h₀ hs esc fit
    have time := exit_restart ho hc (h₀.symm ▸ fit (mem_closedBall_self hs.le)) esc (nn w) inside
    have eq : (fun t => z + X (T w) w + u t) = fun t => b (T w + t) := by
      funext t
      unfold b u
      abel
    have first : domainHit Ω (z, trajectory X w) = b (exitTime Ω b) := domainHit_eq ho hw.1
    have second : domainHit Ω (z + hit X s w, restart X T w) =
        (z + X (T w) w) + u (exitTime Ω (fun t => z + X (T w) w + u t)) :=
      domainHit_eq ho hu
    change D w * f _ = if ‖D w‖ ≤ L then
      D w * f (domainHit Ω (z + hit X s w, restart X T w)) else 0
    rw [if_pos (db w), first, second, eq, ← time]
    exact congrArg (fun q => D w * f q) (congrFun eq _).symm
  · apply integral_congr_ae
    filter_upwards with w
    simp only [g, if_pos (db w), integral_const_mul, exitPayoff]

end PlanarMotion

end
end BrownianGeometry
