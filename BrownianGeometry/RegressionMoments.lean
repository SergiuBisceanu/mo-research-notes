import BrownianGeometry.RegressionStop

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! Optional stopping for all positive modes of the outer hit. -/

def phaseDir (z : ℂ) : Circle := AddCircle.toCircle (Complex.arg z : AddCircle (2 * π))

variable [MeasurableSpace Circle] [BorelSpace Circle]

lemma measurable_phaseDir : Measurable phaseDir :=
  AddCircle.continuous_toCircle.measurable.comp
    ((AddCircle.continuous_mk' (2 * π)).measurable.comp Complex.measurable_arg)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma phaseDir_spec (z : ℂ) : (‖z‖ : ℂ) * (phaseDir z : ℂ) = z := by
  unfold phaseDir
  rw [AddCircle.toCircle_apply_mk, div_self (show 2 * π ≠ 0 by positivity),
    one_mul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

namespace PlanarMotion

omit [IsProbabilityMeasure μ] in
lemma direction_observable (h : PlanarMotion F μ X) (s : ℝ) :
    Measurable[(h.stop_circleTime s).measurableSpace] (direction X s) :=
  AddCircle.continuous_toCircle.measurable.comp (h.angle_observable s)

omit [IsProbabilityMeasure μ] in
lemma direction_measurable (h : PlanarMotion F μ X) (s : ℝ) :
    Measurable (direction X s) :=
  AddCircle.continuous_toCircle.measurable.comp (h.angle_measurable s)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma payoff_disk_pow (h : PlanarMotion F μ X) {z : ℂ} (hr : 0 < r)
    (hz : ‖z‖ < r) (k : ℕ) :
    exitPayoff μ X (ball 0 r) (fun u => (phaseDir u : ℂ) ^ k) z =
      (z / (r : ℂ)) ^ k := by
  let U := ball (-z) r
  have hu : 0 ∈ U := by simpa [U, mem_ball] using hz
  have bd (p : ℂ) (hp : p ∈ U) : ‖z + p‖ < r := by
    simpa [U, mem_ball, dist_eq_norm, add_comm] using hp
  have endpt := h.gaussian.exit_ae isOpen_ball hu h.paths (R := r + ‖z‖)
    (fun p hp => (Complex.abs_re_le_norm _).trans (by
      simpa using (norm_sub_le (z+p) z).trans (add_le_add_right (bd p hp).le ‖z‖)))
  let f := fun p : ℂ => ((z+p) / (r : ℂ)) ^ k
  have e := h.exit_mean isOpen_ball hu isBounded_ball (f := f)
    (by unfold f; fun_prop) (M := 1) (fun p hp => by
      unfold f
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact pow_le_one₀ (by positivity) ((div_le_iff₀ hr).mpr (by simpa using (bd _ hp).le)))
    (fun a t _ => angular_mean fun _ _ => by unfold f; fun_prop)
  have he : f 0 = (z / (r : ℂ)) ^ k := by simp [f]
  refine Eq.trans ?_ (e.trans he)
  apply integral_congr_ae
  filter_upwards [h.paths, endpt] with w hw he'
  let b := fun u => X u w
  have ht : exitTime (ball 0 r) (fun t => z + b t) = exitTime U b := by
    unfold exitTime
    congr 1
    ext t
    simp [U, mem_ball, dist_eq_norm, add_comm]
  have hx : out X U w ∈ frontier (ball (-z) r) := he'.2.1
  rw [frontier_ball _ hr.ne', mem_sphere, dist_eq_norm, sub_neg_eq_add, add_comm] at hx
  have hd : domainHit (ball 0 r) (z, trajectory X w) = z + out X U w := by
    exact (domainHit_eq isOpen_ball (z := z) hw.1).trans
      (congrArg (fun t => z + X t w) ht)
  rw [hd]
  unfold f
  congr 1
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne')).mpr
  rw [mul_comm]
  simpa only [hx] using phaseDir_spec (z + out X U w)

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma direction_moment (h : PlanarMotion F μ X) (hs : 0 < s) (hr : s ≤ r)
    {D : W → ℂ} (past : Measurable[(h.stop_circleTime s).measurableSpace] D)
    {L : ℝ} (db : ∀ w, ‖D w‖ ≤ L) (k : ℕ) :
    (∫ w, D w * (direction X r w : ℂ)^k ∂μ) =
      ∫ w, D w * (((s : ℂ) / r) * (direction X s w : ℂ))^k ∂μ := by
  rcases hr.eq_or_lt with rfl | lt
  · simp [hs.ne']
  let f := fun z : ℂ => (phaseDir z : ℂ)^k
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  have hm : Measurable f := ((show Continuous (fun t : Circle => (t : ℂ)) from continuous_subtype_val).measurable.comp measurable_phaseDir).pow_const _
  have fit : closedBall (0 : ℂ) s ⊆ ball 0 r := closedBall_subset_ball lt
  refine Eq.trans ?_ ((h.weighted_restart isOpen_ball isBounded_ball hs fit past db hm
    (M := 1) (fun z => by simp [f])).trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.paths] with w hw
    have hh : domainHit (ball 0 r) (0, trajectory X w) = hit X r w := by
      simpa [hit] using (domainHit_eq (b := fun t => X t w)
        (Ω := ball 0 r) (z := 0) isOpen_ball hw.1)
    rw [hh]
    rfl
  · apply integral_congr_ae
    filter_upwards [h.hit_norm hs, h.hit_direction hs] with w hw hd
    rw [zero_add, h.payoff_disk_pow (hs.trans lt) (hw.trans_lt lt) k, hd]
    ring

end PlanarMotion

end
end BrownianGeometry
