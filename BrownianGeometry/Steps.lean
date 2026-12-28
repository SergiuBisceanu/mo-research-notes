import BrownianGeometry.Motion
import BrownianGeometry.NextTime
import BrownianGeometry.HitFunction
import BrownianGeometry.Uniform

open MeasureTheory ProbabilityTheory Filter Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry.PlanarMotion

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {U : Set ℂ} {ρ : ℂ → ℝ}

theorem step (h : PlanarMotion F μ X) {T : W → ℝ} (stop : IsStoppingTime F T)
    (nn : ∀ w, 0 ≤ T w) (hm : Measurable ρ)
    (pos : ∀ᵐ w ∂μ, 0 < ρ (X (T w) w))
    {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M) :
    (∫ w, f (X (circleNext (fun t => X t w) ρ (T w)) w) ∂μ) =
      ∫ w, circleAverage f (X (T w) w) (ρ (X (T w) w)) ∂μ := by
  have cen : Measurable[stop.measurableSpace] (fun w => X (T w) w) :=
    measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) stop nn
  refine Eq.trans ?_ (h.random_step stop nn cen (hm.comp cen) pos measurable_circleHit
    (fun _ _ => h.paths.mono fun _ hw => circleHit_eq hw.1) hf hb)
  apply integral_congr_ae
  filter_upwards [h.paths] with w hw
  let b := fun u => X (T w + u) w - X (T w) w
  have hc : ContinuousOn b (Ici 0) :=
    (hw.1.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hu => add_nonneg (nn w) hu)).sub continuousOn_const
  have eq : circleHit (ρ (X (T w) w), restart X T w) =
      X (circleNext (fun t => X t w) ρ (T w)) w - X (T w) w := circleHit_eq hc
  dsimp only [Function.comp_apply]
  rw [eq, add_sub_cancel]

/-- Supply the step law for the walk from the actual stopping times.
The test function is extended by zero off the open set. -/
theorem source (h : PlanarMotion F μ X) (ho : IsOpen U) (hm : Measurable ρ)
    {T : ℕ → W → ℝ} (start : ∀ w, T 0 w = 0)
    (stop : ∀ n, IsStoppingTime F (T n)) (nn : ∀ n w, 0 ≤ T n w)
    (next : ∀ n w, T (n+1) w = circleNext (fun t => X t w) ρ (T n w))
    (inside : ∀ n, ∀ᵐ w ∂μ, let z := X (T n w) w; 0 < ρ z ∧ closedBall z (ρ z) ⊆ U) :
    SourceWalk μ U 0 (fun n w => X (T n w) w) (fun n w => ρ (X (T n w) w)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h.paths] with w hw
    rw [start w, hw.2]
  · intro n
    exact (measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) (stop n) (nn n)).mono (stop n).measurableSpace_le le_rfl
  · intro n
    filter_upwards [inside n] with w hw
    rw [abs_of_pos hw.1]
    exact hw.2
  · rintro n f hf ⟨M, hb⟩
    let g := U.piecewise f (fun _ => 0)
    have hg : Measurable g :=
      hf.measurable_piecewise continuousOn_const ho.measurableSet
    have bd (z : ℂ) : ‖g z‖ ≤ max M 0 := by
      by_cases hz : z ∈ U
      · simpa [g, hz] using (hb z hz).trans (le_max_left M 0)
      · simp [g, hz]
    have eq := h.step (stop n) (nn n) hm ((inside n).mono fun _ hw => hw.1) hg bd
    refine Eq.trans ?_ (eq.trans ?_)
    · apply integral_congr_ae
      filter_upwards [inside (n+1)] with w hw
      have hz := hw.2 (mem_closedBall_self hw.1.le)
      rw [← next]
      simp [g, hz]
    · apply integral_congr_ae
      filter_upwards [inside n] with w hw
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hw.1] at hz
      have hy := hw.2 (sphere_subset_closedBall hz)
      simp [g, hy]

/-- The step lengths force convergence to the first exit, even for
a region with no boundary regularity. -/
theorem sample_exit (h : PlanarMotion F μ X) (ho : IsOpen U)
    (hr : Continuous ρ) (fit : ∀ z ∈ U, 0 < ρ z ∧ closedBall z (ρ z) ⊆ U)
    {τ : W → ℝ} (he : ∀ᵐ w ∂μ, 0 < τ w ∧ X (τ w) w ∉ U ∧
      MapsTo (fun t => X t w) (Ico 0 (τ w)) U) :
    SourceWalk μ U 0 (fun n => stoppedValue X (sampleTime X ρ n))
      (fun n w => ρ (stoppedValue X (sampleTime X ρ n) w)) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => stoppedValue X (sampleTime X ρ n) w)
        atTop (𝓝 (X (τ w) w)) := by
  have hc := h.paths.mono fun _ hw => hw.1
  have hh : ∀ᵐ w ∂μ, (∀ n, X (sampleTime X ρ n w) w ∈ U) ∧
      Tendsto (fun n => X (sampleTime X ρ n w) w) atTop (𝓝 (X (τ w) w)) := by
    filter_upwards [hc, he, h.gaussian.leavesCircles hc] with w hw exit far
    let b := fun t => X t w
    let t := fun n => sampleTime X ρ n w
    have nonneg (n : ℕ) : 0 ≤ t n := sampleTime_nonneg X ρ n w
    have recT (n) : t (n+1) = circleNext b ρ (t n) := rfl
    have hI : ∀ n, t n ∈ Ico 0 (τ w) := by
      intro n
      refine ⟨nonneg n, ?_⟩
      induction n with
      | zero => exact exit.1
      | succ n ih =>
        obtain ⟨pos, sub⟩ := fit (b (t n)) (exit.2.2 ⟨nonneg n, ih⟩)
        obtain ⟨_, hit, prior⟩ := circleNext_spec hw (nonneg n) far pos
        rw [recT]
        by_contra! hle
        apply exit.2.1
        apply sub
        show dist (b (τ w)) (b (t n)) ≤ ρ (b (t n))
        rcases hle.eq_or_lt with heq | hlt
        · rw [heq]; exact hit.le
        · exact (prior _ ⟨ih.le, hlt⟩).le
    have pos : ∀ s ∈ Ico 0 (τ w), 0 < ρ (b s) := fun _ hs => (fit _ (exit.2.2 hs)).1
    have hm : Monotone t :=
      monotone_nat_of_le_succ (fun n => le_circleNext b ρ (t n))
    have step' (n : ℕ) : dist (b (t (n+1))) (b (t n)) = ρ (b (t n)) := by
      rw [recT]
      exact (circleNext_spec hw (nonneg n) far (pos _ (hI n))).2.1
    have ht := sampling_times_tendsto (hw.mono Ico_subset_Ici_self)
      (hr.comp_continuousOn (hw.mono Ico_subset_Ici_self)) pos hm hI step'
    refine ⟨fun n => exit.2.2 (hI n), ?_⟩
    exact (hw _ exit.1.le).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht.mono_right nhdsWithin_le_nhds, Eventually.of_forall nonneg⟩)
  refine ⟨?_, hh.mono fun _ hw => hw.2⟩
  exact h.source ho hr.measurable (T := sampleTime X ρ) (fun _ => rfl)
    (h.gaussian.sampleTime_stopping h.complete h.adapted hc hr.measurable)
    (sampleTime_nonneg X ρ) (fun _ _ => rfl) (fun n => hh.mono fun _ hw => fit _ (hw.1 n))

/-- Half the distance to the complement gives a canonical walk. -/
noncomputable def radius (V : Set ℂ) (z : ℂ) := infDist z Vᶜ / 2

omit [IsProbabilityMeasure μ] in
theorem radius_fits (ho : IsOpen U) (hne : Uᶜ.Nonempty) (z : ℂ) (hz : z ∈ U) :
    0 < radius U z ∧ closedBall z (radius U z) ⊆ U := by
  have pos : 0 < infDist z Uᶜ := (infDist_pos_iff_notMem_closure hne).mp
    (by simpa [ho.isClosed_compl.closure_eq])
  refine ⟨half_pos pos, ?_⟩
  intro w hw
  by_contra h
  have hh : infDist z Uᶜ ≤ dist z w := infDist_le_dist_of_mem (show w ∈ Uᶜ from h)
  rw [dist_comm] at hh
  exact (half_lt_self pos).not_ge (hh.trans (mem_closedBall.mp hw))

noncomputable def out (X : ℝ → W → ℂ) (U : Set ℂ) (w : W) :=
  X (exitTime U (fun s => X s w)) w

theorem walk (h : PlanarMotion F μ X) (ho : IsOpen U) (hz : 0 ∈ U)
    (bound : Bornology.IsBounded U) :
    SourceWalk μ U 0 (fun n => stoppedValue X (sampleTime X (radius U) n))
      (fun n w => radius U (stoppedValue X (sampleTime X (radius U) n) w)) ∧
      ∀ᵐ w ∂μ, Tendsto (fun n => stoppedValue X (sampleTime X (radius U) n) w)
        atTop (𝓝 (out X U w)) := by
  obtain ⟨R, bd⟩ := (isBounded_iff_subset_closedBall 0).mp bound
  have hR : ∀ z ∈ U, |(z - 0).re| ≤ R := fun z h =>
    (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact mem_closedBall.mp (bd h))
  have he := h.gaussian.exit_ae ho hz h.paths hR
  have ha : Uᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := he.exists
    exact ⟨_, fun hx => hw.2.1.2 (ho.interior_eq.symm ▸ hx)⟩
  refine h.sample_exit ho ((continuous_infDist_pt _).div_const 2) (radius_fits ho ha)
    (τ := fun w => exitTime U (fun s => X s w)) ?_
  filter_upwards [he] with w hw
  exact ⟨hw.1, fun hx => hw.2.1.2 (ho.interior_eq.symm ▸ hx), hw.2.2⟩

/-- Optional stopping for a bounded payoff with local circle means,
derived by the successive first contacts in the paper. -/
theorem exit_mean (h : PlanarMotion F μ X) (ho : IsOpen U) (hz : 0 ∈ U)
    (bound : Bornology.IsBounded U) {f : ℂ → ℂ} (hc : ContinuousOn f (closure U))
    {M : ℝ} (hb : ∀ z ∈ U, ‖f z‖ ≤ M)
    (avg : ∀ z s, closedBall z |s| ⊆ U → circleAverage f z s = f z) :
    (∫ w, f (out X U w) ∂μ) = f 0 := by
  obtain ⟨hw, ht⟩ := h.walk ho hz bound
  let Z := fun n => stoppedValue X (sampleTime X (radius U) n)
  have inside (n : ℕ) : ∀ᵐ w ∂μ, Z n w ∈ U :=
    (hw.inside n).mono fun _ hs => hs (mem_closedBall_self (abs_nonneg _))
  have cont : ContinuousOn f U := hc.mono subset_closure
  have law (n : ℕ) : (∫ w, f (Z n w) ∂μ) = f 0 := by
    induction n with
    | zero =>
      rw [integral_congr_ae (g := fun _ => f 0) (hw.start.mono fun _ eq => congrArg f eq)]
      simp
    | succ n ih =>
      refine (hw.step n f cont ⟨M, hb⟩).trans (Eq.trans (integral_congr_ae ?_) ih)
      exact (hw.inside n).mono fun _ hs => avg _ _ hs
  have hm (n : ℕ) : AEStronglyMeasurable (fun w => f (Z n w)) μ := by
    classical
    have hg := cont.measurable_piecewise (continuous_const (y := (0 : ℂ))).continuousOn
      ho.measurableSet
    refine (hg.comp (show Measurable (Z n) from hw.measurable n)).aestronglyMeasurable.congr ?_
    filter_upwards [inside n] with w hw'
    simp [hw']
  have hl : ∀ᵐ w ∂μ, Tendsto (fun n => f (Z n w)) atTop (𝓝 (f (out X U w))) := by
    filter_upwards [ht, ae_all_iff.mpr inside] with w hw' hi
    have cl : out X U w ∈ closure U :=
      mem_closure_of_tendsto hw' (Eventually.of_forall hi)
    exact (hc _ cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw', Eventually.of_forall fun n => subset_closure (hi n)⟩)
  have hu := tendsto_integral_of_dominated_convergence (fun _ => M) hm (integrable_const _)
    (fun n => (inside n).mono fun _ h' => hb _ h') hl
  simp_rw [law] at hu
  exact tendsto_nhds_unique hu tendsto_const_nhds

theorem mean_position (h : PlanarMotion F μ X) (ho : IsOpen U) (hz : 0 ∈ U)
    (bound : Bornology.IsBounded U) : (∫ w, out X U w ∂μ) = 0 := by
  obtain ⟨R, bd⟩ := (isBounded_iff_subset_closedBall 0).mp bound
  exact h.exit_mean ho hz bound (f := id) continuous_id.continuousOn (M := R)
    (fun z h' => by simpa using mem_closedBall.mp (bd h'))
    fun _ _ _ => angular_mean fun _ _ => contDiffAt_id

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Uniform hitting direction in the target. U is any bounded open
source region containing zero whose boundary the map sends to the
target circle. Continuity of H is needed only at almost every actual
exit, not along the entire boundary. -/
theorem image_exit (h : PlanarMotion F μ X) (ho : IsOpen U) (hz : 0 ∈ U)
    (bound : Bornology.IsBounded U) {H : ℂ → ℂ} {R : ℝ} (pos : 0 < R)
    (hd : ∀ z ∈ U, ContDiffAt ℂ 1 H z)
    (rangeH : ∀ z ∈ U, ‖H z - H 0‖ ≤ R)
    (ends : ∀ᵐ w ∂μ, ContinuousAt H (out X U w) ∧ ‖H (out X U w) - H 0‖ = R)
    (hm : Measurable H) :
    μ.map (fun w => (Complex.arg (H (out X U w) - H 0) : AddCircle (2 * π))) =
      AddCircle.haarAddCircle := by
  obtain ⟨hw, ht⟩ := h.walk ho hz bound
  obtain ⟨M, bd⟩ := (isBounded_iff_subset_closedBall 0).mp bound
  have he : Measurable (out X U) :=
    h.gaussian.measurable_exitPoint h.complete ho h.adapted (h.paths.mono fun _ hw => hw.1)
      (R := M) (fun z h' => (Complex.abs_re_le_norm _).trans (by
        rw [← dist_eq_norm]; exact mem_closedBall.mp (bd h')))
  refine hw.uniform_direction ho.measurableSet hd rangeH pos
    (Y := fun w => H (out X U w)) ?_ ?_ ?_
  · filter_upwards [ht, ends] with w hw' hw''
    exact hw''.1.tendsto.comp hw'
  · exact (AddCircle.continuous_mk' (2 * π)).measurable.comp
      (Complex.measurable_arg.comp ((hm.comp he).sub_const _))
  · filter_upwards [ends] with w hw'
    rw [fourier_one, AddCircle.toCircle_apply_mk,
      div_self (show 2 * π ≠ 0 by positivity), one_mul, Circle.coe_exp, ← hw'.2,
      Complex.norm_mul_exp_arg_mul_I]

end BrownianGeometry.PlanarMotion
