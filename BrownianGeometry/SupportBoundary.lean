import BrownianGeometry.SupportObstacle

/-!
# Exit concentration at points with an exterior strand

The event that a path reaches radius r before leaving the domain is
known when it first reaches that circle. A uniform positive fraction
of this event is lost before the next radial scale. Iteration gives
boundary concentration and both wall limits for the arc probability.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology TopologicalSpace
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {a z y u b : ℂ} {r : ℝ}

namespace PlanarMotion

variable {D A : Set ℂ}

noncomputable def clock (X : ℝ → W → ℂ) (z : ℂ) (U : Set ℂ) (w : W) :=
  exitTime U (fun s => z + X s w)

noncomputable def survive (X : ℝ → W → ℂ) (z : ℂ) (D : Set ℂ) (b : ℂ) (r : ℝ) :=
  {w | clock X z (ball b r) w ≤ clock X z D w}

omit [IsProbabilityMeasure μ] in
private theorem clock_spec (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (hz : z ∈ D) :
    IsStoppingTime F (clock X z D) ∧
    ∀ᵐ w ∂μ, let Y := fun t => z + X t w
             0 < clock X z D w ∧ Y (clock X z D w) ∈ frontier D ∧
               MapsTo Y (Ico 0 (clock X z D w)) D := by
  let Y := fun t w => z + X t w
  have ha : Adapted F Y := fun t => stronglyMeasurable_const.add (h.adapted t)
  have hc : ∀ᵐ w ∂μ, ContinuousOn (fun s => Y s w) (Ici 0) ∧ Y 0 w = z := by
    filter_upwards [h.paths] with w hw
    exact ⟨continuousOn_const.add hw.1,by simp [Y,hw.2]⟩
  have hg : HorizontalMarginals μ Y z := by
    intro t ht
    simpa [Y] using h.gaussian t ht
  obtain ⟨R,bd⟩ := (isBounded_iff_subset_closedBall z).mp bound
  have he (v) (hv : v ∈ D) : |(v-z).re| ≤ R :=
    (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact mem_closedBall.mp (bd hv))
  exact ⟨hg.stopping_exit h.complete ho ha (hc.mono fun _ hw => hw.1) he,
    hg.exit_ae ho hz hc he⟩

noncomputable def loss (μ : Measure W) (X : ℝ → W → ℂ) : ℝ :=
  1 - (cap μ X).toReal ^ 17

theorem loss_range (h : PlanarMotion F μ X) : loss μ X ∈ Ico 0 1 := by
  have hp := ENNReal.toReal_pos h.cap_pos.ne' (measure_ne_top μ _)
  have hq : (cap μ X).toReal ≤ 1 := measureReal_le_one
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hp.le hq),sub_lt_self _ (pow_pos hp _)⟩

/-- Uniform loss at a single scale. -/
theorem survive_step (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (hz : z ∈ D) (strand : ExteriorStrand D b)
    (near : dist z b < r) :
    μ.real (survive X z D b (100*r)) ≤ μ.real (survive X z D b r) * loss μ X := by
  have pos := dist_nonneg.trans_lt near
  obtain ⟨stop,first⟩ := h.clock_spec isOpen_ball isBounded_ball (mem_ball.mpr near)
  have large : dist z b < 100*r := by linarith
  obtain ⟨_,second⟩ := h.clock_spec isOpen_ball isBounded_ball (mem_ball.mpr large)
  obtain ⟨endstop,finish⟩ := h.clock_spec ho bound hz
  let E := survive X z D b r
  let L := survive X z D b (100*r)
  have small : ∀ᵐ w ∂μ, let Y := fun t => z + X t w
    let T := clock X z (ball b r) w
    let S := clock X z (ball b (100*r)) w
    dist (Y T) b = r ∧ T < S ∧ dist (Y S) b = 100*r := by
    filter_upwards [first,second] with w h₁ h₂
    have d₁ := h₁.2.1
    have d₂ := h₂.2.1
    rw [frontier_ball _ pos.ne',mem_sphere] at d₁
    rw [frontier_ball _ (by positivity : 100*r ≠ 0),mem_sphere] at d₂
    refine ⟨d₁,?_,d₂⟩
    rcases lt_trichotomy (clock X z (ball b r) w) (clock X z (ball b (100*r)) w)
      with hl | he | hg
    · exact hl
    · rw [he] at d₁
      linarith
    have lt := mem_ball.mp (h₁.2.2 ⟨h₂.1.le,hg⟩)
    linarith
  have sub : L ≤ᵐ[μ] E := by
    filter_upwards [small] with w hw
    exact fun hl => hw.2.1.le.trans hl
  by_cases zero : μ E = 0
  · have eq : μ L = 0 := (measure_mono_ae sub).trans_eq zero |>.antisymm (zero_le _)
    change μ.real L ≤ μ.real E * _
    simp [measureReal_def,eq,zero]
  let P : Passage F μ := ⟨_,stop,fun _ => exitTime_nonneg _ _,E,
    stop.measurableSet_le_stopping_time endstop,pos_iff_ne_zero.mpr zero⟩
  obtain ⟨Q,mass,cross⟩ := P.cross_exterior h (z := z) strand pos
    (small.mono fun _ hw _ => hw.1.le)
  have contained : (L ∪ Q.event : Set W) ≤ᵐ[μ] E := by
    filter_upwards [sub,cross] with w hs hq
    exact fun hw => Or.elim hw hs (fun hh => (hq hh).1)
  have apart : AEDisjoint μ L Q.event := by
    have miss : ∀ᵐ w ∂μ, w ∉ L ∩ Q.event := by
      filter_upwards [small,cross,finish] with w hs hq he
      rintro ⟨hl,hw⟩
      obtain ⟨_,_,⟨s,hs',out⟩,inside⟩ := hq hw
      let S := clock X z (ball b (100*r)) w
      have le : S ≤ s := le_of_not_gt (fun hlt => out (he.2.2
        ⟨(P.nn w).trans hs'.1,hlt.trans_le hl⟩))
      exact (inside S ⟨hs.2.1.le,le.trans hs'.2⟩).ne hs.2.2
    simpa [AEDisjoint,ae_iff] using miss
  have mQ : MeasurableSet Q.event := Q.stop.measurableSpace_le _ Q.known
  have bd : μ.real (L ∪ Q.event) ≤ μ.real E :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae contained)
  rw [measureReal_union₀ mQ.nullMeasurableSet apart] at bd
  have mass' : μ.real Q.event = μ.real E * (cap μ X).toReal ^ 17 := by
    rw [measureReal_def,mass,ENNReal.toReal_mul,ENNReal.toReal_pow]
    rfl
  change μ.real L ≤ μ.real E * (1 - (cap μ X).toReal ^ 17)
  rw [mass'] at bd
  linarith only [bd]

/-- Iteration at geometric scales. -/
theorem survive_bound (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (hz : z ∈ D) (strand : ExteriorStrand D b)
    (n : ℕ) (near : dist z b < r / 100^n) :
    μ.real (survive X z D b r) ≤ loss μ X ^ n := by
  induction n generalizing r with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ n ih =>
    rw [pow_succ', ← div_div] at near
    have sm : dist z b < r / 100 := by
      have l : 1 ≤ (100:ℝ)^n := one_le_pow₀ (by norm_num)
      exact ((le_mul_of_one_le_right dist_nonneg l).trans_lt
        ((lt_div_iff₀ (by positivity : 0 < (100:ℝ)^n)).mp near))
    have step := h.survive_step ho bound hz strand sm
    rw [show 100 * (r/100) = r by ring] at step
    exact step.trans ((mul_le_mul_of_nonneg_right (ih near) h.loss_range.1).trans_eq
      (pow_succ _ _).symm)

omit [IsProbabilityMeasure μ] in
theorem hit_frontier (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (hz : z ∈ D) :
    ∀ᵐ w ∂μ, domainHit D (z,trajectory X w) ∈ frontier D := by
  filter_upwards [h.paths,(h.clock_spec ho bound hz).2] with w hw he
  change domainHit D (z,fun t : ℝ≥0 => X t w) ∈ frontier D
  rw [domainHit_eq ho hw.1]
  exact he.2.1

theorem exit_concentration (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (strand : ExteriorStrand D b) (pos : 0 < r) :
    Tendsto (fun z => μ.real {w | r ≤ dist (domainHit D (z,trajectory X w)) b})
      (𝓝[D] b) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, ?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he h.loss_range.2
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b (show 0 < r/100^n by positivity))] with z hz near
  have sm : dist z b < r :=
    ((le_mul_of_one_le_right dist_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 100) (n:=n))).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < (100:ℝ)^n)).mp (mem_ball.mp near)))
  refine lt_of_le_of_lt ?_ ((h.survive_bound ho bound hz strand n (mem_ball.mp near)).trans_lt hn)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.paths,(h.clock_spec isOpen_ball isBounded_ball (mem_ball.mpr sm)).2]
    with w hw disk
  intro far
  change r ≤ dist (domainHit D (z,fun t : ℝ≥0 => X t w)) b at far
  rw [domainHit_eq ho hw.1] at far
  exact le_of_not_gt (fun lt => far.not_gt (mem_ball.mp (disk.2.2
    ⟨exitTime_nonneg _ _,lt⟩)))

theorem arc_zero (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (strand : ExteriorStrand D b)
    (pos : 0 < r) (away : ∀ x ∈ frontier D, dist x b < r → x ∉ A) :
    Tendsto (arcProbability μ X D A) (𝓝[D] b) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (h.exit_concentration ho bound strand pos)
  filter_upwards [self_mem_nhdsWithin] with z hz
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.hit_frontier ho bound hz] with w hw
  exact fun ha => le_of_not_gt (fun lt => away _ hw lt ha)

theorem arc_one (h : PlanarMotion F μ X) (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (strand : ExteriorStrand D b)
    (ha : MeasurableSet A) (pos : 0 < r)
    (inside : ∀ x ∈ frontier D, dist x b < r → x ∈ A) :
    Tendsto (arcProbability μ X D A) (𝓝[D] b) (𝓝 1) := by
  have hzero := h.arc_zero (A := Aᶜ) ho bound strand pos
    (fun x hx d hn => hn (inside x hx d))
  have eq : arcProbability μ X D A = fun z => 1 - arcProbability μ X D Aᶜ z := by
    funext z
    let Y := fun w => domainHit D (z, trajectory X w)
    have hy : Measurable Y :=
      (measurable_domainHit ho).comp (measurable_const.prodMk h.trajectory_measurable)
    change μ.real (Y ⁻¹' A) = 1 - μ.real ((Y ⁻¹' A)ᶜ)
    rw [measureReal_compl (hy ha), measureReal_univ_eq_one,sub_sub_cancel]
  rw [eq]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hzero

end PlanarMotion

end BrownianGeometry
