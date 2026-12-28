import BrownianGeometry.Wall

/-!
The strip is unbounded, but its projection onto the real axis is bounded.
Use the same successive first contacts as in the bounded-domain proof, and
apply dominated convergence to the horizontal coordinate alone.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

theorem strip_wall {z : ℂ} (hz : z ∈ frontier verticalStrip) :
    z.re = 0 ∨ z.re = 1 := by
  rw [isOpen_verticalStrip.frontier_eq] at hz
  have hh : z.re ∈ Icc (0 : ℝ) 1 :=
    closure_minimal (s := verticalStrip) (t := Complex.re ⁻¹' Icc 0 1)
      (fun _ h => ⟨h.1.le, h.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re) hz.1
  rcases hh.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr (hh.2.eq_or_lt.resolve_right fun h' => hz.2 ⟨h, h'⟩)

theorem strip_bound (hs : s ∈ verticalStrip) (z : ℂ) (hz : z ∈ verticalStrip) :
    |(z - s).re| ≤ 1 := by
  change 0 < s.re ∧ s.re < 1 at hs
  change 0 < z.re ∧ z.re < 1 at hz
  rw [Complex.sub_re, abs_le]
  constructor <;> linarith

namespace PlanarMotion

theorem strip_exit_ae (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    ∀ᵐ w ∂μ, let b := fun u => s + X u w
             0 < exitTime verticalStrip b ∧ stripExit X s w ∈ frontier verticalStrip ∧
               MapsTo b (Ico 0 (exitTime verticalStrip b)) verticalStrip := by
  filter_upwards [h.paths, h.stripExit_eq s, h.gaussian.escapes 1] with w hw eq he
  let b := fun u => s + X u w
  have start : b 0 ∈ verticalStrip := by simpa [b, hw.2] using hs
  have esc : ∃ t, 0 ≤ t ∧ b t ∉ verticalStrip := by
    obtain ⟨u, hu, out⟩ := he
    exact ⟨u, hu, fun hx => out.not_ge (by simpa [b] using strip_bound hs (b u) hx)⟩
  rw [eq]
  exact first_exit isOpen_verticalStrip (continuousOn_const.add hw.1) start esc

theorem walls_ae (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    ∀ᵐ w ∂μ, (stripExit X s w).re = 0 ∨ (stripExit X s w).re = 1 :=
  (h.strip_exit_ae hs).mono fun _ hw => strip_wall hw.2.1

variable [IsProbabilityMeasure μ]

theorem stripLaw_probability (h : PlanarMotion F μ X) (s : ℂ) :
    IsProbabilityMeasure (stripLaw μ X s) :=
  Measure.isProbabilityMeasure_map (h.stripExit_measurable s).aemeasurable

theorem stripExit_avoids (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) (z : ℂ) :
    ∀ᵐ w ∂μ, stripExit X s w ≠ z := by
  rcases eq_or_ne z s with rfl | ne
  · filter_upwards [h.strip_exit_ae hs] with w hw
    have hu := hw.2.1
    rw [isOpen_verticalStrip.frontier_eq] at hu
    exact fun eq => hu.2 (eq.symm ▸ hs)
  filter_upwards [h.stripExit_eq s, h.points_polar (sub_ne_zero.mpr ne)] with w he hp
  rw [he]
  intro eq
  apply hp _ (exitTime_nonneg _ _)
  rw [eq_sub_iff_add_eq, add_comm]
  exact eq

theorem stripLaw_noAtoms (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    NoAtoms (stripLaw μ X s) := by
  constructor
  intro z
  rw [stripLaw, Measure.map_apply (h.stripExit_measurable s) (measurableSet_singleton z)]
  exact measure_eq_zero_iff_ae_notMem.mpr (h.stripExit_avoids hs z)

theorem stripHeight_diffuse (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) (v : ℝ) :
    ∀ᵐ w ∂μ, (stripExit X s w).im ≠ v := by
  filter_upwards [h.walls_ae hs, h.stripExit_avoids hs ⟨0,v⟩,
    h.stripExit_avoids hs ⟨1,v⟩] with w hw h₀ h₁
  intro eq
  rcases hw with h | h
  · exact h₀ (Complex.ext h eq)
  · exact h₁ (Complex.ext h eq)

/-- Test the successive stops on the real part. This is a bounded payoff
even if the imaginary part is not integrable. -/
theorem strip_horizontal_mean (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (∫ w, (stripExit X s w).re ∂μ) = s.re := by
  let U := (fun z : ℂ => s + z) ⁻¹' verticalStrip
  have ho : IsOpen U := isOpen_verticalStrip.preimage (continuous_const.add continuous_id)
  have hc : Uᶜ.Nonempty := ⟨-s, by simp [U, verticalStrip]⟩
  let τ := fun w => exitTime verticalStrip (fun t => s + X t w)
  have he : ∀ᵐ w ∂μ, 0 < τ w ∧ X (τ w) w ∉ U ∧
      MapsTo (fun t => X t w) (Ico 0 (τ w)) U := by
    filter_upwards [h.strip_exit_ae hs, h.stripExit_eq s] with w hw eq
    have hx := hw.2.1
    rw [isOpen_verticalStrip.frontier_eq, eq] at hx
    exact ⟨hw.1, hx.2, hw.2.2⟩
  obtain ⟨hw, ht⟩ := h.sample_exit ho ((continuous_infDist_pt _).div_const 2) (radius_fits ho hc) he
  let Z := fun n => stoppedValue X (sampleTime X (radius U) n)
  let f := fun z : ℂ => ((s + z).re : ℂ)
  have cont : Continuous f := by unfold f; fun_prop
  have bd (z : ℂ) (hz : z ∈ U) : ‖f z‖ ≤ 1 := by
    change 0 < (s+z).re ∧ (s+z).re < 1 at hz
    simpa only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz.1] using hz.2.le
  let L := Complex.ofRealCLM.comp Complex.reCLM
  have avg (z : ℂ) (r : ℝ) : circleAverage f z r = f z := by
    let g : ℂ → ℂ := fun z => s+z
    have hi : CircleIntegrable g z r :=
      (continuous_const.add continuous_id).continuousOn.circleIntegrable'
    have hm : circleAverage g z r = g z :=
      angular_mean fun _ _ => by unfold g; fun_prop
    exact (L.circleAverage_comp_comm hi).trans (congrArg L hm)
  have law (n : ℕ) : (∫ w, f (Z n w) ∂μ) = f 0 := by
    induction n with
    | zero =>
      rw [integral_congr_ae (f := fun w => f (Z 0 w)) (g := fun _ => f 0) (hw.start.mono fun _ eq => congrArg f eq)]
      simp
    | succ n ih =>
      rw [show (∫ w, f (Z (n+1) w) ∂μ) = _ from hw.step n f cont.continuousOn ⟨1,bd⟩]
      simp_rw [avg]
      exact ih
  have hm (n : ℕ) : AEStronglyMeasurable (fun w => f (Z n w)) μ :=
    (cont.measurable.comp (hw.measurable n)).aestronglyMeasurable
  have hl : ∀ᵐ w ∂μ, Tendsto (fun n => f (Z n w)) atTop (𝓝 ((stripExit X s w).re : ℂ)) := by
    filter_upwards [h.stripExit_eq s, ht] with w eq hh
    rw [eq]
    exact (cont.tendsto _).comp hh
  have hu := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm (integrable_const _)
    (fun n => (hw.inside n).mono fun _ hr => bd _ (hr (mem_closedBall_self (abs_nonneg _)))) hl
  simp_rw [law] at hu
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [f] using tendsto_nhds_unique hu tendsto_const_nhds

theorem right_wall_mass (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (stripLaw μ X s).real (wallLabels 0) = s.re := by
  let A := stripExit X s ⁻¹' wallLabels 0
  have ha : MeasurableSet A := h.stripExit_measurable _ (wallLabels_measurable _)
  have eq : A.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] fun w => (stripExit X s w).re := by
    filter_upwards [h.walls_ae hs] with w hw
    have iff (w) : w ∈ A ↔ (stripExit X s w).re = 1 := Iff.rfl
    rcases hw with h | h <;> simp [indicator, iff, h]
  rw [measureReal_def, stripLaw, Measure.map_apply (h.stripExit_measurable _) (wallLabels_measurable _)]
  simpa [integral_indicator_const _ ha, measureReal_def] using
    (integral_congr_ae eq).trans (h.strip_horizontal_mean hs)

/-- Restarting before exiting the infinite strip. Only the horizontal
escape estimate is required for the outer stopping time. -/
theorem strip_payoff_circle (h : PlanarMotion F μ X) {f : ℂ → ℂ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M)
    (z : ℂ) (R : ℝ) (pos : 0 < R) (fit : closedBall z R ⊆ verticalStrip) :
    circleAverage (exitPayoff μ X verticalStrip f) z R =
      exitPayoff μ X verticalStrip f z := by
  let T := fun w => exitTime (ball 0 R) (fun s => X s w)
  have stop : IsStoppingTime F T := h.gaussian.stopping_exit h.complete isOpen_ball h.adapted
    (h.paths.mono fun _ hw => hw.1) (R := R)
    (fun s hs => (Complex.abs_re_le_norm _).trans (by
      rw [← dist_eq_norm]; exact (mem_ball.mp hs).le))
  have ho := isOpen_verticalStrip
  have nn (w) : 0 ≤ T w := exitTime_nonneg _ _
  have cen : Measurable[stop.measurableSpace] (fun w => z + X (T w) w) :=
    measurable_const.add (measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) stop nn)
  have hg := hf.comp (measurable_domainHit ho)
  rw [← h.uniform_hit pos z (h.payoff_measurable ho hf) (payoff_bound _ _ hb)]
  symm
  refine Eq.trans ?_ (h.restart_test stop nn cen hg (fun _ => hb _))
  apply integral_congr_ae
  have hz : z ∈ verticalStrip := fit (mem_closedBall_self pos.le)
  filter_upwards [h.paths, h.strip_exit_ae hz, h.stripExit_eq z] with w hw he hval
  let b := fun t => z + X t w
  have hc : ContinuousOn b (Ici 0) := continuousOn_const.add hw.1
  have start : b 0 = z := by simp [b, hw.2]
  have esc : ∃ t, 0 ≤ t ∧ b t ∉ verticalStrip := by
    have hu := he.2.1
    rw [ho.frontier_eq, hval] at hu
    exact ⟨_, he.1.le, hu.2⟩
  have hi : MapsTo b (Icc 0 (T w)) verticalStrip := by
    have eq : T w = exitTime (ball z R) b := by
      unfold T exitTime
      congr 1
      ext t
      simp [b, mem_ball, dist_eq_norm]
    rw [eq]
    exact before_small_exit hc start pos esc fit
  let u := fun s => X (T w + s) w - X (T w) w
  have hu : ContinuousOn u (Ici 0) :=
    (hw.1.comp (continuous_const.add continuous_id).continuousOn
      (fun _ ht => add_nonneg (nn w) ht)).sub continuousOn_const
  have ht := exit_restart ho hc (start ▸ hz) esc (nn w) hi
  have eq : (fun s => z + X (T w) w + u s) = fun s => b (T w + s) := by
    funext s
    unfold b u
    abel
  change f (stripExit X z w) =
    f (domainHit verticalStrip (z + X (T w) w, restart X T w))
  have second : domainHit verticalStrip (z + X (T w) w, restart X T w) =
      (z + X (T w) w) + u (exitTime verticalStrip (fun s => z + X (T w) w + u s)) :=
    domainHit_eq ho hu
  rw [hval, second, eq, ← ht]
  congr 1
  exact (congrFun eq _).symm

omit [IsProbabilityMeasure μ] in
theorem stripLaw_integral (h : PlanarMotion F μ X) {f : ℂ → ℂ}
    (hf : Measurable f) (z : ℂ) :
    (∫ w, f w ∂stripLaw μ X z) = exitPayoff μ X verticalStrip f z :=
  integral_map (h.stripExit_measurable z).aemeasurable hf.aestronglyMeasurable

/-- Smoothness for bounded measurable data on the walls of the strip. -/
theorem stripLaw_smooth (h : PlanarMotion F μ X) {f : ℂ → ℂ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M) :
    ContDiffOn ℝ ∞ (fun z => ∫ w, f w ∂stripLaw μ X z) verticalStrip := by
  simp_rw [h.stripLaw_integral hf]
  exact contDiffOn_of_circleAverage isOpen_verticalStrip
    (h.payoff_measurable isOpen_verticalStrip hf)
    (fun z _ => payoff_bound X verticalStrip hb z) (h.strip_payoff_circle hf hb)

end PlanarMotion
end
end BrownianGeometry
