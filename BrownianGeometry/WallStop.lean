import BrownianGeometry.WallMean

/-!
The walk from a bounded domain, sampled at the successive first contacts
of the paper, is a genuine bounded martingale in the stopping-time filtration.
Its limit is the actual Brownian exit point.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

def domainLaw (μ : Measure W) (X : ℝ → W → ℂ) (Ω : Set ℂ) (z : ℂ) :=
  μ.map (fun w => domainHit Ω (z, trajectory X w))

namespace PlanarMotion

variable [IsProbabilityMeasure μ] {U : Set ℂ}

/-- Test the random circle step on an event known at the starting time. -/
theorem conditional_step (h : PlanarMotion F μ X) {T : W → ℝ} (stop : IsStoppingTime F T)
    (nn : ∀ w, 0 ≤ T w) {ρ : ℂ → ℝ} (hm : Measurable ρ)
    (pos : ∀ᵐ w ∂μ, 0 < ρ (X (T w) w))
    {f : ℂ → ℂ} (hf : Measurable f) {M : ℝ} (hb : ∀ z, ‖f z‖ ≤ M)
    {A : Set W} (ha : MeasurableSet[stop.measurableSpace] A) :
    (∫ w in A, f (X (circleNext (fun t => X t w) ρ (T w)) w) ∂μ) =
      ∫ w in A, circleAverage f (X (T w) w) (ρ (X (T w) w)) ∂μ := by
  classical
  let I := A.indicator (fun _ => (1 : ℝ))
  have hi : Measurable[stop.measurableSpace] I := measurable_const.indicator ha
  have cen : Measurable[stop.measurableSpace] (fun w => X (T w) w) :=
    measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) stop nn
  let g := fun p : (ℝ × ℂ) × PlanarTrajectory =>
    if p.1.1 = 1 then f (p.1.2 + circleHit (ρ p.1.2, p.2)) else 0
  have hg : Measurable g := by
    refine Measurable.ite (measurableSet_eq_fun
      (measurable_fst.comp measurable_fst) measurable_const) ?_ measurable_const
    exact hf.comp ((measurable_snd.comp measurable_fst).add
      (measurable_circleHit.comp ((hm.comp
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have hb' (p) : ‖g p‖ ≤ M := by
    unfold g
    split
    · exact hb _
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hb 0)
  rw [← integral_indicator (stop.measurableSpace_le _ ha),
    ← integral_indicator (stop.measurableSpace_le _ ha)]
  refine Eq.trans ?_ ((h.restart_test stop nn (hi.prodMk cen) hg hb').trans ?_)
  · apply integral_congr_ae
    filter_upwards [h.paths] with w hw
    let b := fun u => X (T w + u) w - X (T w) w
    have hc : ContinuousOn b (Ici 0) :=
      (hw.1.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hu => add_nonneg (nn w) hu)).sub continuousOn_const
    have eq : circleHit (ρ (X (T w) w), restart X T w) =
        X (circleNext (fun t => X t w) ρ (T w)) w - X (T w) w := circleHit_eq hc
    by_cases hw' : w ∈ A <;> simp [g, I, hw', eq]
  · apply integral_congr_ae
    filter_upwards [pos] with w hw
    by_cases hw' : w ∈ A
    · simp only [g, I, indicator_of_mem hw', if_true]
      refine Eq.trans ?_ (h.uniform_hit hw (X (T w) w) hf hb)
      apply integral_congr_ae
      filter_upwards [h.paths] with w' hp
      have eq : circleHit (ρ (X (T w) w), trajectory X w') =
          hit X (ρ (X (T w) w)) w' := circleHit_eq hp.1
      rw [eq]
    · simp [g, I, hw']

/-- The Brownian exit law from a bounded open set is a limit of its
positions at successive circle stops, with all stopping data exhibited. -/
theorem domain_stopped (h : PlanarMotion F μ X) (ho : IsOpen U)
    (bound : Bornology.IsBounded U) (hs : s ∈ U) :
    BoundedStoppedLaw (domainLaw μ X U s) s := by
  let V := (fun z : ℂ => s + z) ⁻¹' U
  have hV : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hz : 0 ∈ V := by simpa [V] using hs
  obtain ⟨R, big⟩ := (isBounded_iff_subset_closedBall s).mp bound
  have bV : Bornology.IsBounded V := by
    refine (isBounded_iff_subset_closedBall 0).mpr ⟨R, fun z hx => ?_⟩
    simpa [mem_closedBall, dist_eq_norm] using big (show s + z ∈ U from hx)
  have comp : Vᶜ.Nonempty := by
    refine ⟨↑(R + 1), fun (hm : (↑(R+1) : ℂ) ∈ V) => ?_⟩
    have d := mem_closedBall.mp (big (show s + ↑(R+1) ∈ U from hm))
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at d
    linarith [(le_abs_self (R + 1))]
  obtain ⟨M, hM⟩ := (isBounded_iff_subset_closedBall 0).mp bound
  have bd (z : ℂ) (hx : z ∈ V) : ‖s+z‖ ≤ M := by
    simpa using mem_closedBall.mp (hM (show s + z ∈ U from hx))
  obtain ⟨hw, lim⟩ := h.walk hV hz bV
  let T := sampleTime X (radius V)
  let Z := fun n => stoppedValue X (T n)
  let Y := fun n w => s + Z n w
  have hr : Measurable (radius V) := ((continuous_infDist_pt _).div_const 2).measurable
  have stop (n : ℕ) : IsStoppingTime F (T n) :=
    h.gaussian.sampleTime_stopping h.complete h.adapted (h.paths.mono fun _ hw => hw.1) hr n
  have nn (n : ℕ) (w : W) : 0 ≤ T n w := sampleTime_nonneg X _ _ _
  have mono : Monotone T := by
    apply monotone_nat_of_le_succ
    exact fun n w => le_circleNext (fun t => X t w) (radius V) (T n w)
  let G : Filtration ℕ m := ⟨fun n => (stop n).measurableSpace,
    fun i j le => (stop i).measurableSpace_mono (stop j) (mono le),
    fun n => (stop n).measurableSpace_le⟩
  let e := fun w => domainHit U (s, trajectory X w)
  have hm : Measurable e :=
    (measurable_domainHit ho).comp (measurable_const.prodMk h.trajectory_measurable)
  have inside (n : ℕ) : ∀ᵐ w ∂μ, Z n w ∈ V :=
    (hw.inside n).mono fun _ hv => hv (mem_closedBall_self (abs_nonneg _))
  have bY (n : ℕ) : ∀ᵐ w ∂μ, ‖Y n w‖ ≤ M := (inside n).mono fun _ h' => bd _ h'
  have adapted : Adapted G Y := by
    intro n
    exact (measurable_const.add (measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ h' => h'.1) (stop n) (nn n))).stronglyMeasurable
  refine ⟨W, m, μ, G, Y, e, M, inferInstance, ?_, ?_, bY, ?_, hm, rfl⟩
  · have integ (n) : Integrable (Y n) μ :=
      (integrable_const M).mono' ((adapted n).mono (G.le n)).aestronglyMeasurable (bY n)
    let f := V.indicator (fun z => s+z)
    have hf : Measurable f := (measurable_const.add measurable_id).indicator hV.measurableSet
    have bf (z : ℂ) : ‖f z‖ ≤ M := by
      by_cases hx : z ∈ V
      · simpa [f, hx] using bd z hx
      · simpa [f, hx] using (norm_nonneg _).trans (bd 0 hz)
    have step (n) (A : Set W) (ha : MeasurableSet[G n] A) :
        (∫ w in A, Y (n+1) w ∂μ) = ∫ w in A, Y n w ∂μ := by
      have pos : ∀ᵐ w ∂μ, 0 < radius V (X (T n w) w) :=
        (inside n).mono fun _ hx => (radius_fits hV comp _ hx).1
      refine Eq.trans ?_ ((h.conditional_step (stop n) (nn n) hr pos hf bf ha).trans ?_)
      · apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (inside (n+1))] with w hw'
        change s + Z (n+1) w = f (Z (n+1) w)
        simp [f, hw']
      · apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (hw.inside n)] with w hw'
        refine (circleAverage_congr_sphere (f₂ := fun z => s+z) ?_).trans
          (angular_mean fun _ _ => by fun_prop)
        intro z h'
        exact indicator_of_mem (hw' (sphere_subset_closedBall h')) _
    refine ⟨adapted, fun i j le => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le i) (integ j)
      (fun _ _ _ => (integ i).integrableOn) ?_ (adapted i).aestronglyMeasurable).symm
    intro A ha _
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ n le ih => exact ih.trans (step n A (G.mono le _ ha)).symm
  · filter_upwards [hw.start] with w hw'
    change s + Z 0 w = s
    exact (congrArg (s + ·) hw').trans (add_zero _)
  · filter_upwards [lim, h.paths] with w hw' hp
    have eq : e w = s + out X V w := domainHit_eq ho hp.1
    rw [eq]
    exact hw'.const_add _

end PlanarMotion
end
end BrownianGeometry
