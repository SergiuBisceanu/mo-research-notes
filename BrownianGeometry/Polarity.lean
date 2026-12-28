import BrownianGeometry.Steps
import BrownianGeometry.LogMean

open MeasureTheory Metric Filter Set Real Topology
open scoped ENNReal NNReal

/-!
# A point is polar

Stop in a bounded annulus. At exit the logarithm has two possible values,
so its mean determines the chance of hitting the inner circle. A path
hitting the center before it reaches the outer circle must hit every such
inner circle. Finally, any finite segment of a continuous path is bounded.
-/

namespace BrownianGeometry

variable {W : Type*} [m : MeasurableSpace W] {μ : Measure W}
    {X : ℝ → W → ℂ} {a b : ℂ} {r R : ℝ}

def openAnnulus (b : ℂ) (r R : ℝ) : Set ℂ := {z | r < ‖z - b‖ ∧ ‖z - b‖ < R}

theorem isOpen_annulus (b : ℂ) (r R : ℝ) : IsOpen (openAnnulus b r R) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem annulus_closure {z : ℂ} (hz : z ∈ closure (openAnnulus b r R)) :
    ‖z - b‖ ∈ Icc r R :=
  closure_minimal (s := openAnnulus b r R) (t := (fun z : ℂ ↦ ‖z - b‖) ⁻¹' Icc r R)
    (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    (isClosed_Icc.preimage (continuous_id.sub continuous_const).norm) hz

theorem annulus_frontier {z : ℂ} (hz : z ∈ frontier (openAnnulus b r R)) :
    ‖z - b‖ = r ∨ ‖z - b‖ = R := by
  rw [(isOpen_annulus b r R).frontier_eq] at hz
  obtain ⟨lo, hi⟩ := annulus_closure hz.1
  rcases lo.eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr (hi.eq_or_lt.resolve_right fun h' ↦ hz.2 ⟨h, h'⟩)

/-- Every closed disk in the annulus avoids the pole. -/
theorem annulusLog_circle (hr : 0 < r) {z : ℂ} {s : ℝ}
    (fit : closedBall z |s| ⊆ openAnnulus b r R) :
    circleAverage (fun u ↦ log ‖u - b‖) z s = log ‖z - b‖ := by
  exact annulusLog_circle_of_mean hr fit (fun _ sub hd => angular_mean fun u hu => hd u (sub hu))

noncomputable def annulusExit (X : ℝ → W → ℂ) (b : ℂ) (r R : ℝ) (w : W) : ℂ :=
  X (exitTime (openAnnulus b r R) (fun t ↦ X t w)) w

/-- Scalar exit mean for annuli centered at b, from a. -/
def AnnulusMean (μ : Measure W) (X : ℝ → W → ℂ) (a b : ℂ) : Prop :=
  ∀ r R : ℝ, 0 < r → r < ‖a - b‖ → ‖a - b‖ < R →
    (∫ w, log ‖annulusExit X b r R w - b‖ ∂μ) = log ‖a - b‖

/-- At the exit one of the two boundary radii is attained. -/
theorem annulus_exit_ae (paths : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ X s w) (Ici 0) ∧ X 0 w = a)
    (escapes : ∀ R : ℝ, ∀ᵐ w ∂μ, ∃ t ≥ 0, R ≤ ‖X t w - b‖)
    (inner : r < ‖a - b‖) (outer : ‖a - b‖ < R) :
    ∀ᵐ w ∂μ, annulusExit X b r R w ∈ frontier (openAnnulus b r R) := by
  filter_upwards [paths, escapes R] with w hw he
  obtain ⟨t, ht, ht'⟩ := he
  have ha : X 0 w ∈ openAnnulus b r R := hw.2.symm ▸ (show a ∈ openAnnulus b r R from ⟨inner, outer⟩)
  exact (first_exit (isOpen_annulus b r R) hw.1 ha ⟨t, ht, fun hx ↦ ht'.not_gt hx.2⟩).2.1

/-- The probability of reaching r before R, in a form without division. -/
theorem AnnulusMean.inner_circle [IsProbabilityMeasure μ] (mean : AnnulusMean μ X a b)
    (hr : 0 < r) (inner : r < ‖a - b‖) (outer : ‖a - b‖ < R)
    (meas : Measurable (annulusExit X b r R))
    (wall : ∀ᵐ w ∂μ, annulusExit X b r R w ∈ frontier (openAnnulus b r R)) :
    μ.real {w | ‖annulusExit X b r R w - b‖ = r} * (log R - log r) =
      log R - log ‖a - b‖ := by
  let I := {w | ‖annulusExit X b r R w - b‖ = r}
  have hm : MeasurableSet I :=
    measurableSet_eq_fun (meas.sub measurable_const).norm measurable_const
  have eq : (fun w ↦ log ‖annulusExit X b r R w - b‖) =ᵐ[μ]
      fun w ↦ log R - I.indicator (fun _ ↦ log R - log r) w := by
    filter_upwards [wall] with w hw
    rcases annulus_frontier hw with h | h
    · simp [I, h]
    · simp [I, h, (inner.trans outer).ne']
  have em := mean r R hr inner outer
  rw [integral_congr_ae eq, integral_sub (integrable_const _) ((integrable_const _).indicator hm),
    integral_indicator_const _ hm, integral_const, measureReal_univ_eq_one, one_smul,
    smul_eq_mul] at em
  change μ.real I * (log R - log r) = _
  linarith only [em]

/-- A hit before the trajectory has reached distance R from the pole. -/
def hitInside (X : ℝ → W → ℂ) (b : ℂ) (R : ℝ) : Set W :=
  {w | ∃ t ≥ 0, X t w = b ∧ ∀ s ∈ Icc 0 t, ‖X s w - b‖ < R}

/-- The hit event is contained, up to a null set, in each inner-exit event. -/
theorem hitInside_le (hr : 0 < r)
    (wall : ∀ᵐ w ∂μ, annulusExit X b r R w ∈ frontier (openAnnulus b r R)) :
    μ (hitInside X b R) ≤ μ {w | ‖annulusExit X b r R w - b‖ = r} := by
  apply measure_mono_ae
  filter_upwards [wall] with w hw
  rintro ⟨t, ht, ht', hR⟩
  let T := exitTime (openAnnulus b r R) (fun s ↦ X s w)
  have he : T ≤ t := by
    apply csInf_le (show BddBelow (Ici 0 ∩ (fun s ↦ X s w) ⁻¹' (openAnnulus b r R)ᶜ)
      from ⟨0, fun _ hs ↦ hs.1⟩)
    exact ⟨ht, fun h ↦ (show ¬r < ‖X t w - b‖ by simp [ht', hr.le]) h.1⟩
  exact (annulus_frontier hw).resolve_right (hR T ⟨exitTime_nonneg _ _, he⟩).ne

variable [IsProbabilityMeasure μ]

/-- Shrink the inner circle while keeping the outer one fixed. -/
theorem AnnulusMean.hitInside_null (mean : AnnulusMean μ X a b) (hab : a ≠ b)
    (paths : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ X s w) (Ici 0) ∧ X 0 w = a)
    (escapes : ∀ R : ℝ, ∀ᵐ w ∂μ, ∃ t ≥ 0, R ≤ ‖X t w - b‖)
    (meas : ∀ r R, 0 < r → r < ‖a - b‖ → ‖a - b‖ < R → Measurable (annulusExit X b r R))
    (outer : ‖a - b‖ < R) : μ (hitInside X b R) = 0 := by
  let p := μ.real (hitInside X b R)
  let c := log R - log ‖a - b‖
  have dpos := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  by_contra hp
  have pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  have tiny := tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (log R - c / p))
  obtain ⟨r, hr, inner, small⟩ :=
    (eventually_mem_nhdsWithin.and
      (((gt_mem_nhds dpos).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and tiny)).exists
  have wall := annulus_exit_ae paths escapes inner outer
  have eq := mean.inner_circle hr inner outer (meas _ _ hr inner outer) wall
  have hlow : c < p * (log R - log r) := by
    rw [mul_comm, ← div_lt_iff₀ pos]
    linarith only [small]
  have hbound : p ≤ μ.real {w | ‖annulusExit X b r R w - b‖ = r} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hitInside_le hr wall)
  exact hlow.not_ge ((mul_le_mul_of_nonneg_right hbound
    (sub_nonneg.mpr (log_le_log hr (inner.trans outer).le))).trans_eq eq)

/-- Any hit at finite time occurs inside one of countably many disks.
The statement quantifies over all times on a single full-measure set. -/
theorem AnnulusMean.polar (mean : AnnulusMean μ X a b) (hab : a ≠ b)
    (paths : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ X s w) (Ici 0) ∧ X 0 w = a)
    (escapes : ∀ R : ℝ, ∀ᵐ w ∂μ, ∃ t ≥ 0, R ≤ ‖X t w - b‖)
    (meas : ∀ r R, 0 < r → r < ‖a - b‖ → ‖a - b‖ < R → Measurable (annulusExit X b r R)) :
    ∀ᵐ w ∂μ, ∀ t ≥ 0, X t w ≠ b := by
  have all : ∀ᵐ w ∂μ, ∀ n : ℕ, ‖a - b‖ < n → w ∉ hitInside X b n := by
    refine ae_all_iff.mpr fun n ↦ ?_
    by_cases h : ‖a - b‖ < n
    · simpa only [h, true_implies, ae_iff, not_not, setOf_mem_eq] using
        mean.hitInside_null hab paths escapes meas h
    · exact ae_of_all _ fun _ he ↦ (h he).elim
  filter_upwards [all, paths] with w hw hc
  intro t ht hit
  have cont : ContinuousOn (fun s ↦ ‖X s w - b‖) (Icc 0 t) :=
    ((hc.1.mono Icc_subset_Ici_self).sub continuousOn_const).norm
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht, le_rfl⟩ cont
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖a - b‖ ‖X u w - b‖)
  exact hw n (max_lt_iff.mp hn).1 ⟨t, ht, hit, fun s hs ↦
    (hu (a := s) hs).trans_lt (max_lt_iff.mp hn).2⟩

namespace PlanarMotion

variable {F : Filtration ℝ m}

private theorem annulus_bound (b : ℂ) (r R : ℝ) :
    ∀ z ∈ openAnnulus b r R, |(z - 0).re| ≤ R + ‖b‖ := by
  intro z hz
  rw [sub_zero]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_le_norm_sub_add z b).trans (add_le_add_right hz.2.le _))

omit [IsProbabilityMeasure μ] in
private theorem escapes_center (h : PlanarMotion F μ X) (b : ℂ) (R : ℝ) :
    ∀ᵐ w ∂μ, ∃ t ≥ 0, R ≤ ‖X t w - b‖ := by
  filter_upwards [h.gaussian.escapes (R + ‖b‖)] with w hw
  obtain ⟨t, ht, out⟩ := hw
  rw [sub_zero] at out
  exact ⟨t, ht, le_of_add_le_add_right ((out.le.trans (Complex.abs_re_le_norm _)).trans
    (norm_le_norm_sub_add _ b))⟩

/-- Apply the exit mean theorem to log distance on a bounded annulus.
Its singularity lies strictly outside the closed annulus. -/
theorem annulusMean (h : PlanarMotion F μ X) (b : ℂ) : AnnulusMean μ X 0 b := by
  intro r R hr inner outer
  let U := openAnnulus b r R
  let f := fun z : ℂ ↦ log ‖z - b‖
  have bd : Bornology.IsBounded U := by
    refine (isBounded_iff_subset_closedBall b).mpr ⟨R, fun z hz ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hz.2.le
  have hc : ContinuousOn f (closure U) :=
    (continuous_id.sub continuous_const).norm.continuousOn.log
      (fun _ hz ↦ (hr.trans_le (annulus_closure hz).1).ne')
  have bound (z : ℂ) (hz : z ∈ U) :
      ‖Complex.ofRealCLM (f z)‖ ≤ max |log r| |log R| := by
    rw [Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
    have lo : log r ≤ f z := log_le_log hr hz.1.le
    have hi : f z ≤ log R := log_le_log (hr.trans hz.1) hz.2.le
    exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_left _ _))).trans lo,
      hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have eq := h.exit_mean (isOpen_annulus b r R) ⟨inner, outer⟩ bd
    (Complex.ofRealCLM.continuous.comp_continuousOn hc) bound
    (fun z s fit ↦ by
      have hi : CircleIntegrable f z s := (hc.mono
        (fun _ hu ↦ subset_closure (fit (sphere_subset_closedBall hu)))).circleIntegrable'
      exact (Complex.ofRealCLM.circleAverage_comp_comm hi).trans
        (congrArg Complex.ofReal (annulusLog_circle hr fit)))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  exact eq

/-- A fixed point distinct from the initial point is almost surely never hit. -/
theorem points_polar (h : PlanarMotion F μ X) (hb : b ≠ 0) :
    ∀ᵐ w ∂μ, ∀ t ≥ 0, X t w ≠ b :=
  (h.annulusMean b).polar hb.symm h.paths (h.escapes_center b)
    (fun r R _ _ _ ↦ h.gaussian.measurable_exitPoint h.complete (isOpen_annulus b r R)
      h.adapted (h.paths.mono fun _ hw ↦ hw.1) (annulus_bound b r R))

/-- The exit law has no atoms. A horizontal bound suffices, so this also
applies to a vertical strip. -/
theorem exit_noAtoms (h : PlanarMotion F μ X) {U : Set ℂ} (ho : IsOpen U) (hz : 0 ∈ U)
    (bound : ∀ z ∈ U, |(z - 0).re| ≤ R) : NoAtoms (μ.map (out X U)) := by
  have hm : Measurable (out X U) := h.gaussian.measurable_exitPoint h.complete ho h.adapted
    (h.paths.mono fun _ hw ↦ hw.1) bound
  constructor
  intro b
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  have miss : ∀ᵐ w ∂μ, out X U w ≠ b := by
    rcases eq_or_ne b 0 with rfl | hb
    · filter_upwards [h.gaussian.exit_ae ho hz h.paths bound] with w hw
      have wall : out X U w ∈ frontier U := hw.2.1
      rw [ho.frontier_eq] at wall
      exact fun he ↦ wall.2 (he.symm ▸ hz)
    · exact (h.points_polar hb).mono fun w hw ↦ hw _ (exitTime_nonneg _ _)
  simpa only [preimage, mem_singleton_iff, not_not] using ae_iff.mp miss

end PlanarMotion
end BrownianGeometry
