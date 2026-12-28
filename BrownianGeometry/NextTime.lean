import BrownianGeometry.Stopping
import BrownianGeometry.Sampling
import BrownianGeometry.Markov

open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace Metric

/-!
# Sampling successively at exits from circles

At a stopping time T choose the radius from the current position. To read
the next exit by time t we only need the centre at T ∧ t and the path at
times (T ∧ t) ∨ s for a countable dense set of s in [0,t]. The maximum
of the distance from the centre is attained, even for a tangential hit.
-/

namespace BrownianGeometry

noncomputable section

variable {b : ℝ → ℂ} {ρ : ℂ → ℝ} {a : ℂ} {s t : ℝ}

/-- The next time in the original clock. The elapsed time starts at zero. -/
def circleNext (b : ℝ → ℂ) (ρ : ℂ → ℝ) (s : ℝ) : ℝ :=
  s + exitTime (ball 0 (ρ (b s))) (fun u ↦ b (s + u) - b s)

theorem le_circleNext (b : ℝ → ℂ) (ρ : ℂ → ℝ) (s : ℝ) : s ≤ circleNext b ρ s :=
  le_add_of_nonneg_right (exitTime_nonneg _ _)

/-- The path reaches every finite distance after every nonnegative start. -/
def LeavesCircles (b : ℝ → ℂ) : Prop :=
  ∀ s ≥ 0, ∀ R : ℝ, ∃ u ≥ 0, R ≤ dist (b (s + u)) (b s)

private theorem shifted_continuous (hc : ContinuousOn b (Ici 0)) (hs : 0 ≤ s) :
    ContinuousOn (fun u ↦ b (s + u) - b s) (Ici 0) :=
  (hc.comp (continuous_const.add continuous_id).continuousOn
    (fun _ hu ↦ add_nonneg hs hu)).sub continuousOn_const

private theorem shifted_exit {R : ℝ} (he : ∃ u ≥ 0, R ≤ dist (b (s + u)) (b s)) :
    ∃ u ≥ 0, b (s + u) - b s ∉ ball (0 : ℂ) R := by
  simpa only [mem_ball, dist_zero_right, ← dist_eq_norm, not_lt] using he

theorem circleNext_le_iff (hc : ContinuousOn b (Ici 0)) (hs : 0 ≤ s)
    (he : ∃ u ≥ 0, ρ (b s) ≤ dist (b (s + u)) (b s)) :
    circleNext b ρ s ≤ t ↔ ∃ z ∈ Icc s t, ρ (b s) ≤ dist (b z) (b s) := by
  rw [circleNext, add_comm, ← le_sub_iff_add_le,
    exitTime_le_iff_hit isOpen_ball (shifted_continuous hc hs) (shifted_exit he)]
  simp only [mem_ball, dist_zero_right, ← dist_eq_norm, not_lt]
  constructor
  · rintro ⟨u, hu, out⟩
    exact ⟨s + u, ⟨le_add_of_nonneg_right hu.1, by linarith [hu.2]⟩, out⟩
  · rintro ⟨z, hz, out⟩
    exact ⟨z - s, ⟨sub_nonneg.mpr hz.1, sub_le_sub_right hz.2 _⟩, by rwa [add_sub_cancel]⟩

/-- A maximum detected on a dense sequence need not occur at a sampled time. -/
private theorem sampled_max {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {d : ℕ → I} (hd : DenseRange d) {f : I → ℝ} (hf : Continuous f) {r : ℝ} :
    r ≤ (⨆ n, f (d n)) ↔ ∃ z, r ≤ f z := by
  obtain ⟨x, _, mx⟩ := isCompact_univ.exists_isMaxOn ⟨d 0, mem_univ _⟩ hf.continuousOn
  have bound (z : I) := mx (mem_univ z)
  have bd : BddAbove (range fun n ↦ f (d n)) :=
    ⟨f x, forall_mem_range.mpr fun n ↦ bound (d n)⟩
  refine ⟨fun h ↦ ⟨x, h.trans (ciSup_le fun n ↦ bound (d n))⟩, ?_⟩
  rintro ⟨z, hz⟩
  exact hz.trans (hd.induction_on (p := fun y ↦ f y ≤ ⨆ n, f (d n)) z
    (isClosed_le hf continuous_const) (le_ciSup bd))

/-- At time t we may truncate s at t. Every path evaluation on the right
occurs no later than t. -/
theorem circleNext_observed (hc : ContinuousOn b (Ici 0)) (hs : 0 ≤ s)
    (he : ∃ u ≥ 0, ρ (b s) ≤ dist (b (s + u)) (b s))
    {d : ℕ → Icc 0 t} (hd : DenseRange d) :
    circleNext b ρ s ≤ t ↔ s ≤ t ∧
      ρ (b (min s t)) ≤ ⨆ n, dist (b (max (min s t) (d n))) (b (min s t)) := by
  have cont : Continuous (fun z : Icc 0 t ↦ dist (b (max s z)) (b s)) :=
    (hc.comp_continuous (continuous_const.max continuous_subtype_val)
      (fun z ↦ hs.trans (le_max_left _ _))).dist continuous_const
  rw [circleNext_le_iff hc hs he]
  constructor
  · rintro ⟨z, hz, out⟩
    have le := hz.1.trans hz.2
    refine ⟨le, ?_⟩
    rw [min_eq_left le]
    apply (sampled_max hd cont).mpr
    exact ⟨⟨z, hs.trans hz.1, hz.2⟩, by simpa only [max_eq_right hz.1] using out⟩
  · rintro ⟨le, h⟩
    rw [min_eq_left le] at h
    obtain ⟨z, hz⟩ := (sampled_max hd cont).mp h
    exact ⟨max s z, ⟨le_max_left _ _, max_le le z.property.2⟩, hz⟩

/-- At positive radius there is a genuine first circle hit, with no earlier
contact, measured in the original time parameter. -/
theorem circleNext_spec (hc : ContinuousOn b (Ici 0)) (hs : 0 ≤ s)
    (he : LeavesCircles b) (hr : 0 < ρ (b s)) :
    s < circleNext b ρ s ∧ dist (b (circleNext b ρ s)) (b s) = ρ (b s) ∧
      ∀ z ∈ Ico s (circleNext b ρ s), dist (b z) (b s) < ρ (b s) := by
  obtain ⟨pos, hit, _⟩ := first_exit isOpen_ball (shifted_continuous hc hs)
    (by simpa using mem_ball_self (x := (0 : ℂ)) hr) (shifted_exit (he s hs (ρ (b s))))
  rw [frontier_ball _ hr.ne', mem_sphere, dist_zero_right, ← dist_eq_norm] at hit
  refine ⟨lt_add_of_pos_right _ pos, hit, fun z hz ↦ lt_of_not_ge fun out ↦ ?_⟩
  exact hz.2.not_ge ((circleNext_le_iff hc hs (he s hs _)).mpr ⟨z, ⟨hz.1, le_rfl⟩, out⟩)

variable {W : Type*} {m : MeasurableSpace W} {ℱ : Filtration ℝ m}
    {X : ℝ → W → ℂ} {T : W → ℝ} {μ : Measure W}

/-- A single event of full measure suffices for all centres, radii and times.
A continuous path has bounded range up to s. An excursion far beyond that
bound must come after s. -/
theorem HorizontalMarginals.leavesCircles (h : HorizontalMarginals μ X a)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0)) :
    ∀ᵐ w ∂μ, LeavesCircles (fun t ↦ X t w) := by
  have far : ∀ᵐ w ∂μ, ∀ n : ℕ, ∃ t ≥ 0, (n : ℝ) < |(X t w - a).re| :=
    ae_all_iff.mpr fun n ↦ h.escapes n
  filter_upwards [hc, far] with w cont unbounded
  intro s hs R
  let f := fun u ↦ dist (X u w) a
  have cf : ContinuousOn f (Icc 0 s) :=
    continuous_dist.comp_continuousOn ((cont.mono Icc_subset_Ici_self).prodMk continuousOn_const)
  obtain ⟨z, _, bound⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) cf
  obtain ⟨n, hn⟩ := exists_nat_ge (max (f z) (R + f s))
  obtain ⟨u, hu, out⟩ := unbounded n
  have large : max (f z) (R + f s) < f u := hn.trans_lt
    (out.trans_le (by rw [show f u = ‖X u w - a‖ from dist_eq_norm _ _]
                      exact Complex.abs_re_le_norm _))
  have late : s < u := lt_of_not_ge fun le ↦
    ((le_max_left _ _).trans_lt large).not_ge (bound (a := u) ⟨hu, le⟩)
  refine ⟨u - s, sub_nonneg.mpr late.le, ?_⟩
  rw [add_sub_cancel]
  exact le_of_add_le_add_right
    (((le_max_right _ _).trans large.le).trans (dist_triangle _ (X s w) _))

/-- The centre and radius are chosen from the observation at T. -/
def nextTime (X : ℝ → W → ℂ) (ρ : ℂ → ℝ) (T : W → ℝ) (w : W) : ℝ :=
  circleNext (fun s ↦ X s w) ρ (T w)

/-- The location and the radius are both known at T. -/
theorem measurable_centre_radius (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (stop : IsStoppingTime ℱ T) (hn : ∀ w, 0 ≤ T w) (hr : Measurable ρ) :
    Measurable[stop.measurableSpace] (fun w ↦ (X (T w) w, ρ (X (T w) w))) := by
  have c := measurable_nonneg_stoppedValue_ae complete adapted hc stop hn
  exact c.prodMk (hr.comp c)

/-- At each t the distance test involves countably many positions stopped by t. -/
private theorem observed_measurable (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (stop : IsStoppingTime ℱ T) (hn : ∀ w, 0 ≤ T w) (hr : Measurable ρ)
    (ht : 0 ≤ t) (d : ℕ → Icc 0 t) :
    MeasurableSet[ℱ t] {w | T w ≤ t ∧ ρ (X (min (T w) t) w) ≤
      ⨆ n, dist (X (max (min (T w) t) (d n)) w) (X (min (T w) t) w)} := by
  let U := fun w ↦ min (T w) t
  have hu : ∀ w, 0 ≤ U w := fun w ↦ le_min (hn w) ht
  have hu' : ∀ w, U w ≤ t := fun w ↦ min_le_right _ _
  have start : IsStoppingTime ℱ U := stop.min_const t
  have pos : Measurable[ℱ t] (stoppedValue X U) :=
    (measurable_nonneg_stoppedValue_ae complete adapted hc start hu).mono
      (start.measurableSpace_le_of_le_const hu') le_rfl
  have obs (n : ℕ) : Measurable[ℱ t]
      (fun w ↦ dist (X (max (U w) (d n)) w) (X (U w) w)) := by
    have later := start.max_const (d n)
    have val : Measurable[ℱ t] (stoppedValue X (fun w ↦ max (U w) (d n))) :=
      (measurable_nonneg_stoppedValue_ae complete adapted hc later
        (fun w ↦ (hu w).trans (le_max_left _ _))).mono
        (later.measurableSpace_le_of_le_const fun w ↦ max_le (hu' w) (d n).property.2) le_rfl
    exact @Measurable.dist ℂ W _ _ _ (ℱ t) _ _ _ val pos
  exact (stop t).inter (measurableSet_le (hr.comp pos) (Measurable.iSup obs))

/-- The next exit is a stopping time. Only eventual escape from the chosen
ball is needed. The radius may vanish off the region of interest. -/
theorem isStoppingTime_nextTime (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (stop : IsStoppingTime ℱ T) (hn : ∀ w, 0 ≤ T w) (hr : Measurable ρ)
    (he : ∀ᵐ w ∂μ, ∃ u ≥ 0, ρ (X (T w) w) ≤ dist (X (T w + u) w) (X (T w) w)) :
    IsStoppingTime ℱ (nextTime X ρ T) := by
  intro t
  by_cases ht : 0 ≤ t
  · letI : Nonempty (Icc 0 t) := ⟨⟨0, le_rfl, ht⟩⟩
    obtain ⟨d, hd⟩ := exists_dense_seq (Icc 0 t)
    let E := {w | T w ≤ t ∧ ρ (X (min (T w) t) w) ≤
      ⨆ n, dist (X (max (min (T w) t) (d n)) w) (X (min (T w) t) w)}
    have measurable : MeasurableSet[ℱ t] E :=
      observed_measurable complete adapted hc stop hn hr ht d
    have eq : E =ᵐ[μ] {w | nextTime X ρ T w ≤ t} := by
      filter_upwards [hc, he] with w cont esc
      exact propext (circleNext_observed cont (hn w) esc hd).symm
    obtain ⟨hl, hr'⟩ := ae_eq_set.mp eq
    refine ((measurable.diff (complete t _ hl)).union (complete t _ hr')).congr ?_
    ext w
    simp only [mem_union, mem_diff]
    tauto
  · have out (w : W) : ¬nextTime X ρ T w ≤ t :=
      fun le ↦ ht ((hn w).trans ((le_circleNext _ _ _).trans le))
    simp [out]

theorem HorizontalMarginals.next_stopping (h : HorizontalMarginals μ X a)
    (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (stop : IsStoppingTime ℱ T) (hn : ∀ w, 0 ≤ T w) (hr : Measurable ρ) :
    IsStoppingTime ℱ (nextTime X ρ T) :=
  isStoppingTime_nextTime complete adapted hc stop hn hr
    ((h.leavesCircles hc).mono fun w esc ↦ esc _ (hn w) _)

/-- Start at zero and repeat the same radius rule. -/
def sampleTime (X : ℝ → W → ℂ) (ρ : ℂ → ℝ) : ℕ → W → ℝ :=
  Nat.rec (motive := fun _ => W → ℝ) (fun _ => 0) (fun _ => nextTime X ρ)

theorem sampleTime_nonneg (X : ℝ → W → ℂ) (ρ : ℂ → ℝ) (n : ℕ) (w : W) :
    0 ≤ sampleTime X ρ n w := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_circleNext (fun s ↦ X s w) ρ (sampleTime X ρ n w))

theorem isStoppingTime_sampleTime (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (hr : Measurable ρ) (esc : ∀ᵐ w ∂μ, LeavesCircles (fun t ↦ X t w)) (n : ℕ) :
    IsStoppingTime ℱ (sampleTime X ρ n) := by
  induction n with
  | zero => exact isStoppingTime_const ℱ 0
  | succ n ih =>
    exact isStoppingTime_nextTime complete adapted hc ih (sampleTime_nonneg _ _ n) hr
      (esc.mono fun w he ↦ he _ (sampleTime_nonneg _ _ n w) _)

theorem HorizontalMarginals.sampleTime_stopping (h : HorizontalMarginals μ X a)
    (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0)) (hr : Measurable ρ)
    (n : ℕ) : IsStoppingTime ℱ (sampleTime X ρ n) :=
  isStoppingTime_sampleTime complete adapted hc hr (h.leavesCircles hc) n

theorem HorizontalMarginals.measurable_sample (h : HorizontalMarginals μ X a)
    (complete : KnowsNullEvents ℱ μ) (adapted : Adapted ℱ X)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0)) (hr : Measurable ρ)
    (n : ℕ) : Measurable (stoppedValue X (sampleTime X ρ n)) := by
  have stop := h.sampleTime_stopping complete adapted hc hr n
  exact (measurable_nonneg_stoppedValue_ae complete adapted hc stop (sampleTime_nonneg _ _ _)).mono
    stop.measurableSpace_le le_rfl

/-- At every sample, the centre and radius are independent of the restarted
increments. The deterministic-time hypotheses are those of strong_markov_real. -/
theorem HorizontalMarginals.sample_restart_product [IsProbabilityMeasure μ]
    (h : HorizontalMarginals μ X 0) (complete : KnowsNullEvents ℱ μ)
    (adapted : Adapted ℱ X) (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t ↦ X t w) (Ici 0))
    (hr : Measurable ρ)
    (stat : ∀ t ≥ 0, μ.map (restart X (fun _ ↦ t)) = μ.map (trajectory X))
    (ind : ∀ t ≥ 0, Indep (ℱ t)
      (MeasurableSpace.comap (restart X (fun _ ↦ t)) inferInstance) μ) (n : ℕ) :
    let T := sampleTime X ρ n
    let Y := fun w ↦ (X (T w) w, ρ (X (T w) w))
    μ.map (fun w ↦ (Y w, restart X T w)) = (μ.map Y).prod (μ.map (trajectory X)) := by
  intro T Y
  have stop := h.sampleTime_stopping complete adapted hc hr n
  have past : Measurable[stop.measurableSpace] Y :=
    measurable_centre_radius complete adapted hc stop (sampleTime_nonneg _ _ n) hr
  have hm : Measurable Y := past.mono stop.measurableSpace_le le_rfl
  obtain ⟨hl, hi⟩ := strong_markov_real stop (sampleTime_nonneg _ _ n)
    (fun t _ ↦ ((adapted t).mono (ℱ.le t)).measurable) hc stat ind
  rw [← hl.map_eq, ← indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hl.aemeasurable_fst]
  exact (Indep_iff _ _ μ).mpr fun _ _ one two ↦
    (Indep_iff _ _ μ).mp hi _ _ (past.comap_le _ one) two

end
end BrownianGeometry
