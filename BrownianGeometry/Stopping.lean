import BrownianGeometry.Exit
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter Set MeasureTheory Topology TopologicalSpace
open scoped ENNReal

/-!
# Stopping at the boundary

On a compact time interval, the distance of a continuous path from a
closed set attains its minimum. This minimum can be read from countably
many observations even when none of the observation times is a hit.

The real-valued exitTime uses the convention sInf ∅ = 0. For the stopping
time assertion we require eventual exit on every path, or almost sure
exit when all null events are known at every time. Only continuity from
time zero onwards is needed.
-/

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W} {ℱ : Filtration ℝ m}
    {B : ℝ → W → ℂ} {Ω : Set ℂ} {b : ℝ → ℂ}

theorem exitTime_nonneg (Ω : Set ℂ) (b : ℝ → ℂ) : 0 ≤ exitTime Ω b :=
  Real.sInf_nonneg fun _ hs ↦ hs.1

/-- The sublevel event records any hit up to and including t. -/
theorem exitTime_le_iff_hit (ho : IsOpen Ω) (hc : ContinuousOn b (Ici 0))
    (he : ∃ s, 0 ≤ s ∧ b s ∉ Ω) (t : ℝ) :
    exitTime Ω b ≤ t ↔ ∃ s ∈ Icc 0 t, b s ∉ Ω := by
  let E := Ici (0 : ℝ) ∩ b ⁻¹' Ωᶜ
  have closed : IsClosed E := hc.preimage_isClosed_of_isClosed isClosed_Ici ho.isClosed_compl
  have lower : BddBelow E := ⟨0, fun _ hs ↦ hs.1⟩
  have first : exitTime Ω b ∈ E := closed.csInf_mem he lower
  exact ⟨fun h ↦ ⟨exitTime Ω b, ⟨first.1, h⟩, first.2⟩,
    fun ⟨_, hs, out⟩ ↦ (csInf_le lower ⟨hs.1, out⟩).trans hs.2⟩

/-- Sample the entire closed time interval, including possible contact at
its endpoints. The extended distance also handles the empty target. -/
theorem hit_iff_sample_minimum (ho : IsOpen Ω) (hc : ContinuousOn b (Ici 0))
    {t : ℝ} {d : ℕ → Icc 0 t} (hd : DenseRange d) :
    (∃ s ∈ Icc 0 t, b s ∉ Ω) ↔ (⨅ n, EMetric.infEdist (b (d n)) Ωᶜ) = 0 := by
  let f : Icc 0 t → ℝ≥0∞ := fun s ↦ EMetric.infEdist (b s) Ωᶜ
  have cont : Continuous f :=
    EMetric.continuous_infEdist.comp (hc.mono Icc_subset_Ici_self).restrict
  let a := ⨅ n, f (d n)
  have lower (s : Icc 0 t) : a ≤ f s :=
    hd.induction_on (p := fun s ↦ a ≤ f s) s (isClosed_le continuous_const cont)
      fun n ↦ iInf_le _ n
  constructor
  · rintro ⟨s, hs, out⟩
    exact nonpos_iff_eq_zero.mp ((lower ⟨s, hs⟩).trans_eq
      (EMetric.infEdist_zero_of_mem out))
  · intro zero
    obtain ⟨s, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨d 0, mem_univ _⟩ cont.continuousOn
    have le : f s ≤ a := le_iInf fun n ↦ hmin (mem_univ (d n))
    exact ⟨s, s.property, (EMetric.mem_iff_infEdist_zero_of_closed ho.isClosed_compl).mpr
      (nonpos_iff_eq_zero.mp (le.trans_eq zero))⟩

private theorem sampled_event (hB : Adapted ℱ B) {t : ℝ} (d : ℕ → Icc 0 t) :
    MeasurableSet[ℱ t] {w | (⨅ n, EMetric.infEdist (B (d n) w) Ωᶜ) = 0} := by
  have dist (n : ℕ) : Measurable[ℱ t] (fun w ↦ EMetric.infEdist (B (d n) w) Ωᶜ) :=
    EMetric.continuous_infEdist.measurable.comp
      ((hB (d n)).mono (ℱ.mono (d n).property.2)).measurable
  exact (Measurable.iInf dist) (measurableSet_singleton 0)

/-- This event is measurable at time t even if some paths never exit. -/
theorem measurableSet_hit_by (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0)) (t : ℝ) :
    MeasurableSet[ℱ t] {w | ∃ s ∈ Icc 0 t, B s w ∉ Ω} := by
  by_cases ht : 0 ≤ t
  · letI : Nonempty (Icc 0 t) := ⟨⟨0, le_rfl, ht⟩⟩
    obtain ⟨d, hd⟩ := exists_dense_seq (Icc 0 t)
    exact (sampled_event (Ω := Ω) hB d).congr
      (Set.ext fun w ↦ (hit_iff_sample_minimum ho (hc w) hd).symm)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge ht)]

/-- No regularity of the filtration is required for pathwise continuous
trajectories that eventually leave Ω. -/
theorem isStoppingTime_exitTime (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0))
    (he : ∀ w, ∃ s, 0 ≤ s ∧ B s w ∉ Ω) :
    IsStoppingTime ℱ (fun w ↦ exitTime Ω (fun s ↦ B s w)) := fun t ↦
  (measurableSet_hit_by ho hB hc t).congr
    (Set.ext fun w ↦ (exitTime_le_iff_hit ho (hc w) (he w) t).symm)

/-- Joint evaluation on an interval follows from continuity in time and
measurability at each fixed time. -/
private theorem measurable_sample {J : Set ℝ} {τ : W → ℝ}
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) J)
    (hB : ∀ s ∈ J, StronglyMeasurable (B s))
    (ht : Measurable τ) (inside : ∀ w, τ w ∈ J) :
    Measurable (stoppedValue B τ) := by
  have joint : StronglyMeasurable (Function.uncurry (fun s : J ↦ B s)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun w ↦ (hc w).restrict) (fun s ↦ hB s s.property)
  exact joint.measurable.comp ((ht.subtype_mk (h := inside)).prodMk measurable_id)

/-- The sampled position is measurable for the stopped sigma field.
Truncate the clock at t to evaluate using observations in [0,t]. -/
theorem measurable_nonneg_stoppedValue (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0))
    {τ : W → ℝ} (ht : IsStoppingTime ℱ τ) (hn : ∀ w, 0 ≤ τ w) :
    Measurable[ht.measurableSpace] (stoppedValue B τ) := by
  intro E hE t
  by_cases pos : 0 ≤ t
  · have hm : Measurable[ℱ t] (stoppedValue B (fun w ↦ min (τ w) t)) :=
      measurable_sample (J := Icc 0 t) (fun w ↦ (hc w).mono Icc_subset_Ici_self)
        (fun s hs ↦ (hB s).mono (ℱ.mono hs.2))
        ((ht.min_const t).measurable_of_le fun w ↦ min_le_right _ _)
        (fun w ↦ ⟨le_min (hn w) pos, min_le_right _ _⟩)
    refine ((hm hE).inter (ht t)).congr ?_
    ext w
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, stoppedValue, and_congr_left_iff]
    intro hw
    rw [min_eq_left hw]
  · have empty : {w | τ w ≤ t} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw ↦ pos ((hn w).trans hw)
    simp only [empty, inter_empty, MeasurableSet.empty]

/-- Exit location, measurable already at the instant of exit. -/
theorem measurable_exitPoint_at_exit (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0))
    (he : ∀ w, ∃ s, 0 ≤ s ∧ B s w ∉ Ω) :
    Measurable[(isStoppingTime_exitTime ho hB hc he).measurableSpace]
      (fun w ↦ B (exitTime Ω (fun s ↦ B s w)) w) :=
  measurable_nonneg_stoppedValue hB hc (isStoppingTime_exitTime ho hB hc he)
    (fun _ ↦ exitTime_nonneg _ _)

/-- Even on an uncompleted space with nonexiting paths the real clock
is globally measurable. Its value on the event of no hit is zero. -/
theorem measurable_exitTime (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0)) :
    Measurable (fun w ↦ exitTime Ω (fun s ↦ B s w)) := by
  let hit (t : ℝ) := {w | ∃ s ∈ Icc 0 t, B s w ∉ Ω}
  let ever := ⋃ n : ℕ, hit n
  have observed (t : ℝ) : MeasurableSet (hit t) := ℱ.le t _ (measurableSet_hit_by ho hB hc t)
  have known : MeasurableSet ever := MeasurableSet.iUnion fun n ↦ observed n
  have leaves (w : W) : w ∈ ever ↔ ∃ s, 0 ≤ s ∧ B s w ∉ Ω := by
    constructor
    · intro hw
      obtain ⟨_, s, hs, out⟩ := mem_iUnion.mp hw
      exact ⟨s, hs.1, out⟩
    · rintro ⟨s, hs, out⟩
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact mem_iUnion.mpr ⟨n, s, ⟨hs, hn⟩, out⟩
  apply measurable_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · refine ((observed t).union known.compl).congr ?_
    ext w
    change (w ∈ hit t ∨ w ∉ ever) ↔ exitTime Ω (fun s ↦ B s w) ≤ t
    by_cases hw : w ∈ ever
    · rw [or_iff_left (not_not.mpr hw)]
      exact (exitTime_le_iff_hit ho (hc w) ((leaves w).mp hw) t).symm
    · have empty : Ici (0 : ℝ) ∩ (fun s ↦ B s w) ⁻¹' Ωᶜ = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun s hs ↦ hw ((leaves w).mpr ⟨s, hs⟩)
      rw [exitTime, empty, Real.sInf_empty]
      exact iff_of_true (Or.inr hw) ht
  · have out (w : W) : ¬exitTime Ω (fun s ↦ B s w) ≤ t :=
      fun le ↦ ht ((exitTime_nonneg _ _).trans le)
    have empty : (fun w ↦ exitTime Ω (fun s ↦ B s w)) ⁻¹' Iic t = ∅ :=
      eq_empty_iff_forall_notMem.mpr out
    rw [empty]
    exact MeasurableSet.empty

/-- The exit location as an ordinary random variable. On paths that never
leave the open set this is the starting position. -/
theorem measurable_exitPoint (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ w, ContinuousOn (fun s ↦ B s w) (Ici 0)) :
    Measurable (fun w ↦ B (exitTime Ω (fun s ↦ B s w)) w) :=
  measurable_sample hc (fun s _ ↦ (hB s).mono (ℱ.le s))
    (measurable_exitTime ho hB hc) (fun _ ↦ exitTime_nonneg _ _)

section AlmostSure

variable {μ : Measure W}

/-- The usual completeness condition on the filtration. -/
def KnowsNullEvents (ℱ : Filtration ℝ m) (μ : Measure W) : Prop :=
  ∀ t (N : Set W), μ N = 0 → MeasurableSet[ℱ t] N

private theorem measurableSet_of_ae {m' : MeasurableSpace W}
    (complete : ∀ N : Set W, μ N = 0 → MeasurableSet[m'] N)
    {s u : Set W} (hs : MeasurableSet[m'] s) (eq : s =ᵐ[μ] u) :
    MeasurableSet[m'] u := by
  obtain ⟨hl, hr⟩ := ae_eq_set.mp eq
  refine ((hs.diff (complete _ hl)).union (complete _ hr)).congr ?_
  ext w
  simp only [mem_union, mem_diff]
  tauto

/-- Under completeness one can discard an exceptional set of paths,
including paths on which the set of exit times is empty. -/
theorem isStoppingTime_exitTime_ae (complete : KnowsNullEvents ℱ μ)
    (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ B s w) (Ici 0))
    (he : ∀ᵐ w ∂μ, ∃ s, 0 ≤ s ∧ B s w ∉ Ω) :
    IsStoppingTime ℱ (fun w ↦ exitTime Ω (fun s ↦ B s w)) := by
  intro t
  by_cases ht : 0 ≤ t
  · letI : Nonempty (Icc 0 t) := ⟨⟨0, le_rfl, ht⟩⟩
    obtain ⟨d, hd⟩ := exists_dense_seq (Icc 0 t)
    refine measurableSet_of_ae (complete t) (sampled_event (Ω := Ω) hB d) ?_
    filter_upwards [hc, he] with w cont leave
    exact propext ((hit_iff_sample_minimum ho cont hd).symm.trans
      (exitTime_le_iff_hit ho cont leave t).symm)
  · have out (w : W) : ¬exitTime Ω (fun s ↦ B s w) ≤ t :=
      fun le ↦ ht ((exitTime_nonneg _ _).trans le)
    simp [out]

/-- On the null set of discontinuous paths replace the process by zero
while keeping the original clock. This gives measurability for the original
process at that clock because the stopped sigma field contains null sets. -/
theorem measurable_nonneg_stoppedValue_ae (complete : KnowsNullEvents ℱ μ)
    (hB : Adapted ℱ B) (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ B s w) (Ici 0))
    {τ : W → ℝ} (ht : IsStoppingTime ℱ τ) (hn : ∀ w, 0 ≤ τ w) :
    Measurable[ht.measurableSpace] (stoppedValue B τ) := by
  let G := {w | ContinuousOn (fun s ↦ B s w) (Ici 0)}
  have mg (t : ℝ) : MeasurableSet[ℱ t] G :=
    by simpa only [compl_compl] using (complete t Gᶜ (ae_iff.mp hc)).compl
  let C := fun t ↦ G.indicator (B t)
  have adapted : Adapted ℱ C := fun t ↦ (hB t).indicator (mg t)
  have continuous (w : W) : ContinuousOn (fun t ↦ C t w) (Ici 0) := by
    by_cases hw : w ∈ G
    · simpa only [C, indicator_of_mem hw] using (show ContinuousOn (fun t ↦ B t w) (Ici 0) from hw)
    · simp only [C, indicator_of_notMem hw]
      exact continuousOn_const
  have null (N : Set W) (hN : μ N = 0) : MeasurableSet[ht.measurableSpace] N :=
    fun t ↦ complete t _ (measure_inter_null_of_null_left _ hN)
  intro E hE
  refine measurableSet_of_ae null (measurable_nonneg_stoppedValue adapted continuous ht hn hE) ?_
  filter_upwards [hc] with w hw
  change (C (τ w) w ∈ E) = (B (τ w) w ∈ E)
  rw [show C (τ w) w = B (τ w) w from indicator_of_mem (show w ∈ G from hw) _]

/-- A horizontal Gaussian marginal and confinement between vertical lines
give the needed almost sure exit, for a bounded domain or an infinite strip. -/
theorem HorizontalMarginals.stopping_exit {a : ℂ} (h : HorizontalMarginals μ B a)
    (complete : KnowsNullEvents ℱ μ) (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ B s w) (Ici 0))
    {R : ℝ} (bound : ∀ z ∈ Ω, |(z - a).re| ≤ R) :
    IsStoppingTime ℱ (fun w ↦ exitTime Ω (fun s ↦ B s w)) := by
  apply isStoppingTime_exitTime_ae complete ho hB hc
  filter_upwards [h.escapes R] with w hw
  obtain ⟨t, ht, out⟩ := hw
  exact ⟨t, ht, fun hx ↦ out.not_ge (bound _ hx)⟩

theorem HorizontalMarginals.measurable_exitTime {a : ℂ} (h : HorizontalMarginals μ B a)
    (complete : KnowsNullEvents ℱ μ) (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ B s w) (Ici 0))
    {R : ℝ} (bound : ∀ z ∈ Ω, |(z - a).re| ≤ R) :
    Measurable (fun w ↦ exitTime Ω (fun s ↦ B s w)) := by
  have stop := h.stopping_exit complete ho hB hc bound
  exact stop.measurable.mono stop.measurableSpace_le le_rfl

theorem HorizontalMarginals.measurable_exitPoint {a : ℂ} (h : HorizontalMarginals μ B a)
    (complete : KnowsNullEvents ℱ μ) (ho : IsOpen Ω) (hB : Adapted ℱ B)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun s ↦ B s w) (Ici 0))
    {R : ℝ} (bound : ∀ z ∈ Ω, |(z - a).re| ≤ R) :
    Measurable (fun w ↦ B (exitTime Ω (fun s ↦ B s w)) w) := by
  have stop := h.stopping_exit complete ho hB hc bound
  exact (measurable_nonneg_stoppedValue_ae complete hB hc stop
    (fun _ ↦ exitTime_nonneg _ _)).mono stop.measurableSpace_le le_rfl

end AlmostSure

end BrownianGeometry
