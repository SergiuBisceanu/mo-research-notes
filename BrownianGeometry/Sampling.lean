import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open Set Filter Topology

/-!
# Sampling a path at successive exits from balls

These are deterministic statements. The clock of a path sampled on circles
cannot accumulate before the lifetime. Controlling the motion between hits
then transfers a limit or a tube constraint from the samples to the full path.
-/

namespace BrownianGeometry

variable {X : Type*} [PseudoMetricSpace X] {τ : ℝ} {t : ℕ → ℝ} {b : ℝ → X} {ρ : X → ℝ}

/-- The lengths of consecutive chords of a convergent sequence tend to zero. -/
theorem sampled_radii_tendsto_zero {x : ℕ → X} {Z : X} {r : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 Z)) (h : ∀ n, dist (x (n + 1)) (x n) = r n) :
    Tendsto r atTop (𝓝 0) := by
  have hd := (hx.comp (tendsto_add_atTop_nat 1)).dist hx
  simpa only [Function.comp_apply, h, dist_self] using hd

/-- At any proposed accumulation time strictly below the lifetime the
chords would shrink to zero, while their prescribed radii would approach
a positive number. No continuity at the lifetime is used. -/
theorem sampling_times_tendsto (hb : ContinuousOn b (Ico 0 τ))
    (hr : ContinuousOn (ρ ∘ b) (Ico 0 τ)) (hp : ∀ s ∈ Ico 0 τ, 0 < ρ (b s))
    (ht : Monotone t) (hI : ∀ n, t n ∈ Ico 0 τ)
    (step : ∀ n, dist (b (t (n + 1))) (b (t n)) = ρ (b (t n))) :
    Tendsto t atTop (𝓝[<] τ) := by
  have bd : BddAbove (range t) := ⟨τ, forall_mem_range.mpr fun n ↦ (hI n).2.le⟩
  let T := ⨆ n, t n
  have hT : Tendsto t atTop (𝓝 T) := tendsto_atTop_ciSup ht bd
  have hle : T ≤ τ := ciSup_le fun n ↦ (hI n).2.le
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hI n).2⟩
  rcases hle.eq_or_lt with he | hlt
  · exact he ▸ hT
  have hmem : T ∈ Ico 0 τ := ⟨(hI 0).1.trans (le_ciSup bd 0), hlt⟩
  have within : Tendsto t atTop (𝓝[Ico 0 τ] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT, Eventually.of_forall hI⟩
  have zero := sampled_radii_tendsto_zero ((hb T hmem).tendsto.comp within) step
  exact ((hp T hmem).ne (tendsto_nhds_unique zero ((hr T hmem).tendsto.comp within))).elim

/-- Locate a time after the Nth sample in one of the later intervals.
The first later sample past s supplies the right endpoint. -/
theorem sample_interval (ht : Tendsto t atTop (𝓝[<] τ)) {N : ℕ} {s : ℝ}
    (hs : s ∈ Ico (t N) τ) : ∃ n ≥ N, s ∈ Ico (t n) (t (n + 1)) := by
  have lim := (tendsto_nhdsWithin_iff.mp ht).1
  have h : ∃ n, N ≤ n ∧ s < t n :=
    ((eventually_ge_atTop N).and (lim.eventually (lt_mem_nhds hs.2))).exists
  have hnext := Nat.find_spec h
  have hge : N < Nat.find h := lt_of_le_of_ne hnext.1 (by
    intro e
    exact hs.1.not_gt (e.symm ▸ hnext.2))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le N |>.trans_lt hge))
  rw [hn] at hge hnext
  have hn' : N ≤ n := Nat.le_of_lt_succ hge
  exact ⟨n, hn', le_of_not_gt fun hlt ↦ Nat.find_min h (show n < Nat.find h by omega)
    ⟨hn', hlt⟩, hnext.2⟩

/-- The path stays in each closed ball up to the next sample. -/
def WithinSteps (b : ℝ → X) (t : ℕ → ℝ) (ρ : X → ℝ) : Prop :=
  ∀ n, ∀ s ∈ Ico (t n) (t (n + 1)), dist (b s) (b (t n)) ≤ ρ (b (t n))

/-- The sample limits determine the full one-sided limit whenever the
intervening balls shrink. -/
theorem WithinSteps.tendsto {Z : X} (inside : WithinSteps b t ρ)
    (ht : Tendsto t atTop (𝓝[<] τ)) (hI : ∀ n, t n < τ)
    (hz : Tendsto (b ∘ t) atTop (𝓝 Z))
    (hr : Tendsto (fun n ↦ ρ (b (t n))) atTop (𝓝 0)) :
    Tendsto b (𝓝[<] τ) (𝓝 Z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hz _ (half_pos hε)).and (hr.eventually (gt_mem_nhds (half_pos hε))))
  filter_upwards [(lt_mem_nhds (hI N)).filter_mono (nhdsWithin_le_nhds (s := Iio τ)),
    eventually_mem_nhdsWithin] with s hs hτ
  obtain ⟨n, hn, hsn⟩ := sample_interval ht (N := N) (s := s) ⟨hs.le, hτ⟩
  obtain ⟨he, he'⟩ := hN n hn
  exact (dist_triangle _ (b (t n)) _).trans_lt
    (by simpa only [add_halves] using add_lt_add ((inside n s hsn).trans_lt he') he)

/-- In particular, exact sampling on circles requires no separate
hypothesis that the radii shrink. -/
theorem WithinSteps.limit_of_samples {Z : X} (inside : WithinSteps b t ρ)
    (hb : ContinuousOn b (Ico 0 τ)) (hr : ContinuousOn (ρ ∘ b) (Ico 0 τ))
    (hp : ∀ s ∈ Ico 0 τ, 0 < ρ (b s)) (ht : Monotone t) (hI : ∀ n, t n ∈ Ico 0 τ)
    (step : ∀ n, dist (b (t (n + 1))) (b (t n)) = ρ (b (t n)))
    (hz : Tendsto (b ∘ t) atTop (𝓝 Z)) : Tendsto b (𝓝[<] τ) (𝓝 Z) :=
  inside.tendsto (sampling_times_tendsto hb hr hp ht hI step) (fun n ↦ (hI n).2)
    hz (sampled_radii_tendsto_zero hz step)

/-- Any region containing the successive sampling balls contains the
whole path. The sampled times start at zero. -/
theorem WithinSteps.tube {U : Set X} (inside : WithinSteps b t ρ)
    (ht : Tendsto t atTop (𝓝[<] τ)) (h₀ : t 0 = 0)
    (fit : ∀ n, Metric.closedBall (b (t n)) (ρ (b (t n))) ⊆ U) :
    MapsTo b (Ico 0 τ) U := by
  intro s hs
  obtain ⟨n, _, hn⟩ := sample_interval ht (N := 0) (s := s) (by rwa [h₀])
  exact fit n (inside n s hn)

/-- For a tube followed up to a specified sample only finitely many
balls have to fit. This version includes the final sample. -/
theorem WithinSteps.tube_until {U : Set X} (inside : WithinSteps b t ρ)
    (h₀ : t 0 = 0) {N : ℕ}
    (fit : ∀ n < N, Metric.closedBall (b (t n)) (ρ (b (t n))) ⊆ U)
    (finish : b (t N) ∈ U) : MapsTo b (Icc 0 (t N)) U := by
  have initial : ∀ m ≤ N, MapsTo b (Ico 0 (t m)) U := by
    intro m
    induction m with
    | zero =>
      intro _ _ hs
      exact (hs.2.not_ge (h₀.symm ▸ hs.1)).elim
    | succ m ih =>
      intro hm s hs
      rcases lt_or_ge s (t m) with h | h
      · exact ih (Nat.le_of_succ_le hm) ⟨hs.1, h⟩
      · exact fit m hm (inside m s ⟨h, hs.2⟩)
  intro s hs
  rcases hs.2.eq_or_lt with rfl | h
  · exact finish
  · exact initial N le_rfl ⟨hs.1, h⟩

/-- A margin δ suffices in any coordinate that does not increase distance. -/
theorem WithinSteps.band {f : X → ℝ} {a d δ : ℝ} (inside : WithinSteps b t ρ)
    (ht : Tendsto t atTop (𝓝[<] τ)) (h₀ : t 0 = 0)
    (projection : ∀ x y, |f x - f y| ≤ dist x y)
    (narrow : ∀ n, f (b (t n)) ∈ Ioo (a + δ) (d - δ))
    (small : ∀ n, ρ (b (t n)) ≤ δ) : MapsTo (f ∘ b) (Ico 0 τ) (Ioo a d) := by
  apply inside.tube (U := f ⁻¹' Ioo a d) ht h₀
  intro n x hx
  have h := abs_le.mp ((projection x (b (t n))).trans ((Metric.mem_closedBall.mp hx).trans (small n)))
  obtain ⟨l, r⟩ := narrow n
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- In particular, the whole planar path stays in the wider horizontal band. -/
theorem WithinSteps.horizontal_band {b : ℝ → ℂ} {ρ : ℂ → ℝ} {a d δ : ℝ}
    (inside : WithinSteps b t ρ) (ht : Tendsto t atTop (𝓝[<] τ)) (h₀ : t 0 = 0)
    (narrow : ∀ n, (b (t n)).im ∈ Ioo (a + δ) (d - δ))
    (small : ∀ n, ρ (b (t n)) ≤ δ) : ∀ s ∈ Ico 0 τ, (b s).im ∈ Ioo a d :=
  fun _ hs ↦ inside.band (f := Complex.im) ht h₀
    (fun z w ↦ Complex.abs_im_le_norm (z - w)) narrow small hs

theorem WithinSteps.vertical_band {b : ℝ → ℂ} {ρ : ℂ → ℝ} {a d δ : ℝ}
    (inside : WithinSteps b t ρ) (ht : Tendsto t atTop (𝓝[<] τ)) (h₀ : t 0 = 0)
    (narrow : ∀ n, (b (t n)).re ∈ Ioo (a + δ) (d - δ))
    (small : ∀ n, ρ (b (t n)) ≤ δ) : ∀ s ∈ Ico 0 τ, (b s).re ∈ Ioo a d :=
  fun _ hs ↦ inside.band (f := Complex.re) ht h₀
    (fun z w ↦ Complex.abs_re_le_norm (z - w)) narrow small hs

/-- Existence of a first circular hit between two times. -/
theorem first_circle_hit {s d r : ℝ} (hs : s ≤ d)
    (hb : ContinuousOn b (Icc s d)) (hr : 0 < r) (hd : r ≤ dist (b d) (b s)) :
    ∃ t ∈ Ioc s d, dist (b t) (b s) = r ∧ ∀ u ∈ Ico s t, dist (b u) (b s) < r := by
  let f := fun u ↦ dist (b u) (b s)
  have hc : ContinuousOn f (Icc s d) := continuous_dist.comp_continuousOn (hb.prodMk continuousOn_const)
  have start : f s < r := by simpa [f]
  let E := Icc s d ∩ f ⁻¹' {r}
  have compact : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hs hc (show r ∈ Icc (f s) (f d) from ⟨start.le, hd⟩)
  obtain ⟨t, ⟨ht, heq⟩, hmin⟩ := compact.exists_isLeast ⟨z, hz, he⟩
  have hrt : f t = r := heq
  have hst := lt_of_le_of_ne ht.1 (fun e ↦ start.ne ((congrArg f e).trans hrt))
  refine ⟨t, ⟨hst, ht.2⟩, hrt, fun u hu ↦ lt_of_not_ge fun h ↦ ?_⟩
  have le : u ≤ d := hu.2.le.trans ht.2
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right le))
    (show r ∈ Icc (f s) (f u) from ⟨start.le, h⟩)
  exact (hw.2.trans_lt hu.2).not_ge (hmin (a := w) ⟨⟨hw.1, hw.2.trans le⟩, hw'⟩)

/-- Construct the successive first hits pathwise. It suffices that the path
eventually reaches the prescribed distance from each point before its lifetime. -/
theorem exists_circle_sampling (hτ : 0 < τ) (hb : ContinuousOn b (Ico 0 τ))
    (hr : ContinuousOn (ρ ∘ b) (Ico 0 τ)) (hp : ∀ s ∈ Ico 0 τ, 0 < ρ (b s))
    (escape : ∀ s ∈ Ico 0 τ, ∃ d ∈ Ico s τ, ρ (b s) ≤ dist (b d) (b s)) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ StrictMono t ∧ (∀ n, t n ∈ Ico 0 τ) ∧
      (∀ n, dist (b (t (n + 1))) (b (t n)) = ρ (b (t n))) ∧
      (∀ n, ∀ s ∈ Ico (t n) (t (n + 1)), dist (b s) (b (t n)) < ρ (b (t n))) ∧
      WithinSteps b t ρ ∧ Tendsto t atTop (𝓝[<] τ) := by
  have step (s : Ico 0 τ) : ∃ t : Ico 0 τ, s < t ∧ dist (b t) (b s) = ρ (b s) ∧
      ∀ u ∈ Ico (s : ℝ) t, dist (b u) (b s) < ρ (b s) := by
    obtain ⟨d, hd, he⟩ := escape _ s.property
    have hsub : Icc (s : ℝ) d ⊆ Ico 0 τ :=
      fun _ hu ↦ ⟨s.property.1.trans hu.1, hu.2.trans_lt hd.2⟩
    obtain ⟨z, hz, hit, inner⟩ := first_circle_hit hd.1 (hb.mono hsub) (hp _ s.property) he
    exact ⟨⟨z, hsub ⟨hz.1.le, hz.2⟩⟩, hz.1, hit, inner⟩
  obtain ⟨nextHit, hnext⟩ := Classical.axiomOfChoice step
  let T : ℕ → Ico 0 τ := fun n ↦ nextHit^[n] ⟨0, le_rfl, hτ⟩
  let t : ℕ → ℝ := fun n ↦ T n
  have succ (n : ℕ) : t (n + 1) = nextHit (T n) :=
    congrArg Subtype.val (Function.iterate_succ_apply' _ _ _)
  have strict : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ by
    rw [succ]
    exact (hnext (T n)).1
  have hit (n : ℕ) : dist (b (t (n + 1))) (b (t n)) = ρ (b (t n)) := by
    rw [succ]
    exact (hnext (T n)).2.1
  have inner (n : ℕ) : ∀ s ∈ Ico (t n) (t (n + 1)), dist (b s) (b (t n)) < ρ (b (t n)) := by
    rw [succ]
    exact (hnext (T n)).2.2
  have mem (n : ℕ) : t n ∈ Ico 0 τ := (T n).property
  exact ⟨t, rfl, strict, mem, hit, inner, fun n s hs ↦ (inner n s hs).le,
    sampling_times_tendsto hb hr hp strict.monotone mem hit⟩

/-- A limit for one coordinate alone can force every prescribed hit.
In a strip take the first coordinate, whose limit is on a vertical wall. -/
theorem sampling_escape_of_projection {f : X → ℝ} {a : ℝ}
    (project : ∀ x y, |f x - f y| ≤ dist x y)
    (lim : Tendsto (f ∘ b) (𝓝[<] τ) (𝓝 a))
    (small : ∀ s ∈ Ico 0 τ, ρ (b s) < |a - f (b s)|) :
    ∀ s ∈ Ico 0 τ, ∃ d ∈ Ico s τ, ρ (b s) ≤ dist (b d) (b s) := by
  intro s hs
  have far := (lim.sub_const (f (b s))).abs.eventually (lt_mem_nhds (small s hs))
  have later := (lt_mem_nhds hs.2).filter_mono (nhdsWithin_le_nhds (s := Iio τ))
  obtain ⟨d, hd, hd', hτ⟩ := (far.and (later.and eventually_mem_nhdsWithin)).exists
  exact ⟨d, ⟨hd'.le, hτ⟩, hd.le.trans (project _ _)⟩

end BrownianGeometry
