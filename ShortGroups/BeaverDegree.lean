import ShortGroups.ReadOrder

/-!
To compute S n given any time bound, search bounded strings and first halting times.
Even a malformed string works if the run stays in states 1, ..., n until
it halts. Replacing out-of-range targets by n leaves such a run unchanged.
-/

namespace ShortGroups.Beaver
open StateCode Search Primrec

private def run (p : List Bool) (k : ℕ) := (step (decode p))^[k] (start 1)

private def Fits (n : ℕ) (p : List Bool) (k : ℕ) : Prop :=
  (run p k).1 = 0 ∧ ∀ j < k, 0 < (run p j).1 ∧ (run p j).1 ≤ n

private def clip (n : ℕ) (p : List Bool) : Table n := fun i b =>
  let e := decode p i.val b
  (e.1, ⟨min e.2.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩, e.2.2)

private theorem sound {n k : ℕ} {p : List Bool} (hk : 0 < k) (h : Fits n p k) :
    time (clip n p) = some k := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (h.2 0 hk).1 (h.2 0 hk).2).ne'
  have same (j : ℕ) (hj : j ≤ k) :
      (step (lookup (clip n p)))^[j] (start n) = run p j := by
    induction j with
    | zero => simp [run, start, hn]
    | succ j ih =>
      have next : (run p (j+1)).1 ≤ n := by
        rcases Nat.lt_or_eq_of_le hj with lt | eq
        · exact (h.2 _ lt).2
        · rw [eq, h.1]; exact Nat.zero_le _
      obtain ⟨pos, le⟩ := h.2 j hj
      have idx : (run p j).1 - 1 < n := by omega
      have unfoldRun : run p (j+1) = step (decode p) (run p j) :=
        Function.iterate_succ_apply' _ _ _
      rw [unfoldRun, step, if_neg pos.ne'] at next
      rw [Function.iterate_succ_apply', ih (by omega), unfoldRun, step, step,
        if_neg pos.ne', if_neg pos.ne', lookup, dif_pos idx]
      simp only [clip, move] at next ⊢
      rw [min_eq_left next]
  rw [time_iff, same k le_rfl]
  exact ⟨h.1, fun j hj => by rw [same j hj.le]; exact (h.2 j hj).1.ne'⟩

private theorem complete {d n k : ℕ} (t : Table d) (hd : d ≤ n) (hk : 0 < k)
    (ht : time t = some k) : Fits n (StateCode.bits ⟨d,t⟩) k := by
  obtain ⟨stop, alive⟩ := (time_iff t k).mp ht
  have pos : d ≠ 0 := by
    intro e
    exact alive 0 hk (by simp [start, e])
  have bound (s : Config) : (step (lookup t) s).1 ≤ d := by
    unfold step
    split
    · next eq => rw [eq]; exact Nat.zero_le _
    · unfold lookup
      split
      · exact Nat.le_of_lt_succ (t _ _).2.1.isLt
      · exact Nat.zero_le _
  have init : start 1 = start d := by simp [start, pos]
  unfold Fits run
  rw [decode_bits, init]
  refine ⟨stop, fun j hj => ⟨Nat.pos_of_ne_zero (alive j hj), le_trans ?_ hd⟩⟩
  cases j with
  | zero => simpa [start, pos] using Nat.pos_of_ne_zero pos
  | succ j => rw [Function.iterate_succ_apply']; exact bound _

private def programs (n : ℕ) :=
  Search.Raw.lists [false,true] (n+1 + (n+1 + n*(2*(n+1)+6)))

private theorem mem_programs {d n : ℕ} (h : d ≤ n) (t : Table d) :
    StateCode.bits ⟨d,t⟩ ∈ programs n := by
  refine Search.Raw.mem_lists.mpr ⟨?_,fun b _ => by cases b <;> simp⟩
  rw [StateCode.length]
  have log := Nat.log_le_self 2 (d+1)
  have := Nat.mul_le_mul h (show 2*Nat.log 2 (d+1)+6 ≤ 2*(n+1)+6 by omega)
  omega

private def Hits (n k : ℕ) := ∃ p ∈ programs n, Fits n p k

private theorem hits_pr : PrimrecRel Hits := by
  have hp : Primrec programs :=
    Search.Raw.lists_pr.comp (const _) (nat_add.comp succ (nat_add.comp succ
      (nat_mul.comp .id (nat_add.comp (nat_mul.comp (const 2) succ) (const 6)))))
  have hr : Primrec₂ run := Primrec.nat_iterate snd (const (start 1))
    (step_pr.comp (fst.comp fst) snd).to₂
  have state : Primrec₂ (fun p j => (run p j).1) := fst.comp (hr.comp fst snd)
  have inside : PrimrecRel (fun (x : (ℕ × ℕ) × List Bool) j =>
      0 < (run x.2 j).1 ∧ (run x.2 j).1 ≤ x.1.1) :=
    (nat_lt.comp (const 0) (state.comp (snd.comp fst) snd)).and
      (nat_le.comp (state.comp (snd.comp fst) snd) (fst.comp (fst.comp fst)))
  refine Search.Raw.exists_pr (hp.comp fst)
    ((Primrec.eq.comp (state.comp snd (snd.comp fst)) (const 0)).and ?_)
  exact (Search.Raw.forall_pr (list_range.comp (snd.comp fst)) inside).of_eq
    fun _ => by simp only [List.mem_range]

/-- Search all candidate tables, stopping after the supplied number of steps. -/
theorem read_time : ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
    ∀ n t : ℕ, S n ≤ t → g n t = S n := by
  classical
  refine ⟨fun n t => Nat.findGreatest (Hits n) t, ?_, ?_⟩
  · exact (nat_findGreatest (p := fun x : ℕ × ℕ => Hits x.1)
      snd (hits_pr.comp (fst.comp fst) snd)).to₂
  intro n t ht
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨ht, ?_, ?_⟩
  · intro hn
    obtain ⟨⟨d,p⟩, _, e⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Tables n)) (by
        refine ⟨⟨⟨0,Nat.succ_pos n⟩, fun i => Fin.elim0 i⟩,Finset.mem_univ _⟩)
      (fun a => (time a.2).getD 0)
    change S n = (time p).getD 0 at e
    have le := Nat.le_of_lt_succ d.isLt
    refine ⟨_,mem_programs le p,complete p le (Nat.pos_of_ne_zero hn) ?_⟩
    cases h : time p with
    | none => exact (hn (by simpa [h] using e)).elim
    | some k => simp only [h, Option.getD_some] at e; rw [e]
  · rintro k hk _ ⟨p,_,h⟩
    exact (Nat.not_le_of_lt hk) (time_le _ le_rfl (sound (Nat.zero_lt_of_lt hk) h))

end ShortGroups.Beaver

namespace ShortGroups
open Search

/-- One value at a linearly larger argument suffices, even if it is replaced
by an arbitrary upper bound. All remaining computation is primitive recursive. -/
theorem linear_queries :
    ∃ C : ℕ, 0 < C ∧ ∃ a b b' : ℕ → ℕ → ℕ, Primrec₂ a ∧ Primrec₂ b ∧ Primrec₂ b' ∧
      ∀ n : ℕ, 0 < n →
        (∀ t, perfectOrder (C*n) ≤ t → a n t = Beaver.S n) ∧
        (∀ t, Beaver.S (C*n) ≤ t → b n t = maxOrder n ∧ b' n t = perfectOrder n) := by
  obtain ⟨c, hc, bound⟩ := linear_comparison
  obtain ⟨a, ha, time⟩ := Beaver.read_time
  obtain ⟨d, hd, b, hb, order⟩ := read_order
  obtain ⟨e, _, b', hb', perfect⟩ := read_perfect_order
  let k := max d e
  have hk : 0 < k := hd.trans_le (le_max_left _ _)
  have le : k ≤ c*k := Nat.le_mul_of_pos_left k hc
  refine ⟨c*k, Nat.mul_pos hc hk, a, b, b', ha, hb, hb', ?_⟩
  intro n hn
  constructor
  · intro t ht
    apply time
    have lower := (bound (k*n) (Nat.mul_pos hk hn)).1
    rw [← Nat.mul_assoc] at lower
    exact (Beaver.S_mono (Nat.le_mul_of_pos_left n hk)).trans (lower.trans ht)
  · intro t ht
    have enough : ∀ r ≤ k, Beaver.S (r*n) ≤ t :=
      fun r hr => (Beaver.S_mono (Nat.mul_le_mul_right n (hr.trans le))).trans ht
    exact ⟨order n hn t (enough d (le_max_left _ _)),
      perfect n hn t (enough e (le_max_right _ _))⟩

private theorem from_query {f g : ℕ → ℕ} {a : ℕ → ℕ → ℕ} {C : ℕ}
    (ha : Primrec₂ a) (h : ∀ n : ℕ, 0 < n → ∀ t, g (C*n) ≤ t → a n t = f n) :
    Relative g f := by
  let op (n t : ℕ) := if n = 0 then f 0 else a n t
  have hp : Primrec₂ op :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const (f 0)) ha
  have e : (fun n => op n (g (C*n))) = f := by
    funext n
    by_cases hn : n = 0
    · simp [op, hn]
    · exact (if_neg hn).trans (h n (Nat.pos_of_ne_zero hn) _ le_rfl)
  have cut : Relative g (fun n => g (C*n)) :=
    Relative.oracle.pre (Primrec.nat_mul.comp (Primrec.const C) .id).to_comp
  exact e ▸ Relative.combine hp.to_comp (Relative.computable Computable.id) cut

theorem beaver_degree :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (Beaver.S n)) := by
  obtain ⟨C, _, a, b, _, ha, hb, _, recover⟩ := linear_queries
  refine ⟨from_query (C := C) hb ?_, from_query (C := C) ha ?_⟩
  · exact fun n hn t ht => ((recover n hn).2 t ht).1
  · exact fun n hn t ht => (recover n hn).1 t ((perfect_le_max _).trans ht)

theorem perfect_beaver_degree :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Beaver.S n)) := by
  obtain ⟨C, _, a, _, b', ha, _, hb', recover⟩ := linear_queries
  exact ⟨from_query (C := C) hb' (fun n hn t ht => ((recover n hn).2 t ht).2),
    from_query (C := C) ha (fun n hn => (recover n hn).1)⟩

theorem Beaver.upper_degree : Relative halts Beaver.S :=
  beaver_degree.2.trans degree.1

end ShortGroups
