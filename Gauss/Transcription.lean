import Gauss.Readings

/-!
Recognition from the norm column. The divisor is unknown, the real
embedding is unused, and the norm at index 26 can be erased completely
if it lies below the sharp threshold of 84.
-/

namespace Gauss.Reconstruction
open Gauss.Descent Gauss.Ledger

variable {i : ℕ} {alt : Bool} {v y z u : Triple} {d k : ℤ}

theorem same_norm (alt : Bool) (hi : i ≠ 26) : (record alt i).M = (record false i).M := by
  cases alt with
  | false => rfl
  | true =>
    by_cases h : i = 25
    · subst i; decide
    simp [record,h,hi]

theorem same_entry (hi : i ≠ 25) (hj : i ≠ 26) :
    record true i = record false i := by simp [record,hi,hj]

theorem test_at (alt : Bool) (hi : 1 ≤ i) (hj : i ≤ 30) :
    test (record alt i) (record alt (i+1)).M = true := by
  have H := List.all_eq_true.mp primary (i-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hi] at H
  cases alt with
  | false => exact H
  | true =>
    by_cases h : i = 25
    · subst i; exact alternative.1
    by_cases k : i = 26
    · subst i; exact alternative.2
    rw [same_entry h k, same_norm true (by omega)]
    exact H

/-- An isolated row is determined by the input triple and the next
absolute norm, once the editorial sign convention is imposed. -/
theorem recover (alt : Bool) (hi : 1 ≤ i) (hj : i ≤ 30)
    (h : Step (record alt i).t y v d)
    (hp : 0 < y.a) (hy : |norm 41 y| = (record alt (i+1)).M) :
    v = (record alt i).v ∧ d = (record alt i).d ∧ y = (record alt (i+1)).t := by
  have he := checked alt hi hj
  have ht := test_at alt hi hj
  unfold test at ht
  have ha := sound h he.input hy (by linarith [he.large]) he.bounded (by linarith [he.next_bound]) ht
  obtain ⟨hv,hd⟩ := of_decide_eq_true ha
  subst v
  exact ⟨rfl, signs (h.product.symm.trans he.link.product) hd h.ne hp he.positive⟩

private theorem dead_end {v' : Triple} {M : ℤ}
    (h : Step alt25.t y v d) (hp : 0 < y.a)
    (h' : Step y z v' k) (hz : |norm 41 z| = 56)
    (hc : search u M 56 (fun _ _ => false) = true)
    (hu : 0 < u.a) (ha : |norm 41 u| = M) (h0 : 0 < M) (h1 : M ≤ 72)
    (he : mul 41 alt25.t v = scale (-|d|) u) : False := by
  have hy := (signs (h.product.symm.trans he) (by simp) h.ne hp hu).2
  subst y
  have H := sound h' ha hz h0 h1 (by decide) hc
  contradiction

/-- An unrestricted digit test. Of the five possibilities at the first
step, only two can be followed by a step to 56. -/
theorem missing_norm {v' : Triple} (h : Step alt25.t y v d)
    (hp : 0 < y.a) (hy : |norm 41 y| < 84)
    (h' : Step y z v' k) (hz : |norm 41 z| = 56) :
    |norm 41 y| = 21 ∨ |norm 41 y| = 28 := by
  have h0 := abs_nonneg (norm 41 y)
  have hc := List.all_eq_true.mp deviations (|norm 41 y|).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg h0] at hc
  have H := sound h (by decide) rfl (by decide) (by decide) (by omega) hc
  rcases of_decide_eq_true H with m|m|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · exact .inl m
  · exact .inr m
  · exact False.elim (dead_end h hp h' hz discard.1 (by decide) (by decide) (by decide)
      (by decide) (by rw [hd]; decide))
  · exact False.elim (dead_end h hp h' hz discard.2.1 (by decide) (by decide) (by decide)
      (by decide) (by rw [hd]; decide))
  · exact False.elim (dead_end h hp h' hz discard.2.2 (by decide) (by decide) (by decide)
      (by decide) (by rw [hd]; decide))

/-- The arithmetic rules and the convention fixing all output signs. -/
structure Chain (T V : ℕ → Triple) (D : ℕ → ℤ) : Prop where
  start : T 1 = ⟨3,-1,0⟩
  step : ∀ i, 1 ≤ i → i ≤ 30 → Step (T i) (T (i+1)) (V i) (D i)
  positive : ∀ i, 1 ≤ i → i ≤ 30 → 0 < (T (i+1)).a

/-- The supplied data. 26 is allowed to be any norm below 84. -/
def Column (T : ℕ → Triple) : Prop :=
  |norm 41 (T 26)| < 84 ∧
  ∀ i, 1 ≤ i → i ≤ 30 → i ≠ 25 → |norm 41 (T (i+1))| = (record false (i+1)).M

/-- Agreement covers each factor, each signed divisor, and all 31 triples. -/
def Reads (alt : Bool) (T V : ℕ → Triple) (D : ℕ → ℤ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 30 →
    T i = (record alt i).t ∧ V i = (record alt i).v ∧
    D i = (record alt i).d ∧ T (i+1) = (record alt (i+1)).t

variable {T V : ℕ → Triple} {D : ℕ → ℤ}

theorem exists_reading (alt : Bool) :
    Chain (fun i => (record alt i).t) (fun i => (record alt i).v) (fun i => (record alt i).d) ∧
    Column (fun i => (record alt i).t) := by
  refine ⟨⟨by cases alt <;> decide, fun _ hi hj => (checked alt hi hj).link,
    fun _ hi hj => (checked alt hi hj).positive⟩, by cases alt <;> decide, ?_⟩
  intro i hi hj h
  exact (checked alt hi hj).output.trans (same_norm alt (by omega))

theorem recover_prefix (h : Chain T V D) {n : ℕ} (hn : n ≤ 31)
    (hnorm : ∀ i, 1 ≤ i → i < n → |norm 41 (T (i+1))| = (record alt (i+1)).M)
    (hi : 1 ≤ i) (hj : i ≤ n) : T i = (record alt i).t := by
  induction i, hi using Nat.le_induction with
  | base => exact h.start.trans (by cases alt <;> decide)
  | succ i hi ih =>
    have hs := h.step i hi (by omega)
    rw [ih (by omega)] at hs
    exact (recover alt hi (by omega) hs (h.positive i hi (by omega)) (hnorm i hi hj)).2.2

theorem unique_reading (h : Chain T V D)
    (hnorm : ∀ i, 1 ≤ i → i ≤ 30 → |norm 41 (T (i+1))| = (record alt (i+1)).M) :
    Reads alt T V D := by
  intro i hi hj
  have hx := recover_prefix (alt := alt) h (le_refl 31)
    (fun j ha hb => hnorm j ha (by omega)) hi (by omega)
  have hs := h.step i hi hj
  rw [hx] at hs
  exact ⟨hx,recover alt hi hj hs (h.positive i hi hj) (hnorm i hi hj)⟩

/-- Main identification theorem for the incomplete norm column. -/
theorem two_readings (h : Chain T V D) (hc : Column T) :
    Reads false T V D ∨ Reads true T V D := by
  have hx : T 25 = alt25.t := by
    have H := recover_prefix (alt := false) h (by decide : 25 ≤ 31)
      (fun j ha hb => hc.2 j ha (by omega) (by omega)) (by decide : 1 ≤ 25)
      (le_refl 25)
    exact H.trans (by decide)
  have hs := h.step 25 (by decide) (by decide)
  rw [hx] at hs
  have hz : |norm 41 (T (26+1))| = 56 :=
    (hc.2 26 (by decide) (by decide) (by decide)).trans (by decide)
  have hm := missing_norm hs (h.positive 25 (by decide) (by decide)) hc.1
    (h.step 26 (by decide) (by decide)) hz
  rcases hm with hm|hm
  · left
    apply unique_reading h
    intro i hi hj
    by_cases he : i = 25
    · subst i; exact hm.trans (by decide)
    exact hc.2 i hi hj he
  · right
    apply unique_reading h
    intro i hi hj
    by_cases he : i = 25
    · subst i; exact hm.trans (by decide)
    rw [same_norm true (by omega)]
    exact hc.2 i hi hj he

theorem restored (h : Chain T V D) (hc : Column T) :
    ((|norm 41 (T 26)| = 21 ∧ (V 26).b = 5) ∨ (|norm 41 (T 26)| = 28 ∧ (V 26).b = 3)) ∧
    T 27 = ⟨33505707054,-18610730719,2579277889⟩ ∧ T 31 = scale (-1) FortyOne.w := by
  rcases two_readings h hc with H|H <;>
    rw [(H 26 (by decide) (by decide)).1, (H 26 (by decide) (by decide)).2.1,
      (H 27 (by decide) (by decide)).1,
      show T 31 = _ from (H 30 (by decide) (by decide)).2.2.2] <;> decide


/-- The bound 84 is sharp for centered integral links. This third chain
meets the other two at the same triple on line 27. The first new factor
does not satisfy real contraction. -/
theorem sharp :
    ∃ (T V : ℕ → Triple) (D : ℕ → ℤ),
      Chain T V D ∧ |norm 41 (T 26)| = 84 ∧
      (∀ i, 1 ≤ i → i ≤ 30 → i ≠ 25 → |norm 41 (T (i+1))| = (record false (i+1)).M) ∧
      T 25 = (record false 25).t ∧ T 27 = (record false 27).t ∧
      V 25 = ⟨21,1,1⟩ ∧ D 25 = -10 ∧ V 26 = Ending.l ∧ D 26 = 6 ∧
      (∀ ν : ℝ, ν^3 = 41 → |(D 25:ℝ)| < |eval ν (V 25)|) ∧
      (∀ alt, ¬Reads alt T V D) := by
  let T (i : ℕ) := if i = 26 then (⟨5854274549,4304797847,-1740773829⟩ : Triple)
    else (record false i).t
  let V (i : ℕ) := if i = 25 then (⟨21,1,1⟩ : Triple)
    else if i = 26 then Ending.l else (record false i).v
  let D (i : ℕ) := if i = 25 then (-10:ℤ) else if i = 26 then 6 else (record false i).d
  refine ⟨T,V,D,⟨by decide,?_,?_⟩,by decide,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i hi hj
    by_cases h : i = 25
    · subst i; exact ⟨by decide,rfl,by decide,by decide⟩
    by_cases k : i = 26
    · subst i; exact ⟨by decide,rfl,by decide,by decide⟩
    simpa only [T,V,D,if_neg h,if_neg k,if_neg (by omega : i+1 ≠ 26)] using
      (checked false hi hj).link
  · intro i hi hj
    by_cases h : i = 25
    · subst i; decide
    simpa only [T,if_neg (by omega : i+1 ≠ 26)] using (checked false hi hj).positive
  · intro i hi hj h
    simpa only [T,if_neg (by omega : i+1 ≠ 26)] using (checked false hi hj).output
  · intro ν hν
    change |(((-10):ℤ):ℝ)| < |eval ν ⟨21,1,1⟩|
    norm_num [eval]
    exact lt_of_lt_of_le (by nlinarith [(FortyOne.root_bounds hν).1]) (le_abs_self _)
  · intro alt H
    exact (by cases alt <;> decide : T 26 ≠ (record alt 26).t) (H 26 (by decide) (by decide)).1

end Gauss.Reconstruction
