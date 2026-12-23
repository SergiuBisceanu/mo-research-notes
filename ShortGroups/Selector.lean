import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! A truth table on k bits as a circuit over a possibly noncommutative semiring.
A gate adds or multiplies two previously available wires. The bit projections for
both values of each bit, zero and one are inputs. Taking a semiring of functions
interprets each wire simultaneously on every assignment of the inputs. -/

noncomputable section

namespace ShortGroups.Selector

abbrev Bits (n : ℕ) := Fin n → Bool

variable {R : Type*} [Semiring R] {a b k : ℕ}

/-- A complete assignment to a block of bits gives an ordered product. -/
noncomputable def atom : {n : ℕ} → (Fin n → Bool → R) → Bits n → R
  | 0, _, _ => 1
  | _ + 1, x, w => x 0 (w 0) * atom (Fin.tail x) (Fin.tail w)

/-- For each high address, choose a precomputed sum of low atoms. -/
def lookup (x : Fin a → Bool → R) (y : Fin b → Bool → R)
    (rows : Bits a → Finset (Bits b)) : R :=
  ∑ i, atom x i * ∑ j ∈ rows i, atom y j

/-- A left factor belonging to the phase i reads exactly the i-th atom. -/
theorem read_atom {n : ℕ} (e : R) (x : Fin n → Bool → R) (i w : Bits n)
    (hx : ∀ r v, e * x r v = if i r = v then e else 0) :
    e * atom x w = if i = w then e else 0 := by
  induction n with
  | zero =>
    have h : i = w := Subsingleton.elim _ _
    simp [atom, h]
  | succ n ih =>
    rw [atom, ← mul_assoc, hx]
    by_cases h : i 0 = w 0
    · have htail : Fin.tail i = Fin.tail w ↔ i = w := by
        constructor
        · intro ht
          exact (Fin.cons_self_tail i).symm.trans (by rw [ht, h, Fin.cons_self_tail])
        · exact fun he => he ▸ rfl
      rw [if_pos h, ih (Fin.tail x) (Fin.tail i) (Fin.tail w)
        (fun r v => hx r.succ v)]
      simp only [htail]
    · have hne : i ≠ w := fun he => h (congrFun he 0)
      rw [if_neg h, zero_mul, if_neg hne]

/-- Every phase sees its requested table entry, including an empty row. -/
theorem read_lookup (e : R) (x : Fin a → Bool → R) (y : Fin b → Bool → R)
    (rows : Bits a → Finset (Bits b)) (i : Bits a) (j : Bits b)
    (hx : ∀ r v, e * x r v = if i r = v then e else 0)
    (hy : ∀ r v, e * y r v = if j r = v then e else 0) :
    e * lookup x y rows = if j ∈ rows i then e else 0 := by
  unfold lookup
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, read_atom e x i i hx, if_pos rfl, Finset.mul_sum]
    simp_rw [read_atom e y j _ hy]
    simp
  · intro l _ hl
    rw [← mul_assoc, read_atom e x i l hx, if_neg (Ne.symm hl), zero_mul]
  · simp

/-- The selected element is exactly the sum of the marked phases. -/
theorem expand_lookup {ι : Type*} [Fintype ι] (e : ι → R)
    (x : Fin a → Bool → R) (y : Fin b → Bool → R)
    (rows : Bits a → Finset (Bits b)) (hi : ι → Bits a) (lo : ι → Bits b)
    (he : ∑ t, e t = 1)
    (hx : ∀ t r v, e t * x r v = if hi t r = v then e t else 0)
    (hy : ∀ t r v, e t * y r v = if lo t r = v then e t else 0) :
    lookup x y rows = ∑ t, if lo t ∈ rows (hi t) then e t else 0 := by
  calc
    _ = (∑ t, e t) * lookup x y rows := by rw [he, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => read_lookup _ _ _ _ _ _ (hx t) (hy t)

/-- Shift the phase past a whole word, one letter at a time. -/
theorem shift_word {ι : Type*} (e : ℕ → R) (x : ι → R)
    (hx : ∀ i c, e i * x c = x c * e (i + 1)) (w : List ι) (i : ℕ) :
    e i * (w.map x).prod = (w.map x).prod * e (i + w.length) := by
  induction w generalizing i with
  | nil => simp
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hx, mul_assoc, ih, ← mul_assoc,
      List.length_cons, show i + 1 + w.length = i + (w.length + 1) by omega]

/-- All the values in the final set are available at the same time. -/
inductive Built (S : Set R) : ℕ → Set R → Prop
  | start : Built S 0 S
  | add {m U x y} : Built S m U → x ∈ U → y ∈ U → Built S (m+1) (insert (x+y) U)
  | mul {m U x y} : Built S m U → x ∈ U → y ∈ U → Built S (m+1) (insert (x*y) U)
  | budget {m n U} : Built S m U → m ≤ n → Built S n U

variable {S T : Set R} {m : ℕ}

private theorem layer {ι : Type*} (h : Built S m T) (s : Finset ι) (f : ι → R)
    (step : ∀ i ∈ s, ∀ {d U}, Built S d U → T ⊆ U →
      ∃ V, Built S (d+1) V ∧ U ⊆ V ∧ f i ∈ V) :
    ∃ U, Built S (m+s.card) U ∧ T ⊆ U ∧ ∀ i ∈ s, f i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T, by simpa using h, Set.Subset.rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U, hu, htu, hf⟩ := ih (fun j hj => step j (Finset.mem_insert_of_mem hj))
    obtain ⟨V, hv, huv, hfi⟩ := step i (Finset.mem_insert_self _ _) hu htu
    refine ⟨V, by rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]; exact hv,
      htu.trans huv, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hfi
    · exact huv (hf j hj)

private theorem atom_tree {n : ℕ} (h : Built S m T) (x : Fin n → Bool → R)
    (hone : (1 : R) ∈ T) (hx : ∀ r v, x r v ∈ T) :
    ∃ U, Built S (m + 2 * 2^n) U ∧ T ⊆ U ∧ ∀ w, atom x w ∈ U := by
  induction n with
  | zero => exact ⟨T, h.budget (by omega), Set.Subset.rfl, by simpa [atom]⟩
  | succ n ih =>
    obtain ⟨U, hu, htu, hat⟩ := ih (Fin.tail x) (fun r v => hx r.succ v)
    obtain ⟨V, hv, huv, hf⟩ := layer hu Finset.univ (atom x) (by
      intro i _ d W hw huw
      rw [atom]
      exact ⟨_, hw.mul (huw (htu (hx 0 (i 0)))) (huw (hat (Fin.tail i))),
        Set.subset_insert _ _, Set.mem_insert _ _⟩)
    have hcard : (Finset.univ : Finset (Bits (n+1))).card = 2^(n+1) := by
      rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool]
    refine ⟨V, hv.budget ?_, htu.trans huv, fun w => hf w (Finset.mem_univ _)⟩
    rw [hcard, pow_succ]
    omega

private theorem all_sums {ι : Type*} (h : Built S m T) (f : ι → R)
    (hz : (0 : R) ∈ T) (hf : ∀ i, f i ∈ T) (s : Finset ι) :
    ∃ U, Built S (m + 2^s.card) U ∧ T ⊆ U ∧ ∀ t ⊆ s, (∑ i ∈ t, f i) ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T, h.budget (by simp), Set.Subset.rfl, by simpa⟩
  | @insert i s hi ih =>
    obtain ⟨U, hu, htu, sums⟩ := ih
    obtain ⟨V, hv, huv, step⟩ := layer hu s.powerset (fun t => f i + ∑ j ∈ t, f j) (by
      intro t ht d W hw huw
      exact ⟨_, hw.add (huw (htu (hf i))) (huw (sums t (Finset.mem_powerset.mp ht))),
        Set.subset_insert _ _, Set.mem_insert _ _⟩)
    refine ⟨V, hv.budget ?_, htu.trans huv, ?_⟩
    · rw [Finset.card_powerset, Finset.card_insert_of_notMem hi, pow_succ]
      omega
    intro t ht
    by_cases hit : i ∈ t
    · have he : t.erase i ⊆ s :=
        (Finset.subset_insert_iff_of_notMem (Finset.notMem_erase i t)).mp
          ((Finset.erase_subset _ _).trans ht)
      have hsum := step (t.erase i) (Finset.mem_powerset.mpr he)
      rw [← Finset.sum_insert (Finset.notMem_erase i t), Finset.insert_erase hit] at hsum
      exact hsum
    · exact huv (sums t ((Finset.subset_insert_iff_of_notMem hit).mp ht))

private theorem sum_products {ι : Type*} (h : Built S m T) (f g : ι → R)
    (hz : (0 : R) ∈ T) (hf : ∀ i, f i ∈ T) (hg : ∀ i, g i ∈ T) (s : Finset ι) :
    ∃ U, Built S (m + 2*s.card) U ∧ T ⊆ U ∧ (∑ i ∈ s, f i * g i) ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T, by simpa using h, Set.Subset.rfl, by simpa⟩
  | @insert i s hi ih =>
    obtain ⟨U, hu, htu, hs⟩ := ih
    have hprod := hu.mul (htu (hf i)) (htu (hg i))
    have hadd := hprod.add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hs)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact ⟨_, hadd.budget (by omega),
      (htu.trans (Set.subset_insert _ _)).trans (Set.subset_insert _ _), Set.mem_insert _ _⟩

/-- Two atom trees, the table of all low sums, then one product and at most
one addition for each high address. -/
def budget (a b : ℕ) : ℕ := 2 * 2^b + 4 * 2^a + 2^(2^b)

/-- A single circuit computes the selected rows, sharing the low sums. -/
theorem build_lookup (x : Fin a → Bool → R) (y : Fin b → Bool → R)
    (rows : Bits a → Finset (Bits b)) (hz : (0 : R) ∈ S) (ho : (1 : R) ∈ S)
    (hx : ∀ r v, x r v ∈ S) (hy : ∀ r v, y r v ∈ S) :
    ∃ U, Built S (budget a b) U ∧ lookup x y rows ∈ U := by
  obtain ⟨T, ht, hst, xt⟩ := atom_tree (Built.start (S := S)) x ho hx
  obtain ⟨U, hu, htu, yu⟩ := atom_tree ht y (hst ho) (fun r v => hst (hy r v))
  obtain ⟨V, hv, huv, sums⟩ := all_sums hu (atom y) (htu (hst hz)) yu Finset.univ
  obtain ⟨W, hw, _, goal⟩ := sum_products hv (atom x) (fun i => ∑ j ∈ rows i, atom y j)
    (huv (htu (hst hz))) (fun i => huv (htu (xt i)))
    (fun i => sums _ (Finset.subset_univ _)) Finset.univ
  refine ⟨W, hw.budget ?_, goal⟩
  simp only [Finset.card_univ, Bits, Fintype.card_pi_const, Fintype.card_bool, budget]
  omega

/-- Width of the low block. -/
def low (k : ℕ) : ℕ := Nat.log 2 (k / 2)

theorem low_range (hk : 4 ≤ k) :
    k < 4 * 2^(low k) ∧ 2 * 2^(low k) ≤ k := by
  have h₁ := Nat.pow_log_le_self 2 (x := k / 2) (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (b := 2) (by decide) (k / 2)
  rw [pow_succ] at h₂
  unfold low
  omega

/-- The factor 28 includes both atom trees. The two projections for each bit
are supplied as inputs. Multiplying by k avoids any rounding convention. -/
theorem budget_bound (hk : 4 ≤ k) :
    k * budget (k - low k) (low k) ≤ 28 * 2^k := by
  obtain ⟨hl, hu⟩ := low_range hk
  have hb : low k < 2 ^ low k := Nat.lt_two_pow_self
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide)
    (show low k ≤ k - low k by omega)
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 2 ^ low k ≤ k - low k by omega)
  calc
    _ ≤ (4 * 2^low k) * (7 * 2^(k-low k)) :=
      Nat.mul_le_mul hl.le (by unfold budget; omega)
    _ = 28 * (2^low k * 2^(k-low k)) := by ring
    _ = 28 * 2^k := by rw [← pow_add, Nat.add_sub_of_le (by omega : low k ≤ k)]

end ShortGroups.Selector
