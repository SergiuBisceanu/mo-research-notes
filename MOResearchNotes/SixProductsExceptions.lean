import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin

/-! The exact exceptional set for sums of the six pairwise products of four
positive integers. The covering argument uses triples of sum thirteen. -/

namespace SixProductsExceptions

def sixProducts (a b c d : ℕ) : ℕ :=
  a*b + a*c + a*d + b*c + b*d + c*d

def exceptional : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 16, 19, 20, 26, 31, 34, 40, 55]

private def threeProducts (a b c : ℕ) : ℕ := a*b + a*c + b*c

private theorem extend_triple (a b c d : ℕ) :
    sixProducts a b c d = threeProducts a b c + (a+b+c)*d := by
  unfold sixProducts threeProducts
  ring

/-- At each residue modulo 13, a positive triple of sum 13 has pair sum at most 56. -/
private theorem residue_cover : ∀ r : Fin 13, ∃ i : Fin 4, ∃ j : Fin 6,
    let a := i.val + 1
    let b := j.val + 1
    let c := 13 - a - b
    0 < c ∧ a+b+c = 13 ∧ threeProducts a b c ≤ 56 ∧ threeProducts a b c % 13 = r.val := by
  decide

theorem represented_of_ge (n : ℕ) (hn : 57 ≤ n) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ sixProducts a b c d = n := by
  obtain ⟨i, j, hc, hsum, hbound, hres⟩ := residue_cover ⟨n % 13, Nat.mod_lt _ (by decide)⟩
  let a := i.val + 1
  let b := j.val + 1
  let c := 13 - a - b
  let e := threeProducts a b c
  change 0 < c at hc
  change a+b+c = 13 at hsum
  change e ≤ 56 at hbound
  change e % 13 = n % 13 at hres
  refine ⟨a, b, c, (n-e)/13, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hc, by omega, ?_⟩
  rw [extend_triple, hsum]
  change e + 13*((n-e)/13) = n
  omega

private theorem small_cover : ∀ n : Fin 57, 0 < n.val → n.val ∉ exceptional →
    ∃ i : Fin 3, ∃ j : Fin 4, ∃ k : Fin 5,
      let a := i.val + 1
      let b := j.val + 1
      let c := k.val + 1
      let d := (n.val - threeProducts a b c) / (a+b+c)
      0 < d ∧ sixProducts a b c d = n.val := by
  decide

private def sortedRepresentation (n : ℕ) : Prop :=
  ∃ i j k l : ℕ, 0 < i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ sixProducts i j k l = n

private theorem insert_pair {a b c d : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) :
    sortedRepresentation (sixProducts a b c d) := by
  rcases le_total b c with hbc | hcb
  · exact ⟨a,b,c,d,ha,hab,hbc,hcd,rfl⟩
  rcases le_total b d with hbd | hdb
  · exact ⟨a,c,b,d,ha,hac,hcb,hbd,by unfold sixProducts; ring⟩
  · exact ⟨a,c,d,b,ha,hac,hcd,hdb,by unfold sixProducts; ring⟩

private theorem merge_pairs {a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) :
    sortedRepresentation (sixProducts a b c d) := by
  rcases le_total a c with h | h
  · exact insert_pair ha hab hcd h
  · rw [show sixProducts a b c d = sixProducts c d a b by unfold sixProducts; ring]
    exact insert_pair hc hcd hab h

private theorem sort_witness (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    sortedRepresentation (sixProducts a b c d) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact merge_pairs ha hc hab hcd
  · rw [show sixProducts a b c d = sixProducts a b d c by unfold sixProducts; ring]
    exact merge_pairs ha hd hab hdc
  · rw [show sixProducts a b c d = sixProducts b a c d by unfold sixProducts; ring]
    exact merge_pairs hb hc hba hcd
  · rw [show sixProducts a b c d = sixProducts b a d c by unfold sixProducts; ring]
    exact merge_pairs hb hd hba hdc

private theorem monotone_products {a b c d i j k l : ℕ}
    (ha : a ≤ i) (hb : b ≤ j) (hc : c ≤ k) (hd : d ≤ l) :
    sixProducts a b c d ≤ sixProducts i j k l := by
  unfold sixProducts
  gcongr

private theorem small_exclusion : ∀ a : Fin 4, ∀ b : Fin 5, ∀ c : Fin 6, ∀ d : Fin 18,
    0 < a.val → a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
    sixProducts a b c d ∉ exceptional := by
  decide

private theorem sorted_exclusion {a b c d : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    sixProducts a b c d ∉ exceptional := by
  intro h
  have hn : sixProducts a b c d ≤ 55 := by
    have low : ∀ n ∈ exceptional, n ≤ 55 := by decide
    exact low _ h
  have ha4 : a < 4 := by
    by_contra! h4
    have := monotone_products h4 (by omega : 4 ≤ b) (by omega : 4 ≤ c) (by omega : 4 ≤ d)
    change 96 ≤ sixProducts a b c d at this
    omega
  have hb5 : b < 5 := by
    by_contra! h5
    have := monotone_products ha h5 (by omega : 5 ≤ c) (by omega : 5 ≤ d)
    change 90 ≤ sixProducts a b c d at this
    omega
  have hc6 : c < 6 := by
    by_contra! h6
    have := monotone_products ha (by omega : 1 ≤ b) h6 (by omega : 6 ≤ d)
    change 61 ≤ sixProducts a b c d at this
    omega
  have hd18 : d < 18 := by
    by_contra! h18
    have := monotone_products ha (by omega : 1 ≤ b) (by omega : 1 ≤ c) h18
    change 57 ≤ sixProducts a b c d at this
    omega
  exact small_exclusion ⟨a, ha4⟩ ⟨b, hb5⟩ ⟨c, hc6⟩ ⟨d, hd18⟩ ha hab hbc hcd h

/-- A positive integer is represented by four positive integers exactly when it
does not belong to the eighteen-element list. -/
theorem represented_iff (n : ℕ) (hn : 0 < n) :
    (∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ sixProducts a b c d = n) ↔
      n ∉ exceptional := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    obtain ⟨i,j,k,l,hi,hij,hjk,hkl,h⟩ := sort_witness a b c d ha hb hc hd
    rw [← h]
    exact sorted_exclusion hi hij hjk hkl
  · intro hnex
    by_cases h : 57 ≤ n
    · exact represented_of_ge n h
    obtain ⟨i,j,k,hd,heq⟩ := small_cover ⟨n, by omega⟩ hn hnex
    exact ⟨_,_,_,_, Nat.zero_lt_succ i.val, Nat.zero_lt_succ j.val,
      Nat.zero_lt_succ k.val, hd, heq⟩

end SixProductsExceptions
