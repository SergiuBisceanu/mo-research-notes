import ShortGroups.Degree
import ShortGroups.Length
import Mathlib.GroupTheory.PGroup

/-!
For each presentation in the finite list the halting oracle computes its
order, returning zero for an infinite group. This allows us to keep just
the orders which are powers of two, without deciding whether an arbitrary
infinite group is a 2-group.
-/
namespace ShortGroups
noncomputable section

open Classical in
def twoOrder (n : ℕ) :=
  Finset.univ.sup fun p : SyntaxAt n =>
    if cost p ≤ n ∧ IsPGroup 2 (groupOf p) then Nat.card (groupOf p) else 0

theorem two_le {n : ℕ} (p : SyntaxAt n) (hp : cost p ≤ n) (h : IsPGroup 2 (groupOf p)) :
    Nat.card (groupOf p) ≤ twoOrder n := by
  unfold twoOrder
  exact le_trans (by simp [hp,h]) (Finset.le_sup (Finset.mem_univ p))

theorem two_le_max (n : ℕ) : twoOrder n ≤ maxOrder n := by
  apply Finset.sup_le
  intro p _
  split
  next h => exact order_le p h.1
  next => exact Nat.zero_le _

/-- Relator length is the only budget, even for an arbitrary finite generating set. -/
theorem Paper.two_raw_bound {A I G : Type} [Group G] {f : A → G} {r : I → Paper.Word A}
    [Fintype A] [Fintype I] [Finite G] (P : Paper.Sheet f r) (pg : IsPGroup 2 G) {n : ℕ}
    (h : ∑ i, (r i).length ≤ n) : Nat.card G ≤ twoOrder n := by
  obtain ⟨p,hp,⟨e⟩⟩ := Paper.bounded_syntax P h
  rw [Nat.card_congr e.toEquiv]
  exact two_le p hp (pg.of_equiv e)

/-- The finite maximum is attained by a genuine finite 2-group. -/
theorem two_attained (n : ℕ) :
    ∃ p : SyntaxAt n, cost p ≤ n ∧ Finite (groupOf p) ∧ IsPGroup 2 (groupOf p) ∧
      Nat.card (groupOf p) = twoOrder n := by
  classical
  obtain ⟨q,hq,⟨e⟩⟩ := Paper.trivial_syntax n
  have one : IsPGroup 2 Unit := fun _ => ⟨0,Subsingleton.elim _ _⟩
  have pos : 0 < twoOrder n :=
    Nat.card_pos.trans_le ((Nat.card_congr e.toEquiv).le.trans (two_le _ hq (one.of_equiv e)))
  let v (p : SyntaxAt n) :=
    if cost p ≤ n ∧ IsPGroup 2 (groupOf p) then Nat.card (groupOf p) else 0
  obtain ⟨p,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨q,Finset.mem_univ _⟩ v
  change twoOrder n = v p at eq
  unfold v at eq
  split at eq
  next h =>
    cases finite_or_infinite (groupOf p) with
    | inl fin => exact ⟨p,h.1,fin,h.2,eq.symm⟩
    | inr inf => rw [Nat.card_eq_zero_of_infinite] at eq; omega
  next => omega

theorem two_power (n : ℕ) : ∃ k : ℕ, twoOrder n = 2 ^ k := by
  obtain ⟨p,_,fin,pg,hp⟩ := two_attained n
  rw [← hp]
  exact IsPGroup.iff_card.mp pg

namespace Search.Raw
open Primrec

/-- Swap the trial bound and the list index so the search is over the bound. -/
def ask (z : ℕ) :=
  bad (Nat.pair (Nat.pair z.unpair.1.unpair.1 z.unpair.2) z.unpair.1.unpair.2)

private theorem ask_relative : Relative halts ask :=
  relative_bad.pre (Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (fst.comp (unpair.comp (fst.comp unpair))) (snd.comp unpair))
    (snd.comp (unpair.comp (fst.comp unpair)))).to_comp

private theorem index_spec (n i : ℕ) :
    ∃ d, ∃ p : SyntaxAt d, (data n).getD i (0,0,[]) = view p := by
  by_cases h : i < (data n).length
  · obtain ⟨d,_,p,hp⟩ := mem_data.mp (List.getElem_mem h)
    exact ⟨d,p,by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,hp]⟩
  · refine ⟨0,⟨0,0,Fin.elim0,fun j => Fin.elim0 j⟩,?_⟩
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (data n).length ≤ i),
      view,Coding.rows]

private theorem ask_iff {n i d : ℕ} {p : SyntaxAt d}
    (hi : (data n).getD i (0,0,[]) = view p) (m : ℕ) :
    ask (Nat.pair (Nat.pair n i) m) = 0 ↔
      (if d = n ∧ cost p ≤ n then Nat.card (groupOf p) else 0) ≤ m := by
  simp only [ask,Nat.unpair_pair,bad_zero,Accept,Below,item,entries,hi,charge_view,small_iff]
  change ((∃ t, (d = n ∧ cost p ≤ n) ∧ Pass (view p) t) →
    Finite (groupOf p) ∧ Nat.card (groupOf p) ≤ m) ↔ _
  rw [exists_and_left,finite_view]
  split
  · next h =>
      cases finite_or_infinite (groupOf p) with
      | inl f => simp [h,f]
      | inr f => simp [Nat.card_eq_zero_of_infinite]
  · next h => simp [h]

private theorem ask_cut (z : ℕ) :
    ∃ k, ∀ m, ask (Nat.pair z m) = 0 ↔ k ≤ m := by
  obtain ⟨n,i,e⟩ : ∃ n i, Nat.pair n i = z :=
    ⟨_,_,Nat.pair_unpair z⟩
  subst z
  obtain ⟨d,p,hp⟩ := index_spec n i
  exact ⟨_,ask_iff hp⟩

def exactOrder (z : ℕ) := (ask_cut z).choose

theorem exactOrder_relative : Relative halts exactOrder :=
  ask_relative.first_zero (fun z => (ask_cut z).choose_spec)

theorem exactOrder_view {n i d : ℕ} {p : SyntaxAt d}
    (hi : (data n).getD i (0,0,[]) = view p) :
    exactOrder (Nat.pair n i) = if d = n ∧ cost p ≤ n then Nat.card (groupOf p) else 0 := by
  have eq (m : ℕ) := ((ask_cut (Nat.pair n i)).choose_spec m).symm.trans (ask_iff hi m)
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

def keep (k : ℕ) := if k = 2 ^ Nat.log 2 k then k else 0

private theorem keep_pr : Primrec keep :=
  Primrec.ite (Primrec.eq.comp .id (pow_pr.comp log_pr)) .id (const 0)

private theorem keep_order (G : Type) [Group G] :
    keep (Nat.card G) = @ite ℕ (IsPGroup 2 G) (Classical.propDecidable _) (Nat.card G) 0 := by
  classical
  cases finite_or_infinite G with
  | inr h => simp [keep,Nat.card_eq_zero_of_infinite]
  | inl h =>
    have iff : IsPGroup 2 G ↔ Nat.card G = 2 ^ Nat.log 2 (Nat.card G) := by
      rw [IsPGroup.iff_card]
      constructor
      · rintro ⟨a,ha⟩
        rw [ha,Nat.log_pow (by decide : 1 < 2)]
      · exact fun he => ⟨_,he⟩
    simp only [keep,iff]

def excess (z : ℕ) :=
  keep (exactOrder (Nat.pair z.unpair.1.unpair.1 z.unpair.2)) - z.unpair.1.unpair.2

private theorem excess_relative : Relative halts excess :=
  Relative.combine nat_sub.to_comp
    (Relative.after keep_pr.to_comp (exactOrder_relative.pre
      (Primrec₂.natPair.comp (fst.comp (unpair.comp (fst.comp unpair))) (snd.comp unpair)).to_comp))
    (Relative.computable (snd.comp (unpair.comp (fst.comp unpair))).to_comp)

private theorem compare_two (n m : ℕ) :
    Relative.total excess (Nat.pair n m) (entries (Nat.pair n m)).length = 0 ↔ twoOrder n ≤ m := by
  classical
  rw [Relative.total_zero]
  simp only [entries,Nat.unpair_pair,excess,Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    apply Finset.sup_le
    intro p _
    split
    next hp =>
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (mem_data.mpr
        (show ∃ d ≤ n, ∃ q : SyntaxAt d, view q = view p from ⟨n,le_rfl,p,rfl⟩))
      have v : (data n).getD i (0,0,[]) = view p := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,e]
      simpa [exactOrder_view v,hp.1,keep_order,hp.2] using h i hi
    next => exact Nat.zero_le _
  · intro h i hi
    obtain ⟨d,p,e⟩ := index_spec n i
    rw [exactOrder_view e]
    split
    next hp =>
      obtain ⟨rfl,le⟩ := hp
      rw [keep_order]
      split
      next hg => exact (two_le _ le hg).trans h
      next => exact Nat.zero_le _
    next => simp [keep]

theorem two_upper_degree : Relative halts twoOrder :=
  (excess_relative.bounded_sum (list_length.comp entries_pr).to_comp).first_zero compare_two

end Search.Raw
end
end ShortGroups
