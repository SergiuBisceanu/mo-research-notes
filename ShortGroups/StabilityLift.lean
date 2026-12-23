import ShortGroups.StabilityChart

/-!
Attach an element of the smaller Steinberg group to each elementary
move on the columns. For a spare coordinate s this element agrees,
up to row s, with the change of sections calculated with s omitted.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

theorem unused (hn : 12 ≤ n) (coord : List (Fin (n+1))) (piv : List (Fin n))
    (h : coord.length + piv.length ≤ 10) :
    ∃ s t : Fin n, s ≠ t ∧
      (index s ∉ coord ∧ s ∉ piv) ∧ (index t ∉ coord ∧ t ∉ piv) := by
  let d : Fin n := ⟨0,by omega⟩
  let bad := (coord.map (put d) ++ piv).toFinset
  have B : bad.card ≤ 10 := (List.toFinset_card_le _).trans (by simp [h])
  have card : (Finset.univ : Finset (Fin n)).card = n := by simp
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < (Finset.univ : Finset (Fin n)).card by omega)
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (insert s bad).card < (Finset.univ : Finset (Fin n)).card by
      rw [Finset.card_insert_of_notMem hs]; omega)
  have aux (i : Fin n) (hi : i ∉ bad) : index i ∉ coord ∧ i ∉ piv := by
    constructor
    · intro he
      apply hi
      have m := List.mem_map_of_mem (f := put d) he
      rw [put_index] at m
      exact List.mem_toFinset.mpr (List.mem_append_left _ m)
    · exact fun he => hi (List.mem_toFinset.mpr (List.mem_append_right _ he))
  simp only [Finset.mem_insert,not_or] at ht
  exact ⟨s,t,Ne.symm ht.1,aux s hs,aux t ht.2⟩

namespace Data
variable (D : Data n R) {s t : Fin n} {p : Root (n+1)} {a : R} {v : D.Point}

def Eligible (s : Fin n) (p : Root (n+1)) (a : R) (v : D.Point) :=
  Clean s p ∧ s ≠ D.pivot v ∧ s ≠ D.pivot (D.go (x p a) v)

theorem two (p : Root (n+1)) (a : R) (v : D.Point) :
    ∃ s t, D.Eligible s p a v ∧ D.Eligible t p a v ∧ s ≠ t := by
  obtain ⟨s,t,st,hs,ht⟩ := unused D.large [p.row,p.col]
    [D.pivot v,D.pivot (D.go (x p a) v)] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hs ht
  exact ⟨s,t,⟨⟨Ne.symm hs.1.1,Ne.symm hs.1.2⟩,hs.2⟩,⟨⟨Ne.symm ht.1.1,Ne.symm ht.1.2⟩,ht.2⟩,st⟩

def part (s : Fin n) (p : Root (n+1)) (a : R) (v : D.Point) :=
  ((D.sectionAt s (D.go (x p a) v))⁻¹ * compressed s p a) * D.sectionAt s v

def core (s t : Fin n) (p : Root (n+1)) (a : R) (v : D.Point) :=
  ((D.short s t (D.go (x p a) v))⁻¹ * compressed s p a) * D.short s t v

theorem part_fix (hs : D.Eligible s p a v) : Fix s (D.part s p a v) := by
  rw [Fix,part,act_mul,act_mul,section_apply _ _ hs.2.1,compressed_action _ hs.1,
    ←D.section_apply _ hs.2.2,←act_mul,inv_mul_cancel,act_one]

theorem core_fix (st : s ≠ t) (hs : D.Eligible s p a v) (ht : D.Eligible t p a v) :
    Fix s (D.core s t p a v) := by
  rw [Fix,core,act_mul,act_mul,short_apply _ _ st hs.2.1 ht.2.1,
    erase_action st hs.1 ht.1,compressed_action _ hs.1,
    ←D.short_apply _ st hs.2.2 ht.2.2,←act_mul,inv_mul_cancel,act_one]

theorem core_away (st : s ≠ t) (hs : D.Eligible s p a v) (ht : D.Eligible t p a v) :
    D.core s t p a v ∈ away t :=
  (away t).mul_mem ((away t).mul_mem
    ((away t).inv_mem (D.short_away _ st hs.2.2 ht.2.2))
    (compressed_away st hs.1 ht.1 a)) (D.short_away _ st hs.2.1 ht.2.1)

theorem core_agree (st : s ≠ t) (hs : D.Eligible s p a v) (ht : D.Eligible t p a v) :
    Agree t (D.part s p a v) (D.core s t p a v) := by
  have l := normalizes_of_away (D.short_away _ st hs.2.2 ht.2.2)
  have f := normalizes_of_away (compressed_away st hs.1 ht.1 a)
  have e := (D.section_agree _ st hs.2.2 ht.2.2).inv l
  exact (e.mul (Agree.refl _ _) l.inv).mul (D.section_agree _ st hs.2.1 ht.2.1) (l.inv.mul f)

variable [CharP R 2]

theorem exchange_core (st : s ≠ t) (hs : D.Eligible s p a v) (ht : D.Eligible t p a v) :
    exchange st (D.core s t p a v) = D.core t s p a v := by
  rw [core,core,map_mul,map_mul,map_inv,
    D.exchange_short _ st hs.2.2 ht.2.2,D.exchange_short _ st hs.2.1 ht.2.1,
    exchange_compressed st hs.1 ht.1]

theorem part_normalizes (hs : D.Eligible s p a v) : Normalizes s (D.part s p a v) := by
  obtain ⟨i,j,hi,hj,ij⟩ := D.two p a v
  have e : ∃ t, D.Eligible t p a v ∧ s ≠ t := by
    rcases eq_or_ne s i with rfl | ne
    · exact ⟨j,hj,ij⟩
    · exact ⟨i,hi,ne⟩
  obtain ⟨t,ht,st⟩ := e
  exact full_normalizes (le_trans (by decide) D.large) st
    (D.core_away st hs ht) (D.core_fix st hs ht) (D.part_fix hs) (D.core_agree st hs ht)

theorem lift_exists (p : Root (n+1)) (a : R) (v : D.Point) :
    ∃ k, ∀ s, D.Eligible s p a v → Agree s k (D.part s p a v) := by
  refine glue (fun s => D.part s p a v) ?_ (D.two p a v)
  intro s t hs ht st
  exact glue_pair (le_trans (by decide) D.large) st
    (D.core_away st hs ht) (D.core_fix st hs ht) (D.core_fix st.symm ht hs)
    (D.exchange_core st hs ht) (D.part_fix hs) (D.part_fix ht)
    (D.core_agree st hs ht) (D.core_agree st.symm ht hs)

def lift (p : Root (n+1)) (a : R) (v : D.Point) := (D.lift_exists p a v).choose

theorem lift_agree (hs : D.Eligible s p a v) :
    Agree s (D.lift p a v) (D.part s p a v) := (D.lift_exists p a v).choose_spec s hs
end Data


end
end ShortGroups.Stability
