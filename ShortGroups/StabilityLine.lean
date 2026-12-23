import ShortGroups.StabilityGlue

/-!
Vertical strips and the effect of deleting one row.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

variable {s t : Fin n}

def elem (i j : Fin n) (a : R) : St n R := if h : i = j then 1 else x ⟨i,j,h⟩ a

theorem elem_eq {i j : Fin n} (h : i ≠ j) (a : R) : elem i j a = x ⟨i,j,h⟩ a :=
  dif_neg h

@[simp] theorem elem_zero (i j : Fin n) : elem i j (0 : R) = 1 := by
  unfold elem
  split_ifs <;> simp

@[simp] theorem elem_same (i : Fin n) (a : R) : elem i i a = 1 := dif_pos rfl

def erase (t : Fin n) (v : Fin n → R) : Fin n → R := fun i => if i = t then 0 else v i

def lineOn (s : Fin n) (r : Fin n → R) (l : List (Fin n)) : St n R :=
  (l.map fun i => elem i s (r i)).prod

def line (s : Fin n) (r : Fin n → R) := lineOn s r Finset.univ.toList

@[simp] theorem line_zero (s : Fin n) : line s (0 : Fin n → R) = 1 := by
  simp [line,lineOn]

theorem line_apply (s : Fin n) (r v : Fin n → R) (i : Fin n) :
    act (line s r) v i = v i + if i = s then 0 else r i * v s := by
  have E (l : List (Fin n)) (hl : l.Nodup) (j : Fin n) :
      act (lineOn s r l) v j = v j + if j ∈ l ∧ j ≠ s then r j * v s else 0 := by
    induction l generalizing j with
    | nil => simp [lineOn]
    | cons k l ih =>
      obtain ⟨hk,hl⟩ := List.nodup_cons.mp hl
      rw [show lineOn s r (k::l) = elem k s (r k) * lineOn s r l from rfl,act_mul]
      rcases eq_or_ne k s with rfl | h
      · rw [elem_same,act_one,ih hl]
        by_cases e : j = k <;> simp [e]
      rw [elem_eq h,act_root,ih hl,ih hl]
      rcases eq_or_ne j k with rfl | hj
      · simp [hk,h]
      · simp [hj]
  rw [line,E _ (Finset.nodup_toList _)]
  by_cases e : i = s <;> simp [e]

theorem line_away (st : s ≠ t) (r : Fin n → R) :
    line s (erase t r) ∈ away t := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  by_cases h : i = t
  · simp [erase,h]
  by_cases e : i = s
  · simp [e]
  rw [elem_eq e]
  exact root_away _ _ h st

theorem line_agree (st : s ≠ t) (r : Fin n → R) :
    Agree t (line s r) (line s (erase t r)) := by
  unfold line
  generalize (Finset.univ : Finset (Fin n)).toList = l
  induction l with
  | nil => exact Agree.refl _ _
  | cons i l ih =>
    have H : elem i s (erase t r i) ∈ away t := by
      by_cases h : i = t
      · simp [erase,h]
      by_cases e : i = s
      · simp [e]
      rw [elem_eq e]
      exact root_away _ _ h st
    apply Agree.mul _ ih (normalizes_of_away H)
    rcases eq_or_ne i t with rfl | e
    · simp [Agree,erase,elem_eq st.symm,row_root_mem]
    · simp [erase,e,Agree.refl]

variable [CharP R 2]
theorem exchange_line (st : s ≠ t) (r : Fin n → R) :
    exchange st (line s (erase t r)) = line t (erase s r) := by
  rw [line,lineOn,map_list_prod,List.map_map,line,lineOn]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  rcases eq_or_ne i s with rfl | hs
  · simp [erase]
  rcases eq_or_ne i t with rfl | ht
  · simp [erase]
  simp [erase,hs,ht,elem_eq hs,elem_eq ht,exchange_column st hs ht]


end
end ShortGroups.Stability
