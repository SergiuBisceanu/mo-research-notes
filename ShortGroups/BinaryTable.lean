import ShortGroups.Binary

/-!
Turning a finite binary controller into a numbered transition table. Every
ordinary instruction writes and moves. A halt instruction becomes one final
transition to state zero. A mark i places to the right of the final head
witnesses at least i earlier transitions, even if the program moved left.
-/

namespace ShortGroups.Beaver.Binary
open Turing Relation StateCode
noncomputable section

abbrev Ribbon := Turing.Tape Bool
abbrev Position (Q : Type) := TM0.Cfg Bool Q
abbrev Program (Q : Type) := Q → Bool → Option (Q × Bool × Dir)

variable {Q : Type} {n : ℕ}

def tick (P : Program Q) (c : Position Q) : Option (Position Q) :=
  (P c.q c.Tape.head).map fun ⟨q,b,d⟩ => ⟨q,(c.Tape.write b).move d⟩

abbrev Path (P : Program Q) (c c' : Position Q) :=
  ReflTransGen (fun x y => y ∈ tick P x) c c'

theorem one {P : Program Q} {q r : Q} {b : Bool} {d : Dir} (T : Ribbon)
    (e : P q T.head = some (r,b,d)) :
    Path P ⟨q,T⟩ ⟨r,(T.write b).move d⟩ :=
  .single (Option.map_eq_some_iff.mpr ⟨_,e,rfl⟩)

def direction : Dir → Bool
  | .left => false
  | .right => true

variable (P : Program Q) (e : Q ≃ Fin n)

def number : Table n := fun i b =>
  match P (e.symm i) b with
  | none => (false,0,true)
  | some (r,x,d) => (x,(e r).succ,direction d)

def project (z : Config) : Ribbon := Turing.Tape.mk₂ z.2.1 z.2.2

private theorem eq_move (l r : List Bool) (x : Bool) (d : Dir) (j : ℕ) :
    project (move (x,j,direction d) l r) =
      ((Turing.Tape.mk₂ l r).write x).move d := by
  cases d <;> rfl

private theorem lookup_number (q : Q) (b : Bool) :
    lookup (number P e) (e q).val b =
      match P q b with
      | none => (false,0,true)
      | some (r,x,d) => (x,(e r).val+1,direction d) := by
  simp only [lookup,Fin.isLt,dif_pos,Fin.eta,number,Equiv.symm_apply_apply]
  cases P q b with
  | none => rfl
  | some a => rcases a with ⟨_,_,_⟩; rfl

def atTime (t : Table n) (k : ℕ) := (step (lookup t))^[k] (start n)

private theorem next (t : Table n) (k : ℕ) :
    atTime t (k+1) = step (lookup t) (atTime t k) :=
  Function.iterate_succ_apply' _ _ _

private theorem range (t : Table n) (k : ℕ) :
    (atTime t k).2.2.length ≤ k+1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [next,step]
    split
    · exact ih.trans (Nat.le_succ _)
    · unfold move
      cases (lookup t ((atTime t k).1 - 1) (atTime t k).2.2.headI).2.2 <;>
        simp only [Bool.cond_true,Bool.cond_false,List.length_tail,List.length_cons] <;> omega

private def Seen (c : Position Q) : Prop :=
  ∃ k, (atTime (number P e) k).1 = (e c.q).val+1 ∧ project (atTime (number P e) k) = c.Tape ∧
    ∀ j < k, (atTime (number P e) j).1 ≠ 0

private theorem initial (q : Q) (h : (e q).val = 0) :
    Seen P e ⟨q,Turing.Tape.mk₁ []⟩ := by
  have pos := (e q).isLt
  refine ⟨0,?_,rfl,by omega⟩
  change (if n = 0 then 0 else 1) = (e q).val+1
  rw [if_neg (by omega),h]

private theorem alive (t : Table n) (k : ℕ)
    (ih : ∀ j < k, (atTime t j).1 ≠ 0) (nz : (atTime t k).1 ≠ 0) :
    ∀ j < k+1, (atTime t j).1 ≠ 0 := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact ih j lt
  · exact nz

private theorem go {a b : Position Q} (h : Seen P e a) (run : b ∈ tick P a) :
    Seen P e b := by
  obtain ⟨k,state,tape,early⟩ := h
  obtain ⟨⟨q,x,d⟩,instr,rfl⟩ := Option.map_eq_some_iff.mp run
  let z := atTime (number P e) k
  have nz : z.1 ≠ 0 := by rw [show z.1 = _ from state]; omega
  have eq : atTime (number P e) (k+1) =
      move (x,(e q).val+1,direction d) z.2.1 z.2.2 := by
    rw [next,step,if_neg nz,state,Nat.add_sub_cancel,lookup_number]
    rw [← tape] at instr
    change P a.q z.2.2.headI = _ at instr
    rw [instr]
  refine ⟨k+1,?_,?_,alive _ _ early nz⟩
  · rw [eq]; rfl
  · rw [eq,eq_move,← tape]
    rfl

private theorem stop {a : Position Q} (h : Seen P e a) (halt : tick P a = none)
    {i : ℕ} (mark : a.Tape.right₀.nth i = true) :
    ∃ k, time (number P e) = some k ∧ i ≤ k := by
  obtain ⟨k,state,tape,early⟩ := h
  let z := atTime (number P e) k
  have nz : z.1 ≠ 0 := by rw [show z.1 = _ from state]; omega
  have instr : P a.q a.Tape.head = none := by simpa [tick] using halt
  have endState : (atTime (number P e) (k+1)).1 = 0 := by
    rw [next,step,if_neg nz,state,Nat.add_sub_cancel,lookup_number]
    rw [← tape] at instr
    change P a.q z.2.2.headI = none at instr
    rw [instr]
    rfl
  refine ⟨k+1,(time_iff _ _).mpr ⟨endState,alive _ _ early nz⟩,?_⟩
  have bound : z.2.2.length ≤ k+1 := range _ _
  rw [← tape,project,Turing.Tape.mk₂,Turing.Tape.mk'_right₀,ListBlank.nth_mk] at mark
  by_contra bad
  rw [List.getI_eq_default _ (by change z.2.2.length ≤ i; omega)] at mark
  contradiction

/-- The state count is exact. Renumbering sends the start state to the first
working state. The table convention charges a final move for the halt. -/
theorem compile [Fintype Q] (q₀ : Q) :
    ∃ t : Table (Fintype.card Q), ∀ (c : Position Q),
      Path P ⟨q₀,Turing.Tape.mk₁ []⟩ c → tick P c = none →
      ∀ i, c.Tape.right₀.nth i = true → ∃ k, time t = some k ∧ i ≤ k := by
  let num := Fintype.equivFin Q
  let first : Fin (Fintype.card Q) := ⟨0,Fintype.card_pos_iff.mpr ⟨q₀⟩⟩
  let idx := num.trans (Equiv.swap (num q₀) first)
  have st : (idx q₀).val = 0 := by simp [idx,first]
  refine ⟨number P idx,?_⟩
  intro c path halt i mark
  apply stop P idx _ halt mark
  clear halt mark
  induction path with
  | refl => exact initial P idx q₀ st
  | tail _ h ih => exact go P idx ih h

end
end ShortGroups.Beaver.Binary
