import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log

/-!
The variable finite control for printing literal data. An external routine
presents successive unary indices. A chain selects a node of a common binary
tree. Each move towards the root emits one bit and the root ends the chunk.
The selector following the last occupied slot ends the data.
-/

namespace ShortGroups.Printer

variable {n w : ℕ}

/-- A node records the path from that node back to the root. -/
abbrev Node (w : ℕ) := {u : List Bool // u.length ≤ w}

private def number (u : Node w) : Σ i : Fin (w+1), Fin i.val → Bool :=
  ⟨⟨u.val.length,by omega⟩,u.val.get⟩

private theorem number_injective : Function.Injective (number (w := w)) := by
  intro u v e
  have eq := congrArg (fun x : Σ i : Fin (w+1), Fin i.val → Bool => List.ofFn x.2) e
  exact Subtype.ext (by simpa [number] using eq)

noncomputable instance : Fintype (Node w) := Fintype.ofInjective number number_injective

abbrev State (n w : ℕ) := Fin (n+1) ⊕ Node w

private theorem powers (w : ℕ) : (∑ i : Fin w, 2^i.val : ℕ) + 1 = 2^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,pow_succ]
    omega

theorem states (n w : ℕ) : Fintype.card (State n w) ≤ n + 2^(w+1) := by
  have ht := Fintype.card_le_of_injective (number (w := w)) number_injective
  rw [Fintype.card_sigma] at ht
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at ht
  rw [Fintype.card_sum,Fintype.card_fin]
  have := powers (w+1)
  omega

theorem linear {n : ℕ} (hn : 0 < n) :
    Fintype.card (State n (Nat.log 2 n)) ≤ 3*n := by
  apply (states _ _).trans
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hn.ne'
  omega

inductive Action (S : Type)
  | read (next : S)
  | write (bit : Bool) (next : S)
  | root
  | stop

abbrev Control (S : Type) := S → Bool → Action S

inductive Answer
  | printed (u : List Bool)
  | endOfData
  | timeout

def Answer.prepend (b : Bool) : Answer → Answer
  | .printed u => .printed (b :: u)
  | _ => .timeout

/-- A read consumes a unary symbol. A write emits one bit without
advancing the unary input. Fuel bounds the number of transitions. -/
noncomputable def run {S : Type} (P : Control S) : ℕ → S → List Bool → Answer
  | 0, _, _ => .timeout
  | t+1, s, u =>
    match P s (u.headD false) with
    | .read q => run P t q u.tail
    | .write b q => (run P t q u).prepend b
    | .root => .printed []
    | .stop => .endOfData

def edge : Node w → Action (State n w)
  | ⟨[],_⟩ => .root
  | ⟨b :: u,h⟩ => .write b (.inr ⟨u,by rw [List.length_cons] at h; omega⟩)

/-- The only data-dependent transitions are the exits on the delimiter. -/
def control (parts : List (Node w)) : Control (State n w)
  | .inr u, _ => edge u
  | .inl i, true => if h : i.val < n then .read (.inl ⟨i.val+1,by omega⟩) else .stop
  | .inl i, false =>
    match parts[i.val]? with
    | some u => .read (.inr u)
    | none => .stop

def unary (i : ℕ) := List.replicate i true ++ [false]

noncomputable def ask (P : Control (State n w)) (i : ℕ) : Answer :=
  run P (i + (w+2)) (.inl 0) (unary i)

variable (parts : List (Node w))

theorem print (u : Node w) (t : ℕ) (ht : u.val.length < t) :
    run (control (n := n) parts) t (.inr u) [] = .printed u.val := by
  obtain ⟨u,hu⟩ := u
  induction u generalizing t with
  | nil => cases t with
    | zero => omega
    | succ t => rw [run]; rfl
  | cons b u ih =>
    change (b :: u).length < t at ht
    rw [List.length_cons] at ht hu
    cases t with
    | zero => omega
    | succ t =>
      rw [run]
      change (run (control (n := n) parts) t (.inr ⟨u,by omega⟩) []).prepend b = _
      rw [ih _ _ (by simp; omega)]
      rfl

theorem chain (i j : ℕ) (h : i+j ≤ n) (t : ℕ) :
    run (control (n := n) parts) (j+t) (.inl ⟨i,by omega⟩) (unary j) =
      run (control (n := n) parts) t (.inl ⟨i+j,by omega⟩) [false] := by
  induction j generalizing i with
  | zero => simp [unary]
  | succ j ih =>
    rw [Nat.succ_add,run]
    have ne : i < n := by omega
    have e : unary (j+1) = true :: unary j := by simp [unary,List.replicate_succ]
    rw [e]
    simp only [List.headD_cons,control,ne,dif_pos,List.tail_cons]
    rw [ih (i+1) (by omega)]
    congr 3
    omega

theorem selected (i : ℕ) (h : i ≤ n) :
    ask (control (n := n) parts) i =
      match parts[i]? with
      | some u => .printed u.val
      | none => .endOfData := by
  unfold ask
  erw [chain (n := n) parts 0 i (by omega),run]
  simp only [List.headD_cons,control,Nat.zero_add,List.tail_cons]
  cases parts[i]? with
  | none => rfl
  | some u => exact print parts u _ (Nat.lt_succ_of_le u.property)

/-- The fixed external routine advances the index until it reads the end exit. -/
noncomputable def collect (P : Control (State n w)) : ℕ → ℕ → Option (List Bool)
  | 0, _ => none
  | fuel+1, i =>
    match ask P i with
    | .endOfData => some []
    | .printed u => (collect P fuel (i+1)).map (u ++ ·)
    | .timeout => none

theorem collect_from (hp : parts.length ≤ n) (i m : ℕ) (hm : i+m = n) :
    collect (control (n := n) parts) (m+1) i =
      some ((parts.drop i).flatMap Subtype.val) := by
  induction m generalizing i with
  | zero =>
    rw [collect,selected parts i (by omega),List.getElem?_eq_none (by omega),
      List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ m ih =>
    rw [collect,selected parts i (by omega)]
    by_cases h : i < parts.length
    · rw [List.getElem?_eq_getElem h,List.drop_eq_getElem_cons h,List.flatMap_cons]
      simp only [ih (i+1) (by omega),Option.map_some]
    · rw [List.getElem?_eq_none (by omega),List.drop_eq_nil_of_le (by omega)]
      rfl

theorem split (x : List Bool) (fit : x.length ≤ n*w) :
    ∃ p : List (Node w), p.length ≤ n ∧ p.flatMap Subtype.val = x := by
  induction n generalizing x with
  | zero =>
    have e : x = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    exact ⟨[],le_rfl,e.symm⟩
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    obtain ⟨p,hp,e⟩ := ih (x.drop w) (by rw [List.length_drop]; omega)
    refine ⟨⟨x.take w,List.length_take_le _ _⟩ :: p,by simp [hp],?_⟩
    rw [List.flatMap_cons,e]
    exact List.take_append_drop _ _

/-- N selectors and a binary tree of depth floor(log₂ N) suffice.
The control never emits more than one bit in a single transition. -/
theorem literal {n : ℕ} (hn : 0 < n) (x : List Bool) (fit : x.length ≤ n * Nat.log 2 n) :
    Fintype.card (State n (Nat.log 2 n)) ≤ 3*n ∧
      ∃ P : Control (State n (Nat.log 2 n)), collect P (n+1) 0 = some x := by
  obtain ⟨p,hp,e⟩ := split x fit
  refine ⟨linear hn,control p,?_⟩
  rw [collect_from p hp 0 n (by omega),List.drop_zero,e]

end ShortGroups.Printer
