import ShortGroups.Coding
import ShortGroups.Printer

/-!
The two description lengths. A binary transition table has two entries
per working state, each giving a written bit, a target (including halt)
and a direction. The encoding is prefix-free across all state counts.
-/

namespace ShortGroups.StateCode

open Coding
variable {n : ℕ}

abbrev Entry (n : ℕ) := Bool × Fin (n+1) × Bool
abbrev Table (n : ℕ) := Fin n → Bool → Entry n

def field (e : Entry n) : List Bool := e.1 :: letter (n+1) e.2

def row (r : Bool → Entry n) := field (r false) ++ field (r true)

def bits (t : Σ m, Table m) := unary t.1 ++ sequence row (List.ofFn t.2)

private theorem field_separates : Separates (field (n := n)) := by
  rintro ⟨b,e⟩ ⟨c,f⟩ x y h
  obtain ⟨eq,h'⟩ := List.cons.inj h
  obtain ⟨rfl,rfl⟩ := letter_separates (le_refl (n+1)) h'
  exact ⟨Prod.ext eq rfl,rfl⟩

private theorem row_separates : Separates (row (n := n)) := by
  intro r s x y h
  rw [row,row,List.append_assoc,List.append_assoc] at h
  obtain ⟨hf,h⟩ := field_separates h
  obtain ⟨ht,h⟩ := field_separates h
  exact ⟨funext (by intro b; cases b; exact hf; exact ht),h⟩

theorem prefix_free : Separates bits := by
  rintro ⟨m,r⟩ ⟨n,s⟩ x y h
  simp only [bits,List.append_assoc] at h
  obtain ⟨rfl,h⟩ := unary_separates h
  obtain ⟨eq,rfl⟩ := sequence_separates row_separates h
  obtain rfl := List.ofFn_injective eq
  exact ⟨rfl,rfl⟩

theorem length (t : Table n) :
    (bits ⟨n,t⟩).length = n+1 + (n+1 + n*(2*Nat.log 2 (n+1)+6)) := by
  have r (i : Fin n) : (row (t i)).length = 2*Nat.log 2 (n+1)+6 := by
    simp [row,field,letter]
    omega
  change (Coding.unary n ++ sequence row (List.ofFn t)).length = _
  rw [List.length_append,Coding.sequence,List.length_append,List.length_ofFn,
    List.flatMap_def,List.length_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  simp [Coding.unary,r]

theorem length_bound (hn : 2 ≤ n) (t : Table n) :
    (bits ⟨n,t⟩).length ≤ 14*n*Nat.log 2 n := by
  have e : Nat.log 2 (n+1) ≤ Nat.log 2 n + 1 := by
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have le := Nat.mul_le_mul_left n e
  have floor := Nat.le_mul_of_pos_right n (Nat.log_pos (by decide) hn)
  rw [Nat.mul_add,Nat.mul_one] at le
  rw [length,Nat.mul_add,Nat.mul_left_comm n 2,Nat.mul_assoc 14]
  omega

/-- Literal data on the scale of a transition table can be stored in a
linear number of states, with the binary tree shared by all selectors. -/
theorem print_long (hn : 0 < n) (K : ℕ) (u : List Bool)
    (hu : u.length ≤ K*n*Nat.log 2 n) :
    Fintype.card (Printer.State (K*n) (Nat.log 2 n)) ≤ (K+2)*n ∧
      ∃ P : Printer.Control (Printer.State (K*n) (Nat.log 2 n)),
        Printer.collect P (K*n+1) 0 = some u := by
  constructor
  · apply (Printer.states _ _).trans
    rw [pow_succ,Nat.add_mul]
    have := Nat.pow_log_le_self 2 hn.ne'
    omega
  · obtain ⟨p,hp,e⟩ := Printer.split u hu
    refine ⟨Printer.control p,?_⟩
    rw [Printer.collect_from p hp 0 _ (by omega),List.drop_zero,e]

end ShortGroups.StateCode
