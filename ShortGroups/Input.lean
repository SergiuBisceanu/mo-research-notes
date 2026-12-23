import ShortGroups.Transfer
import ShortGroups.Scale

/-! Terminating bit and padding for a packet of a prescribed period. -/

namespace ShortGroups.Input
open Sampling
noncomputable section

abbrev Sign := Option Bool

variable {p : List Bool} {k : ℕ}

def pad (p : List Bool) (k : ℕ) :=
  p ++ [true] ++ List.replicate (2 ^ k - (p.length + 2)) false

def strip (xs : List Bool) := (xs.reverse.dropWhile (!·)).tail.reverse

def run (M : Machine) (w : List Sign) := M (strip (w.filterMap id))

def packet (p : List Bool) (k : ℕ) (s : ZMod (2 ^ k)) : Sign :=
  if s = 0 then none else some ((pad p k)[s.val - 1]?.getD false)

theorem marked (p : List Bool) (k : ℕ) : Marked (packet p k) none := by
  intro s
  simp [packet]

theorem unpad (p : List Bool) (k : ℕ) : strip (pad p k) = p := by
  have h (n : ℕ) : (List.replicate n false ++ true :: p.reverse).dropWhile (!·) =
      true :: p.reverse := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by decide), ih]
  simp [strip,pad,h]

theorem body_eq (fit : p.length + 2 ≤ 2 ^ k) : body (packet p k) = (pad p k).map some := by
  have size : (pad p k).length = 2 ^ k - 1 := by simp [pad]; omega
  apply List.ext_getElem
  · simp [body,size]
  intro i hi hj
  have hi' : i+1 < 2 ^ k := by simp [body] at hi; omega
  have val : ((i+1 : ℕ) : ZMod (2 ^ k)).val = i+1 := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi']
  have nz : ((i+1 : ℕ) : ZMod (2 ^ k)) ≠ 0 := by
    intro he
    rw [he,ZMod.val_zero] at val
    omega
  have hp : i < (pad p k).length := by omega
  simp only [body,List.getElem_map,List.getElem_range,packet,if_neg nz,val,
    Nat.add_sub_cancel,List.getElem?_eq_getElem hp,Option.getD_some]

theorem decoded (M : Machine) (fit : p.length + 2 ≤ 2 ^ k) :
    run M (body (packet p k)) = M p := by
  rw [body_eq fit,run]
  have h (a : List Bool) : (a.map some).filterMap id = a := by
    induction a <;> simp_all
  rw [h,unpad]

end
end ShortGroups.Input
