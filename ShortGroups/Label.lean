import ShortGroups.Ownership
import ShortGroups.Control
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
The variable fields in one letter. Position zero is the first position.
The two Boolean slots are indexed by the selected side. Passive marked
cells carry both slots but have no side field of their own.
-/

noncomputable section

namespace ShortGroups.Label

abbrev Pos (h : ℕ) := Fin (2^h + 1)
abbrev Index (h : ℕ) := Fin (2^h)

structure Payload (h : ℕ) where
  pos : Pos h
  arity : Bool
  mode : Bool
  block : Bool
  bits : Bool → Bool
  guess : Bool

def Payload.fields {h : ℕ} (a : Payload h) :
    Pos h × Bool × Bool × Bool × Bool × Bool × Bool :=
  (a.pos,a.arity,a.mode,a.block,a.bits false,a.bits true,a.guess)

theorem Payload.fields_injective {h : ℕ} : Function.Injective (fields (h := h)) := by
  rintro ⟨i,a,m,b,s,g⟩ ⟨j,a',m',b',s',g'⟩ e
  simp only [fields,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,hf,ht,rfl⟩ := e
  have he : s = s' := funext (by intro x; cases x; exact hf; exact ht)
  rw [he]

noncomputable instance (h : ℕ) : Fintype (Payload h) :=
  Fintype.ofInjective _ Payload.fields_injective

inductive Mutable (h : ℕ)
  | idle (pos : Pos h) (bit : Bool)
  | left (a : Payload h)
  | cursor (a : Payload h) (side : Bool)
  | head (a : Payload h) (side : Bool) (phase : Control.Phase (Index h)) (reg : Verifier.Bits)
  | right (a : Payload h)
  deriving Fintype

namespace Mutable

variable {h : ℕ}

def pos : Mutable h → Pos h
  | .idle i _ => i
  | .left a | .cursor a _ | .head a _ _ _ | .right a => a.pos

def mark : Mutable h → Ownership.Mark
  | .idle _ _ => .idle
  | .left _ => .left
  | .cursor _ _ => .cursor
  | .head _ _ _ _ => .head
  | .right _ => .right

def read (side : Bool) : Mutable h → Bool
  | .idle _ b => b
  | .left a | .cursor a _ | .head a _ _ _ | .right a => a.bits side

@[simp] theorem idle_pos (i : Pos h) (b : Bool) : (idle i b).pos = i := rfl
@[simp] theorem idle_mark (i : Pos h) (b : Bool) : (idle i b).mark = .idle := rfl
@[simp] theorem idle_read (i : Pos h) (b side : Bool) : (idle i b).read side = b := rfl

theorem mark_idle_iff (x : Mutable h) :
    x.mark = .idle ↔ ∃ i b, x = .idle i b := by cases x <;> simp [mark]

end Mutable
end ShortGroups.Label
