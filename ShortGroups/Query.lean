import ShortGroups.Standard

/-!
Interface of the length-one and length-two tests. Every program index
selects a triple of addresses and a Boolean truth function. A sign uses
one bit for presence and one for the value when present.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Transfer Label

structure Query (g : ℕ) where
  mode : Bool
  arity : Bool
  signs : Bool → Window g
  slots : Bool → Bool → Block.Bits g

inductive Addr (g : ℕ)
  | mode
  | arity
  | sign (block : Bool) (i : Fin g) (which : Bool)
  | slot (block side : Bool) (i : Fin (100*g))
  | guess (i : ℕ)
  deriving DecidableEq

structure Clause (g : ℕ) where
  read : Fin 3 → Addr g
  test : Verifier.Bits → Bool

variable {h g : ℕ}

namespace Query

variable (q : Query g)

def cell (block side : Bool) : Cell g := (q.signs block,q.slots block side)

def word (side : Bool) : List (Cell g) :=
  if q.arity then [q.cell false side,q.cell true side] else [q.cell false side]

def accepts (U : Table (Cell g)) : Prop :=
  if q.mode then U.zero (q.word false) else U.replace (q.word false) (q.word true)

/-- An absent second block and out-of-range guesses supply zeros.
For a semantic zero, both slots read the first side. -/
def lookup (guess : Index h → Bool) : Addr g → Bool
  | .mode => q.mode
  | .arity => q.arity
  | .sign b i t =>
    if b && !q.arity then false else
      if t then (q.signs b i).getD false else (q.signs b i).isSome
  | .slot b s i =>
    if b && !q.arity then false else q.slots b (if q.mode then false else s) i
  | .guess i => if hi : i < 2^h then guess ⟨i,hi⟩ else false

end Query

abbrev TestsAt (h g : ℕ) := Index h → Clause g

def Pass (c : TestsAt h g) (q : Query g) (guess : Index h → Bool) : Prop :=
  ∀ i, (c i).test (fun j => q.lookup guess ((c i).read j)) = true

def Recognizes (c : TestsAt h g) (U : Table (Cell g)) : Prop :=
  ∀ q : Query g, (∃ guess, Pass c q guess) ↔ q.accepts U

namespace Addr

def block : Addr g → Bool
  | .sign b _ _ | .slot b _ _ => b
  | _ => false

def pos : Addr g → ℕ
  | .sign _ i _ => i.val
  | .slot _ _ i => i.val
  | .guess i => i
  | _ => 0

def bit (a : Datum h) : Addr g → Bool
  | .mode => a.2.mode
  | .arity => a.2.arity
  | .sign _ _ t => if t then (Block.view (a.1,fun _ => false) 0).getD false
      else (Block.view (a.1,fun _ => false) 0).isSome
  | .slot _ s _ => a.2.bits s
  | .guess _ => a.2.guess

def tap (b : Addr g) (a : Datum h) : Bool :=
  if b.block = a.2.block ∧ b.pos = a.2.pos.val ∧ b.pos < 2^h then b.bit a else false

end Addr

def program (c : TestsAt h g) : Program h where
  mask i a j := ((c i).read j).tap a
  test i := (c i).test

end ShortGroups.Raw.Standard
