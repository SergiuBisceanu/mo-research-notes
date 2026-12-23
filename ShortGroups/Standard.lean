import ShortGroups.Conclusion

/-!
The block geometry, the format checks, and the complete schedule of a
raw verifier. Zero mode aliases the two data slots. All bits after the
mutable payload, and all unused guesses, are forced to be zero.
-/

noncomputable section

namespace ShortGroups.Raw.Standard

open Block Input Label Transfer Readout Ownership

structure Program (h : ℕ) where
  mask : Index h → Datum h → Verifier.Bits
  test : Index h → Verifier.Bits → Bool

variable {h g : ℕ}

/-- The true values of mode, arity and block denote a zero check,
a two-block rule and the second block, respectively. -/
structure Good (a : Datum h) : Prop where
  pad : 200*h ≤ a.2.pos.val → ∀ s, a.2.bits s = false
  equal : a.2.mode = true → a.2.bits false = a.2.bits true
  second : a.2.block = true → a.2.arity = true
  unused : a.2.pos.val = 2^h ∨ a.2.block = true → a.2.guess = false

def First (a : Datum h) := Good a ∧ a.2.block = false ∧ a.2.pos.val = 0

def Last (a : Datum h) := Good a ∧ a.2.pos.val = 2^h ∧ a.2.block = a.2.arity

def zero (a : Datum h) := Last a ∧ a.2.mode = true

structure Join (a b : Datum h) : Prop where
  left : Good a
  right : Good b
  mode : a.2.mode = b.2.mode
  arity : a.2.arity = b.2.arity
  rise : rank b = rank a + 1

def schedule (h : ℕ) : List (Index h) := List.finRange (2^h)

def plan (P : Program h) : Control.Plan (Datum h) (Index h) where
  mask := P.mask
  test := P.test
  next := Tableau.successor (schedule h)
  first := First
  last := Last

def scheme (P : Program h) : Scheme h where
  K := {
    plan := plan P
    order := schedule h
    ordered := Tableau.ordered (List.nodup_finRange _) fun _ _ => rfl
    covers := by simp [schedule]
    replace := True }
  read := Raw.read
  join := Join

variable (hh : 16 ≤ h) (P : Program h)

def mark (x : Letter h) := (alphabet hh).mark (put hh x)
def frozen (x : Letter h) := Parse.freeze hh (put hh x)
def cut (x : Letter h) := (alphabet hh).layout.cut (put hh x)

def Far (m : Mark) := m = .head ∨ m = .right

def Placed (x : Letter h) : Prop :=
  ∀ a s q r, (alphabet hh).label (put hh x) = .head a s q r →
    (∃ i l, q = .travel i l) ∨ Last (frozen hh x)

def Unary (x : Letter h) : Prop :=
  (alphabet hh).unaryOK (put hh x) ∧
  (mark hh x ≠ .idle → Good (frozen hh x)) ∧ Placed hh x ∧
  (∀ i w, 200*h ≤ i.val → put hh x ≠ (w,(alphabet hh).tag i true))

def Pair (x y : Letter h) : Prop :=
  (alphabet hh).pairOK (put hh x) (put hh y) ∧
  (cut hh y → Far (mark hh x) → Last (frozen hh x)) ∧
  (¬cut hh y → mark hh x ≠ .idle → mark hh y ≠ .idle → Join (frozen hh x) (frozen hh y))

def checks : Extra h where
  unary a := ¬Unary hh a
  pair a b := ¬Pair hh a b

def design : Design h := ⟨scheme P, zero, checks hh⟩

end ShortGroups.Raw.Standard
