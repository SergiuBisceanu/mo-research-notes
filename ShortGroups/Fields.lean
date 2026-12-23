import ShortGroups.StandardSyntax
import ShortGroups.Query

/-!
Field projections of a decoded mutable label. Irrelevant values are
normalized as in the physical encoding. A malformed bit string has the
fallback label used by the layout tests, but fails the canonicality test.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Control
noncomputable section

variable {h : ℕ}

def tag : Mutable h → ℕ
  | .idle _ _ => 0
  | .left _ => 1
  | .cursor _ _ => 2
  | .head _ _ _ _ => 3
  | .right _ => 4

def base : Mutable h → Payload h
  | .idle i b => ⟨i,false,false,false,fun _ => b,false⟩
  | .left a | .cursor a _ | .head a _ _ _ | .right a => a

def side : Mutable h → Bool
  | .cursor _ s | .head _ s _ _ => s
  | _ => false

def phase : Mutable h → Phase (Index h)
  | .head _ _ q _ => q
  | _ => .joint none

def number : Phase (Index h) → ℕ
  | .joint none => 0
  | .joint (some _) => 1
  | .travel _ .readOut => 2
  | .travel _ .readBack => 3
  | .travel _ .undoOut => 4
  | .travel _ .undoBack => 5
  | .before _ => 6
  | .after _ => 7
  | .exit _ => 8

def idx : Phase (Index h) → Index h
  | .joint none => ⟨0,Nat.two_pow_pos _⟩
  | .joint (some i) | .travel i _ | .before i | .after i | .exit i => i

def phaseTag (m : Mutable h) := number (phase m)
def index (m : Mutable h) := idx (phase m)

def reg : Mutable h → Verifier.Bits
  | .head _ _ _ r => r
  | _ => Verifier.blank

def canonical (hh : 16 ≤ h) (x : Block.Cell h) :=
  (alphabet hh).pack ((alphabet hh).label x) = x.2

end
end ShortGroups.Raw.Standard.Fields
