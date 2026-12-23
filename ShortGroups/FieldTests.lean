import ShortGroups.Arithmetic
import ShortGroups.Fields

/-!
The arithmetic interface for a decoded cell. All projections are total,
including on noncanonical strings. Such strings still enter the layout
test on two neighbours, using the fallback idle label.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Arithmetic
noncomputable section

variable {X : Type}

structure Access (E : Env X) (h : X → ℕ) (hh : ∀ x, 16 ≤ h x)
    (c : ∀ x, Cell (h x)) : Prop where
  canonical : E.Test fun x => Fields.canonical (hh x) (c x)
  tag : E.Num fun x => Fields.tag ((alphabet (hh x)).label (c x))
  pos : E.Num fun x => (base ((alphabet (hh x)).label (c x))).pos.val
  arity : E.Bit fun x => (base ((alphabet (hh x)).label (c x))).arity
  mode : E.Bit fun x => (base ((alphabet (hh x)).label (c x))).mode
  block : E.Bit fun x => (base ((alphabet (hh x)).label (c x))).block
  bits : ∀ s, E.Bit fun x => (base ((alphabet (hh x)).label (c x))).bits s
  guess : E.Bit fun x => (base ((alphabet (hh x)).label (c x))).guess
  side : E.Bit fun x => Fields.side ((alphabet (hh x)).label (c x))
  phaseTag : E.Num fun x => Fields.phaseTag ((alphabet (hh x)).label (c x))
  index : E.Num fun x => (Fields.index ((alphabet (hh x)).label (c x))).val
  reg : ∀ j, E.Bit fun x => Fields.reg ((alphabet (hh x)).label (c x)) j

/-- Only head tests and masks evaluated at the four supplied cells are
needed. The source of a mask may differ from the cell carrying the head. -/
structure Run (E : Env X) (h : X → ℕ) (hh : ∀ x, 16 ≤ h x)
    (P : ∀ x, Program (h x)) (q : ∀ x, Query (h x)) : Prop where
  test : ∀ b s, E.Bit fun x =>
    let m := (alphabet (hh x)).label ((q x).cell b s)
    (P x).test (Fields.index m) (Fields.reg m)
  mask : ∀ b s b' s' j, E.Bit fun x =>
    let m := (alphabet (hh x)).label ((q x).cell b s)
    let a := (q x).cell b' s'
    (P x).mask (Fields.index m) (a.1,base ((alphabet (hh x)).label a)) j

end
end ShortGroups.Raw.Standard.Fields
