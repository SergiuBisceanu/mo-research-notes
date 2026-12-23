import Mathlib.Computability.PostTuringMachine
import ShortGroups.Beaver

/-!
Interface to a fixed binary machine. On successful inputs it suffices to
finish with a mark at distance at least the reported value. Starting with
a blank tape, the complete machine must take that many steps to leave such
a mark, regardless of the location of the final head.
-/

namespace ShortGroups.Beaver

open Turing

def Writes (V : Machine) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : Inhabited Λ)
    (M : TM0.Machine Bool Λ) (pre : List Bool) (code : Bool → List Bool),
    ∀ p s, V p = some s → ∃ c,
      c ∈ Turing.eval (TM0.step M) (TM0.init (pre ++ p.flatMap code)) ∧
        ∃ i ≥ s, c.Tape.right₀.nth i = true

end ShortGroups.Beaver
