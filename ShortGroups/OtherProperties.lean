import ShortGroups.LongPowers
import ShortGroups.KernelExponent
import ShortGroups.TheoremB
import ShortGroups.Amenable
import ShortGroups.ProTwo

/-!
The three undecidable properties of §31. For the exponent we can
use the same odd periods that separated the Steinberg kernel.
-/

namespace ShortGroups
noncomputable section
open WordGrading Search.Raw
open Nat.Partrec (Code)

def BoundedExponent (G : Type) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1

namespace Colored.Hierarchy

variable (H : Hierarchy)

theorem exponent_iff (p : List Bool) :
    BoundedExponent (groupOf (H.pres p).2) ↔ Finite (groupOf (H.pres p).2) := by
  constructor
  · intro hex
    by_contra inf
    have long : ¬Bounded (H.T p) :=
      fun h => inf ((H.switches p).mpr ((H.bounded p).mp h))
    have kernel : BoundedExponent (H.model p).K := by
      obtain ⟨m,hm,power⟩ := hex
      refine ⟨m,hm,fun g => (H.iso p).injective ?_⟩
      rw [map_pow,map_one,power]
    obtain ⟨n,_,nil⟩ := nil_of_exponent (H.T p) (H.model p).two kernel
    obtain ⟨a,ha,nonzero⟩ := long_powers (H.phases p) long n
    exact nonzero (nil a ha)
  · intro h
    exact ⟨Nat.card _,Nat.card_pos,fun _ => pow_card_eq_one'⟩

end Colored.Hierarchy

/-- Inputs are the printed presentations. The tests may diverge away
from this family. -/
def Recognizes (P : (G : Type) → [Group G] → Prop) (test : Data →. Bool) :=
  ∀ c : Code, ∃ b : Bool, test (view (coloured.family.pres c).2) = Part.some b ∧
    (b = true ↔ P (groupOf (coloured.family.pres c).2))

theorem three_properties (test : Data →. Bool) (ht : Partrec test) :
    ¬Recognizes (@Amenable) test ∧ ¬Recognizes (@BoundedExponent) test ∧
    ¬Recognizes (fun G _ => Finite (ProTwo.Completion G)) test := by
  refine ⟨coloured.amenability_undecidable test ht,?_,ProTwo.undecidable coloured test ht⟩
  intro good
  apply coloured.undecidable test ht
  intro c
  obtain ⟨b,hb,e⟩ := good c
  exact ⟨b,hb,e.trans (coloured.exponent_iff (Interpreter.tag c))⟩

theorem pro_two_undecidable (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ n, ∀ p : SyntaxAt n, ∃ b : Bool, test (view p) = Part.some b ∧
      (b = true ↔ Finite (ProTwo.Completion (groupOf p))) :=
  ProTwo.no_decider coloured test ht

end
end ShortGroups
