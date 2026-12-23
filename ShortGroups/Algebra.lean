import ShortGroups.Free
import ShortGroups.Monomials
import ShortGroups.Compile
import ShortGroups.Scale

/-!
The actual group of the phase algebra has a presentation within the
computed budget. The circuit outputs are exactly the defining relations
of the ring, so its ideal quotient is the one used for the word model.
-/
namespace ShortGroups.Paper

open Steinberg Span.Presentation

variable {A : Type} [Fintype A] {k : ℕ}

private theorem from_names
    (base : HasNames (20000 * (1 + Fintype.card (A ⊕ Fin k))^4)
      ((roots 5 (Free A k)).wire ''
        ({0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2) (X := A ⊕ Fin k)))))
    (T : Transfer.Table A) (ok : ZMod (2^k) → A → Prop) {b : ℕ}
    (size : charge (Fintype.card A) k ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ Nonempty (St 5 (Q T ok) ≃* groupOf p) := by
  let S : Set (Free A k) := {0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2))
  obtain ⟨U,s,build,eq,count,kill⟩ :=
    Span.Presentation.compile T ok S (by simp [S]) (by simp [S])
      (fun i => Or.inr ⟨i,rfl⟩)
  have cost_bound :
      20000 * (1 + Fintype.card (A ⊕ Fin k))^4 + gates (Fintype.card A) k * 100 +
        s.card * 20 ≤ b := by
    apply le_trans _ size
    rw [charge,Fintype.card_sum,Fintype.card_fin,← Nat.add_assoc,
      Nat.mul_comm _ 100,Nat.mul_comm _ 20]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 20 count) _
  have result := Paper.compile s base build kill cost_bound
  rw [eq] at result
  exact result

/-- From a local table and its prescribed phases to an ordinary presentation. -/
theorem present (T : Transfer.Table A) (ok : ZMod (2^k) → A → Prop) {b : ℕ}
    (size : charge (Fintype.card A) k ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ Nonempty (St 5 (Q T ok) ≃* groupOf p) :=
  from_names (free (fun f => ⟨f.extend,f.extend_x⟩) short_hom_ext) T ok size

end ShortGroups.Paper
