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

/-- Lemma 8.1 in rank five. The base presentation uses only the unit and
the algebra generators. Each circuit gate adds at most 100 letters, and
each equation at most 20. -/
theorem circuit_presentation {m b : ℕ} (s : Finset (FreeAlgebra (ZMod 2) A))
    {T : Set (FreeAlgebra (ZMod 2) A)}
    (d : Selector.Built ({0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2) (X := A))) m T)
    (kill : (s : Set (FreeAlgebra (ZMod 2) A)) ⊆ T)
    (size : 20000 * (1 + Fintype.card A)^2 + m * 100 + s.card * 20 ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ Nonempty
      (St 5 (TwoSidedIdeal.span (s : Set (FreeAlgebra (ZMod 2) A))).ringCon.Quotient ≃* groupOf p) :=
  Paper.compile s (free (fun f => ⟨f.extend,f.extend_x⟩) short_hom_ext) d kill size

/-- From a local table and its prescribed phases to an ordinary presentation. -/
theorem present (T : Transfer.Table A) (ok : ZMod (2^k) → A → Prop) {b : ℕ}
    (size : charge (Fintype.card A) k ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ Nonempty (St 5 (Q T ok) ≃* groupOf p) := by
  let S : Set (Free A k) := {0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2))
  obtain ⟨U,s,build,eq,count,kill⟩ :=
    Span.Presentation.compile T ok S (by simp [S]) (by simp [S])
      (fun i => Or.inr ⟨i,rfl⟩)
  have cost_bound :
      20000 * (1 + Fintype.card (A ⊕ Fin k))^2 + gates (Fintype.card A) k * 100 +
        s.card * 20 ≤ b := by
    apply le_trans _ size
    rw [charge,Fintype.card_sum,Fintype.card_fin,← Nat.add_assoc,
      Nat.mul_comm _ 100,Nat.mul_comm _ 20]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 20 count) _
  have result := circuit_presentation s build kill cost_bound
  rw [eq] at result
  exact result

end ShortGroups.Paper
