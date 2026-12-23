import ShortGroups.ParameterFamily

/-!
Theorem B and its quantitative consequences. The only input to the
presentation algorithm is a bit string. Its output is a generator count
and a finite list of signed words in the syntax of the order search.
-/

namespace ShortGroups
noncomputable section
open Search.Raw GroupApproximation
open Nat.Partrec (Code)
universe v

/-- One hierarchy works for all programs, and for every representation universe. -/
def coloured : Colored.Hierarchy :=
  Classical.choice Parameter.Compiled.exists_hierarchy

open Classical in
theorem theorem_B :
    ∃ (P : List Bool → Σ n, SyntaxAt n) (solve : Balls.Query →. Bool) (C k : ℕ),
      Primrec (fun p => view (P p).2) ∧ Partrec solve ∧
      (∀ p : List Bool,
        let q := (P p).2
        let G := groupOf q
        cost q ≤ C * (p.length+2)^k ∧
        Balls.RF G ∧ IsPGroup 2 G ∧ HasKazhdanPropertyT.{0,v} G ∧
        (Finite G ↔ Interpreter.U p ≠ none) ∧
        ∀ u w, Balls.Valid q.1.val u → Balls.Valid q.1.val w →
          solve (view q,u,w) = Part.some (decide (Balls.value q u = Balls.value q w))) ∧
      ∀ test : Data →. Bool, Partrec test →
        ¬ ∀ p : List Bool, ∃ b : Bool, test (view (P p).2) = Part.some b ∧
            (b = true ↔ Finite (groupOf (P p).2)) := by
  refine ⟨coloured.pres,Balls.wordProblem,Colored.Hierarchy.coefficient,coloured.exponent,
    coloured.print,Balls.wordProblem_partrec,?_,?_⟩
  · intro p
    exact ⟨coloured.cost_polynomial p,coloured.residual p,coloured.two p,
      coloured.property_T p,coloured.switches p,
      fun _ _ hu hw => Balls.wordProblem_spec hu hw (coloured.residual p)⟩
  · intro test ht h
    exact coloured.undecidable test ht fun c => h (Interpreter.tag c)

theorem two_degree : TuringEquivalent (fun n => Part.some (twoOrder n))
    (fun n => Part.some (Search.halts n)) := coloured.degree

theorem two_one_query {f : ℕ → ℕ} (major : ∀ n, twoOrder n ≤ f n) (c : Code) :
    (c.eval 0).Dom ↔
      (Balls.ball (coloured.family.pres c).2 (f (coloured.family.length c))).card ≤
        f (coloured.family.length c) := coloured.one_query major c

theorem two_dominates {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N, ∀ n ≥ N, f n < twoOrder n := coloured.dominates hf

theorem two_bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ k : ℕ, 0 < k ∧ ∃ B : ℕ, 0 < B ∧ ∃ N, ∀ n ≥ N,
      2^busy V (Colored.root k n) ≤ twoOrder n ∧ twoOrder n ≤ maxOrder n ∧
        maxOrder n ≤ busy V (B * n * Nat.log 2 n) :=
  ⟨coloured.power,coloured.power_pos,coloured.bits ev uv⟩

end
end ShortGroups
