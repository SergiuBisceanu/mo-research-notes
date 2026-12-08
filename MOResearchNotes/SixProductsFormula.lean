import MOResearchNotes.SixProductsMarked
import MOResearchNotes.SixProductsRootComparison
import MOResearchNotes.SixProductsRelativeResidue
import MOResearchNotes.SixProductsZeta
import MOResearchNotes.SixProductsCardinalities
import MOResearchNotes.SixProductsMordell

/-! The two counting formulas for every positive determinant. Comparing the
vector series with determinant one cancels the common content series before
the limit at two is taken. -/
namespace MOResearchNotes.SixProducts.Projective

open Dirichlet Filter Topology

theorem vector_coefficient_comparison (v m : ℕ) [NeZero (3^v*m)] (hm : ¬3 ∣ m) :
    (ram 0 3 : ArithmeticFunction ℚ) * vectorCoeffs (3^v*m) =
      (ram v (chi3 m * (3 : ℤ)^(v+1)) : ArithmeticFunction ℚ) *
      (divisorPoly m : ArithmeticFunction ℚ) * vectorCoeffs 1 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => (f : ArithmeticFunction ℚ)) (root_comparison v m hm)
  simp only [ArithmeticFunction.intCoe_mul] at h
  rw [Unfolding.vector_coefficients,Unfolding.vector_coefficients]
  calc
    _ = Unfolding.contentCoeffs * ((ram 0 3 : ArithmeticFunction ℚ) * (roots (3^v*m) : ArithmeticFunction ℚ)) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

/-- Equality of the two residues after cancellation of π², with the
projective mass defined by the actual determinant-one action. -/
theorem analytic_residue_identity (v m : ℕ) [NeZero (3^v*m)] (hm : ¬3 ∣ m) :
    projectiveMass (3^v*m) / 2 * (4 / (3 * ((3 : ℚ)^v * m))) =
      (1 / 6) * (1 - chi3 m / (3 : ℚ)^(v+1)) * ∑ d ∈ m.divisors, (chi3 d : ℚ) / d :=
  RelativeResidue.residue_of_vector_coefficients v m hm (vector_coefficient_comparison v m hm)

/-- The weighted Epstein series has the same residue as the Euler expression
in equation (5). A right limit at two suffices for the counting formula. -/
theorem common_residue (v m : ℕ) [NeZero (3^v*m)] (hm : ¬3 ∣ m) :
    let C := (Real.pi : ℂ)^2 / 6 * (1 - (chi3 m : ℂ) / (3 : ℂ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℂ) / (d : ℂ)
    Tendsto (fun s : ℝ => (s-2 : ℂ) * vectorSeries (3^v*m) s) (𝓝[>] 2) (𝓝 C) ∧
      Tendsto (fun s : ℂ => (s-2) * eulerZeta v m s) (𝓝[≠] 2) (𝓝 C) := by
  refine ⟨?_,eulerZeta_residue v m⟩
  have e := congrArg (fun q : ℚ => (q : ℂ)) (analytic_residue_identity v m hm)
  push_cast at e
  have h := vectorSeries_residue (3^v*m)
  convert h using 2
  push_cast
  linear_combination -(Real.pi : ℂ)^2 * e

end MOResearchNotes.SixProducts.Projective

namespace MOResearchNotes.SixProductsMordell
open SixProducts SixProducts.Projective

/-- Both counts at every positive integer. The mass and the residue are
theorems of the certificate. -/
theorem six_products_formula (n : ℕ) (hn : 0 < n) :
    (positiveCount n 4 n : ℚ) = mainTerm n - sixHurwitz n + 2*n.divisors.card ∧
    (closedCount n : ℚ) = mainTerm n + sixHurwitz n + 2*n.divisors.card := by
  let v := n.factorization 3
  let m := n / 3^v
  have he : 3^v*m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hm : ¬3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn.ne'
  letI : NeZero (3^v*m) := ⟨he ▸ hn.ne'⟩
  simpa only [he] using six_products_formula_of_comparisons v m hm (projectiveMass (3^v*m))
    (projective_mass_comparison (3^v*m)) (analytic_residue_identity v m hm)

/-- The same theorem for cardinalities of ordered solutions. Membership of
the positive solution set is characterized by `SixProductsValues.mem_solutions`. -/
theorem six_products_card_formula (n : ℕ) (hn : 0 < n) :
    ((SixProductsValues.solutions n).card : ℚ) = mainTerm n - sixHurwitz n + 2*n.divisors.card ∧
    (Nat.card (NonnegativeSolutions n) : ℚ) = mainTerm n + sixHurwitz n + 2*n.divisors.card := by
  rw [solutions_card n hn, nonnegative_solutions_card n hn]
  exact six_products_formula n hn

end MOResearchNotes.SixProductsMordell
