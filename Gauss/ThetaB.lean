import Gauss.ThetaLimit
import Gauss.ThetaFinite

/-! The hexagonal theta series with the cubic weight, in product form. -/
namespace Gauss.Products.Theta
noncomputable section

variable {q z : ℂ}

theorem b_zero (z : ℂ) : b 0 z = 1 := by
  rw [b, tsum_eq_single (0,0)]
  · simp [bTerm,Q]
  · intro x hx
    have h : Q x ≠ 0 := by
      intro he
      have hu := Q_bound x
      exact hx (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [bTerm, zero_pow h, mul_zero]

/-- Every argument in the open unit disc, including zero. -/
theorem b_product (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) :
    b q z = P q ^ 3 / P (q^3) := by
  by_cases hn : q = 0
  · subst q
    simp [b_zero,P]
  exact b_of_finite hq hz (finite_b (norm_pos_iff.mpr hn) hq hz)

theorem b_nonzero (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) : b q z ≠ 0 := by
  have h3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  rw [b_product hq hz]
  exact div_ne_zero (pow_ne_zero _ (FiniteCubic.product_ne hq)) (FiniteCubic.product_ne h3)

end
end Gauss.Products.Theta
