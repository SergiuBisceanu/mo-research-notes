import Gauss.ThetaDefs

/-! The hexagonal theta series is majorized by a product of two
geometric series, each with ratio √‖q‖. -/

namespace Gauss.Products.Theta
open Real

theorem Q_bound (x : ℤ × ℤ) : x.1.natAbs + x.2.natAbs ≤ 2 * Q x := by
  have h (m : ℤ) : |m| ≤ m^2 := by
    rcases le_or_gt m 0 with hm|hm
    · rw [abs_of_nonpos hm]
      nlinarith
    · rw [abs_of_pos hm]
      nlinarith
  have he : |x.1| + |x.2| ≤ 2 * (x.1^2 + x.1*x.2 + x.2^2) := by
    nlinarith [h x.1, h x.2, sq_nonneg (x.1+x.2)]
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at he
  unfold Q
  omega

private theorem geometric_int {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_natCast, Int.natAbs_neg] using
    And.intro (summable_geometric_of_lt_one hr hl) (summable_geometric_of_lt_one hr hl)

theorem summable_Q {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun x => q ^ Q x) := by
  have h₀ := Real.sqrt_nonneg ‖q‖
  have h₁ : √‖q‖ < 1 := by simpa using Real.sqrt_lt_sqrt (norm_nonneg q) hq
  have hs := geometric_int h₀ h₁
  have hn : 0 ≤ (fun n : ℤ => √‖q‖ ^ n.natAbs) := fun _ => pow_nonneg h₀ _
  apply Summable.of_norm_bounded (hs.mul_of_nonneg hs hn hn)
  intro x
  rw [norm_pow, ← pow_add]
  conv_lhs => rw [← Real.sq_sqrt (norm_nonneg q), ← pow_mul]
  exact pow_le_pow_of_le_one h₀ h₁.le (Q_bound x)

theorem summable_b {q z : ℂ} (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) :
    Summable (bTerm q z) := by
  apply Summable.of_norm_bounded (summable_Q hq).norm
  intro x
  rw [bTerm, norm_mul, norm_zpow, hz.norm'_eq_one (by decide), one_zpow, one_mul]

end Gauss.Products.Theta
