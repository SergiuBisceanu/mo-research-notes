import Gauss.ThetaSummable

/-!
# Passing to the limit in the finite cubic theta identity

All three shifted Gaussian coefficients have the same limit. The
convergence of the Euler product and its inverse bounds the coefficients
uniformly, even when the lower index varies with the truncation.
-/

namespace Gauss.Products.Theta
noncomputable section
open Filter Topology

variable {q z : ℂ}

private theorem shift_limit (m : ℤ) :
    Tendsto (fun k : ℕ => ((k : ℤ) + m).toNat) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n + m.natAbs)] with k hk
  omega

theorem bin_limit (hq : ‖q‖ < 1) (m : ℤ) :
    Tendsto (fun k => bin q k m) atTop (𝓝 (P q)⁻¹) := by
  have hp := part_limit hq
  have hn := FiniteCubic.product_ne hq
  have hd : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  have ht := (hp.comp hd).div ((hp.comp (shift_limit m)).mul
    (hp.comp (shift_limit (-m)))) (mul_ne_zero hn hn)
  rw [show P q / (P q * P q) = (P q)⁻¹ by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop m.natAbs] with k hk
  have he : |m| ≤ (k : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hk
  simp only [Pi.div_apply, Function.comp_apply, bin, if_pos he, sub_eq_add_neg]

theorem bin_bound (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (m : ℤ), ‖bin q k m‖ ≤ C := by
  obtain ⟨A,hA⟩ := (part_limit hq).norm.bddAbove_range
  obtain ⟨B,hB⟩ := ((part_limit hq).inv₀ (FiniteCubic.product_ne hq)).norm.bddAbove_range
  have hu (k : ℕ) : ‖part q k‖ ≤ A := hA (Set.mem_range_self k)
  have hv (k : ℕ) : ‖(part q k)⁻¹‖ ≤ B := hB (Set.mem_range_self k)
  have ha := (norm_nonneg _).trans (hu 0)
  have hb := (norm_nonneg _).trans (hv 0)
  refine ⟨A * (B * B), by positivity, ?_⟩
  intro k m
  unfold bin
  split
  · rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    exact mul_le_mul (hu _) (mul_le_mul (hv _) (hv _) (norm_nonneg _) hb)
      (by positivity) ha
  · rw [norm_zero]
    positivity

/-- Dominated convergence on the full lattice, before using the
evaluation of the finite sums. -/
theorem finite_sum_limit (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) :
    Tendsto (fun k => ∑' x : ℤ × ℤ, bTerm q z x *
      (bin q k (-(x.1+x.2)) * bin q k x.1 * bin q k x.2)) atTop
      (𝓝 (b q z / P q ^ 3)) := by
  obtain ⟨C,hC,hb⟩ := bin_bound hq
  let f := fun (k : ℕ) (x : ℤ × ℤ) =>
    bTerm q z x * (bin q k (-(x.1+x.2)) * bin q k x.1 * bin q k x.2)
  have hp (x : ℤ × ℤ) :
      Tendsto (fun k => f k x) atTop (𝓝 (bTerm q z x / P q ^ 3)) := by
    rw [div_eq_mul_inv, ← inv_pow, pow_succ, sq]
    exact (((bin_limit hq _).mul (bin_limit hq _)).mul (bin_limit hq _)).const_mul _
  have hd (k : ℕ) (x : ℤ × ℤ) : ‖f k x‖ ≤ ‖bTerm q z x‖ * C^3 := by
    unfold f
    rw [norm_mul, norm_mul, norm_mul, pow_succ, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) hC) (hb _ _)
        (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) ((summable_b hq hz).norm.mul_right
    (C^3)) hp (Eventually.of_forall hd)
  rw [tsum_div_const] at ht
  exact ht

theorem b_of_finite (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3)
    (hf : ∀ k : ℕ, (∑' x : ℤ × ℤ, bTerm q z x *
        (bin q k (-(x.1+x.2)) * bin q k x.1 * bin q k x.2)) = bin (q^3) k 0) :
    b q z = P q ^ 3 / P (q^3) := by
  have h3 : ‖q^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have ht := (finite_sum_limit hq hz).congr hf
  have he := (div_eq_iff (pow_ne_zero 3 (FiniteCubic.product_ne hq))).mp
    (tendsto_nhds_unique ht (bin_limit h3 0))
  rw [he, div_eq_mul_inv, mul_comm]

end
end Gauss.Products.Theta
