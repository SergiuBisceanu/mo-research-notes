import Gauss.PaperSeries

/-!
The punctured lattice in §5. Each arc joins rows with indices r and −r.
The graph records the sums of their weights before division by the
common denominator. The middle row is counted separately.
-/

namespace Gauss.Products
noncomputable section
open Real Finset

/-- The mean contribution per point of a reflected pair. -/
def ordinate (m r : ℤ) := wt r.natAbs / ((m : ℝ)^2 + 3*(r : ℝ)^2)

theorem ordinate_eq {z : ℂ} (hz : IsPrimitiveRoot z 3) (m r : ℤ) :
    (summand z r m + summand z (-r) m) / 2 = ↑(ordinate m r) := by
  rw [summand, summand, Int.cast_neg, neg_sq, ← add_div, div_right_comm, paired_weight hz]
  simp [ordinate]

/-- The ordinates in the partial sum diagram, starting from the complex weights.
The identity holds through any number of pairs, for either primitive root. -/
theorem paired_prefix {z : ℂ} (hz : IsPrimitiveRoot z 3) (k : ℕ) :
    ∑ i ∈ range k, (z^(i+1) + z^(-((i+1 : ℕ) : ℤ))) = -((k % 3 : ℕ) : ℂ) := by
  have h := congrArg Complex.ofReal (weight_prefix k)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_natCast] at h
  simpa only [pair_weight hz] using h

/-- Every point of the displayed square, including the boundary.
The origin is removed even though Lean assigns a value to division by zero. -/
theorem plate_square (m r : ℤ) :
    (m,r) ∈ (Icc (-6 : ℤ) 6 ×ˢ Icc (-3 : ℤ) 3).erase (0,0) ↔
      (m,r) ≠ (0,0) ∧ |(m:ℝ)| ≤ 6 ∧ |√3 * (r:ℝ)| ≤ 6 := by
  rw [mem_erase,mem_product,mem_Icc,mem_Icc,← show ((6:ℕ):ℝ) = 6 by norm_num,
    ← physical_height]
  have hi : discHeight 6 0 = 3 := by
    have hl := ((in_disc 6 0 3).mpr (by norm_num)).2
    have hu : ¬ (4:ℤ).natAbs ≤ discHeight 6 0 :=
      fun h => (by norm_num : ¬ ((0:ℤ).natAbs^2 + 3*(4:ℤ).natAbs^2 ≤ 6^2))
        ((in_disc 6 0 4).mp ⟨by norm_num,h⟩)
    norm_num at hl hu
    omega
  rw [hi,abs_le]
  apply and_congr_right
  intro _
  apply and_congr
  · norm_cast
  · omega

theorem plate_disc (m r : ℤ) :
    m.natAbs^2 + 3*r.natAbs^2 ≤ 6^2 ↔ (m:ℝ)^2 + (√3 * (r:ℝ))^2 ≤ 6^2 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have he (x : ℤ) : (x.natAbs : ℝ)^2 = (x:ℝ)^2 := by
    simp
  rw [← he m,← he r]
  exact_mod_cast Iff.rfl

/-- Values at the first neighbours on the two coordinate axes. -/
theorem plate_labels :
    ordinate (-1) 0 = 1 ∧ ordinate 1 0 = 1 ∧ ordinate 0 (-1) = -1/6 := by
  norm_num [ordinate,wt]

end
end Gauss.Products
