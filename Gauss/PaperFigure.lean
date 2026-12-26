import Gauss.PaperHarmonics

/-!
The intersections in the last figure. The two sets of angles exhaust
the axis crossings. The line pair bounds the highlighted arcs.
-/
namespace Gauss.PaperPowers

open Real
noncomputable section

theorem horizontal (φ : ℝ) :
    H φ = 0 ↔ ∃ k : ℤ, φ = 2*π/9 + k*(π/3) := by
  rw [H_eq,Limit.h_cos,mul_eq_zero,or_iff_right (by positivity),Real.cos_eq_zero_iff]
  apply exists_congr
  intro k
  constructor <;> intro he <;> linarith

theorem vertical (φ : ℝ) :
    J φ = 0 ↔ ∃ k : ℤ, φ = arctan ((3:ℝ)^(1/6:ℝ)) + k*π := by
  let r := (3:ℝ)^(1/6:ℝ)
  have hc : r^3 = √3 := by
    rw [show r^3 = (3:ℝ)^((1/6:ℝ)*↑(3:ℕ)) from
      (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3) _ 3).symm,Real.sqrt_eq_rpow]
    norm_num
  have he : J φ = 4*√3*((r*cos φ)^3 - sin φ^3) := by
    rw [J,mul_pow,hc]
    linear_combination -4*cos φ^3 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs : sin (φ-arctan r) = (sin φ-r*cos φ)/√(1+r^2) := by
    rw [Real.sin_sub,Real.sin_arctan,Real.cos_arctan]
    ring
  rw [he,mul_eq_zero,or_iff_right (by positivity),sub_eq_zero,
    (show Odd 3 by decide).strictMono_pow.injective.eq_iff]
  have helper : r*cos φ = sin φ ↔ sin (φ-arctan r) = 0 := by
    rw [hs,div_eq_zero_iff,or_iff_left (by positivity),sub_eq_zero,eq_comm]
  rw [helper,Real.sin_eq_zero_iff]
  apply exists_congr
  intro k
  change _ ↔ φ = arctan r + k*π
  constructor <;> intro h <;> linarith

theorem equal_error_lines (φ : ℝ) :
    |J φ| = |H φ| ↔ J φ = H φ ∨ J φ = -H φ := abs_eq_abs

theorem heavy_arcs (φ : ℝ) :
    |J φ| < |H φ| ↔ (J φ-H φ)*(J φ+H φ) < 0 := by
  rw [← sq_lt_sq]
  constructor <;> intro h <;> nlinarith

end
end Gauss.PaperPowers
