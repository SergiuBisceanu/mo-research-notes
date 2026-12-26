import Gauss.Lattice

/-!
# The reciprocal product and the cubic dissection

The positive real value of the eta product permits taking the twelfth
root in the theta transformation. We keep the complex variable in the
dissection up to the specialization q = exp(−2π/√3).
-/

namespace Gauss.Products
noncomputable section
open Real Filter Topology Finset
open Complex (I)

theorem nome_bounds : 0 < nome ∧ nome < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (by positivity)

theorem positive_power_product {q : ℝ} (hq : 0 < q) (hl : q < 1) {n : ℕ} (hn : n ≠ 0) :
    0 < P (q ^ n) := product_pos (pow_pos hq n) (pow_lt_one₀ hq.le hl hn)

private theorem exp_lt {y : ℝ} (hy : 0 < y) : exp (-2 * π * y) < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hy)

private theorem imag_param (y : ℝ) :
    (↑(exp (-2 * π * y)) : ℂ) = Complex.exp (2 * π * I * (y * I)) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination -(2 * π * (y : ℂ)) * Complex.I_sq

/-- Identification with mathlib's eta function on the imaginary axis. -/
theorem eta_imaginary {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (y * I) = ↑(exp (-π * y / 12) * P (exp (-2 * π * y))) := by
  rw [ModularForm.eta, Complex.ofReal_mul, ← product_cast (Real.exp_pos _) (exp_lt hy),
    imag_param, Complex.ofReal_exp]
  congr 1
  · rw [Function.Periodic.qParam]
    congr 1
    push_cast
    linear_combination (π * (y : ℂ) / 12) * Complex.I_sq
  · simp only [P, ModularForm.eta_q_eq_pow]

private theorem inversion_real {y : ℝ} (hy : 0 < y) :
    P (exp (-2*π*y)) ^ 12 =
      exp (π * (y - 1/y)) / y ^ 6 * P (exp (-2*π*(1/y))) ^ 12 := by
  have hi : 0 < 1/y := by positivity
  have hj {t : ℝ} (ht : 0 < t) : Jacobi (exp (-2*π*t) : ℂ) := by
    apply jacobi
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_lt ht
  have ht : 0 < ((y : ℂ) * I).im := by simpa using hy
  have he : -1 / ((y : ℂ) * I) = ↑(1/y : ℝ) * I := by
    apply (div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero)).mpr
    push_cast
    have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    field_simp
    linear_combination -Complex.I_sq
  have hw : (↑(exp (-2*π*(1/y))) : ℂ) =
      Complex.exp (2*π*I*(-1 / ((y : ℂ)*I))) := by rw [he, imag_param]
  have hp := product_inversion ht (imag_param y) hw (hj hy) (hj hi)
  have he' : -↑π * I * ((y : ℂ) * I - ↑(1/y : ℝ) * I) = ↑(π * (y - 1/y) : ℝ) := by
    push_cast
    linear_combination -π * ((y : ℂ) - 1/y) * Complex.I_sq
  rw [he, he', ← Complex.ofReal_exp, product_cast (Real.exp_pos _) (exp_lt hy),
    product_cast (Real.exp_pos _) (exp_lt hi),
    show -I * ((y : ℂ)*I) = y by linear_combination -(y : ℂ) * Complex.I_sq] at hp
  exact_mod_cast hp

/-- Gauss's reciprocal identity for every positive ordinate. -/
theorem gauss_reciprocity {y : ℝ} (hy : 0 < y) :
    y ^ (1/4 : ℝ) * exp (-π*y/12) * P (exp (-2*π*y)) =
      (1/y) ^ (1/4 : ℝ) * exp (-π*(1/y)/12) * P (exp (-2*π*(1/y))) := by
  have hi : 0 < 1/y := by positivity
  have hp := product_pos (Real.exp_pos _) (exp_lt hy)
  have hq := product_pos (Real.exp_pos _) (exp_lt hi)
  have hpow (x : ℝ) (hx : 0 < x) : (x ^ (1/4 : ℝ)) ^ 12 = x ^ 3 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have he : exp (-π*y/12) ^ 12 * exp (π * (y - 1/y)) = exp (-π*(1/y)/12) ^ 12 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hpow y hy, hpow _ hi, inversion_real hy, ← he]
  field_simp

/-- Equation (5), with all twelfth roots taken on the positive real axis. -/
theorem equation_five :
    P nome = (3 : ℝ) ^ (1/4 : ℝ) * nome ^ (1/12 : ℝ) * P (nome ^ 3) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have hp := product_pos hq hl
  have hu := positive_power_product hq hl (by decide : 3 ≠ 0)
  apply (pow_left_inj₀ hp.le (by positivity) (by decide : 12 ≠ 0)).mp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul_natCast hq.le]
  have h := nome_reciprocal
  unfold Reciprocal at h
  norm_num
  exact h

/-- The first five terms of the cubic series. -/
theorem first_five (u : ℂ) :
    (∑ k ∈ range 5, term u k) = 1 - 3*u + 5*u^3 - 7*u^6 + 9*u^10 := by
  norm_num [Finset.sum_range_succ, term, triangle]
  ring

/-- The subseries with exponent congruent to one modulo three. -/
theorem middle_series {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => term u (3*j+1)) (-3*u * P (u^9)^3) := by
  have h9 : ‖u ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
  have ht := (FiniteCubic.summable_term h9).of_norm.hasSum
  rw [FiniteCubic.limit_sum h9] at ht
  apply (ht.mul_left (-3*u)).congr_fun
  intro j
  unfold term
  rw [triangle_middle, pow_add, pow_add, pow_mul, pow_mul]
  push_cast
  norm_num
  ring

theorem middle_coefficient (j : ℕ) :
    (-1 : ℤ)^(3*j+1) * (2*(3*(j : ℤ)+1)+1) = -3 * (-1)^j * (2*j+1) := by
  rw [pow_add, pow_mul]
  norm_num
  ring

theorem middle_residue (k : ℕ) :
    triangle k % 3 = if k % 3 = 1 then 1 else 0 := by
  rcases (show k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2 by omega) with he|he|he
  · conv_lhs => rw [he]
    have := (triangle_outer (k/3)).1
    split <;> omega
  · conv_lhs => rw [he, triangle_middle]
    split <;> omega
  · conv_lhs => rw [he]
    have := (triangle_outer (k/3)).2
    split <;> omega

/-- A twist changes precisely the middle subseries. -/
theorem twist_quotient {q : ℝ} (hq : 0 < q) (hl : q < 1) {z : ℂ}
    (hz : IsPrimitiveRoot z 3) (j : ℕ) :
    P (z^j * q)^3 / (P q : ℂ)^3 = 1 + (1 - z^j) / 3 * (x q : ℂ) := by
  have hn : ‖(q : ℂ)‖ < 1 := by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  have hj : (z ^ j)^3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hu : ‖z^j * (q : ℂ)‖ < 1 := by
    rwa [norm_mul, norm_pow, hz.norm'_eq_one (by decide), one_pow, one_mul]
  have h9 : ‖(q : ℂ)^9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have hA := Complex.ofReal_ne_zero.mpr (product_pos hq hl).ne'
  rw [dissection hj (jacobi hn) (jacobi hu) (jacobi h9), product_cast hq hl,
    ← Complex.ofReal_pow q 9, product_cast (pow_pos hq _) (pow_lt_one₀ hq.le hl (by decide)), x]
  push_cast
  field_simp
  ring

theorem twist_factors {z : ℂ} (hz : IsPrimitiveRoot z 3) (u : ℂ) (k : ℕ) :
    (∏ j ∈ range 3, (1 - (z ^ j * u) ^ k)) =
      if 3 ∣ k then (1 - u ^ k) ^ 3 else 1 - u ^ (3*k) := by
  have h3 : (z^k)^3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  simp only [prod_range_succ, prod_range_zero, pow_zero, pow_one, one_mul,
    mul_pow, show (z^2)^k = (z^k)^2 by rw [← pow_mul, mul_comm, pow_mul]]
  split
  next hd =>
    rw [(hz.pow_eq_one_iff_dvd k).mpr hd]
    ring
  next hd =>
    have hn : z^k ≠ 1 := mt (hz.pow_eq_one_iff_dvd k).mp hd
    have hsum : (z^k)^2 + z^k + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
      rw [mul_zero]
      linear_combination h3
    rw [mul_comm 3 k, pow_mul]
    linear_combination (1-u^k) * (u^k)^2 * h3 - (1-u^k) * u^k * hsum

theorem twist_product {z u : ℂ} (hz : IsPrimitiveRoot z 3) (hu : ‖u‖ < 1) :
    (∏ j ∈ range 3, P (z ^ j * u)) = P (u ^ 3)^4 / P (u ^ 9) := by
  have h9 : ‖u ^ 9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
  rw [eq_div_iff (FiniteCubic.product_ne h9)]
  simpa only [prod_range_succ, prod_range_zero, pow_zero, pow_one, one_mul] using twist hz hu

/-- Multiplication of the three twists, before specializing q. -/
theorem product_ratio_general {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    1 + x q + (x q)^2 / 3 = P (q^3)^12 / (P q^9 * P (q^9)^3) := by
  have hn : ‖(q : ℂ)‖ < 1 := by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  have hζ := zeta_primitive
  have hs : (1 : ℂ) + zeta + zeta^2 = 0 := by
    simpa [sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∏ j ∈ range 3, (1 + (1 - zeta^j) / 3 * (x q : ℂ)) := by
      simp only [prod_range_succ, prod_range_zero, pow_zero, pow_one, one_mul]
      linear_combination ((x q : ℂ)/3 + (x q : ℂ)^2/9)*hs -
        (x q : ℂ)^2/9*hζ.pow_eq_one
    _ = ∏ j ∈ range 3, P (zeta^j * q)^3 / P (q : ℂ)^3 :=
      prod_congr rfl fun j _ => (twist_quotient hq hl hζ j).symm
    _ = _ := by
      rw [prod_div_distrib, prod_pow, twist_product hζ hn, prod_const, card_range,
        ← Complex.ofReal_pow q 3, ← Complex.ofReal_pow q 9,
        product_cast (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide)),
        product_cast (pow_pos hq 9) (pow_lt_one₀ hq.le hl (by decide)),
        product_cast hq hl, div_pow]
      ring

theorem cubic_at_nome : (1 + x nome)^3 = 2 := by
  rw [product_unit, add_sub_cancel, alpha_cube]

/-- Both equalities from multiplication of the three twisted products. -/
theorem product_ratios :
    1 + x nome + (x nome)^2 / 3 = P (nome^3)^12 / (P nome^9 * P (nome^9)^3) ∧
    P (nome^3)^12 / (P nome^9 * P (nome^9)^3) = 1 / (3 * x nome) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have hA := product_pos hq hl
  have hB := positive_power_product hq hl (by decide : 3 ≠ 0)
  have hC := positive_power_product hq hl (by decide : 9 ≠ 0)
  have hr : P (nome^3)^12 / (P nome^9 * P (nome^9)^3) = 1 / (3 * x nome) := by
    unfold x
    field_simp
    have h := nome_reciprocal
    unfold Reciprocal at h
    linear_combination -h
  exact ⟨product_ratio_general hq hl, hr⟩

/-- The argument of the logarithm in equation (4), cubed. -/
theorem argument_cube :
    (√3 * nome ^ (1/4 : ℝ) * (P (nome^9) / P (nome^3)))^3 =
      (3 : ℝ) ^ (1/4 : ℝ) * x nome := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have hB := positive_power_product hq hl (by decide : 3 ≠ 0)
  let a := (3 : ℝ) ^ (1/4 : ℝ)
  let b := nome ^ (1/12 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha2 : √3 = a^2 := by
    unfold a
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have ha4 : a^4 = 3 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hb3 : nome ^ (1/4 : ℝ) = b^3 := by
    unfold b
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  have hb12 : b^12 = nome := by
    unfold b
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  rw [ha2, hb3, x, equation_five]
  change (a^2 * b^3 * (P (nome^9) / P (nome^3)))^3 =
    a * (9 * nome * (P (nome^9) / (a * b * P (nome^3)))^3)
  field_simp
  have ha8 : a^8 = 9 := by linear_combination (a^4+3) * ha4
  rw [ha8, hb12]
  ring

/-- Equation (4) follows already from the Euler rows, before any dissection. -/
theorem equation_four {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (complexRows z) atTop
      (𝓝 (↑(-2*π/√3 * log (√3 * nome ^ (1/4 : ℝ) * (P (nome^9) / P (nome^3))) : ℝ) : ℂ)) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have hB := positive_power_product hq hl (by decide : 3 ≠ 0)
  have hC := positive_power_product hq hl (by decide : 9 ≠ 0)
  have ht := ((rows_limit (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide : 3 ≠ 0))).const_mul
    (2*π/√3)).const_add (π^2/3)
  rw [← pow_mul, show 3*3 = 9 by decide] at ht
  have hlog : log nome = -2*π/√3 := Real.log_exp _
  have he : -2*π/√3 * log (√3 * nome ^ (1/4 : ℝ) * (P (nome^9) / P (nome^3))) =
      π^2/3 + 2*π/√3 * (-log 3/2 + log (P (nome^3)) - log (P (nome^9))) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div hC.ne' hB.ne',Real.log_sqrt (by norm_num),Real.log_rpow hq,hlog]
    have hs : 0 < √3 := by positivity
    field_simp
    ring_nf
    norm_num
    ring
  rw [he]
  apply ((Complex.continuous_ofReal.tendsto _).comp ht).congr
  intro N
  rw [symmetric_rows hz, lattice_euler (q:=nome) rfl]
  rfl

end
end Gauss.Products
