import Gauss.Products

/-!
The reciprocal product formula at the point used by Gauss.
Pairing the two halves of the theta series at its odd half-period gives zero.
Pairing its derivative gives the Jacobi series, and inversion at this point
therefore has no inhomogeneous term. Fourth powers eliminate the square root.
-/

open Filter Finset Topology Real Complex
noncomputable section
namespace Gauss.Products

private theorem theta_pair {τ q : ℂ} (hq : q = cexp (2 * π * I * τ)) (k : ℕ) :
    jacobiTheta₂_term k ((1+τ)/2) τ = (-1 : ℂ)^k * q^(triangle k) ∧
    jacobiTheta₂_term (-(k+1)) ((1+τ)/2) τ = -((-1 : ℂ)^k * q^(triangle k)) := by
  have ht : 2 * (triangle k : ℂ) = k * ((k : ℂ) + 1) := by
    exact_mod_cast (show 2 * triangle k = k * (k+1) from
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k))
  unfold jacobiTheta₂_term
  push_cast
  constructor
  · rw [show 2*π*I*k*((1+τ)/2) + π*I*(k : ℂ)^2*τ =
        k*(π*I) + (triangle k : ℂ)*(2*π*I*τ) by
        linear_combination -(π*I*τ) * ht,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hq]
  · rw [show 2*π*I*(-((k : ℂ)+1))*((1+τ)/2) + π*I*(-((k : ℂ)+1))^2*τ =
        ((k+1 : ℕ) : ℂ)*(-(π*I)) + (triangle k : ℂ)*(2*π*I*τ) by
        push_cast
        linear_combination -(π*I*τ) * ht,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, hq, pow_succ]
    simp

private theorem theta_zero {τ q : ℂ} (hτ : 0 < τ.im) (hq : q = cexp (2 * π * I * τ)) :
    jacobiTheta₂ ((1+τ)/2) τ = 0 := by
  have h := (hasSum_jacobiTheta₂_term ((1+τ)/2) hτ).nat_add_neg_add_one
  have hp (k : ℕ) : jacobiTheta₂_term k ((1+τ)/2) τ +
      jacobiTheta₂_term (-(k+1)) ((1+τ)/2) τ = 0 := by
    rw [(theta_pair hq k).1, (theta_pair hq k).2, add_neg_cancel]
  simp_rw [hp] at h
  exact h.unique hasSum_zero

private theorem theta_derivative {τ q : ℂ} (hτ : 0 < τ.im) (hq : q = cexp (2 * π * I * τ))
    (hj : Jacobi q) : jacobiTheta₂' ((1+τ)/2) τ = (2*π*I) * P q ^ 3 := by
  have h := (hasSum_jacobiTheta₂'_term ((1+τ)/2) hτ).nat_add_neg_add_one.tendsto_sum_nat
  have hp (k : ℕ) : jacobiTheta₂'_term k ((1+τ)/2) τ +
      jacobiTheta₂'_term (-(k+1)) ((1+τ)/2) τ = (2*π*I) * term q k := by
    unfold jacobiTheta₂'_term term
    rw [(theta_pair hq k).1, (theta_pair hq k).2]
    push_cast
    ring
  simp_rw [hp, ← mul_sum] at h
  exact tendsto_nhds_unique h (hj.const_mul _)

private theorem derivative_inversion {τ q w : ℂ} (hτ : 0 < τ.im)
    (hq : q = cexp (2 * π * I * τ)) (hw : w = cexp (2 * π * I * (-1/τ)))
    (hj : Jacobi q) (hk : Jacobi w) :
    P q ^ 3 = 1 / (-I * τ) ^ (1/2 : ℂ) * cexp (-π*I*((1+τ)/2)^2 / τ) / τ * (-(P w ^ 3)) := by
  have hn : τ ≠ 0 := by rintro rfl; simp at hτ
  have hs : 0 < (-1 / τ).im := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hτ (normSq_pos.mpr hn)
  have hz : (1+τ)/2 / τ = -((1+(-1/τ))/2)+1 := by field_simp; ring
  have h := jacobiTheta₂'_functional_equation ((1+τ)/2) τ
  rw [theta_derivative hτ hq hj, hz, jacobiTheta₂'_add_left, jacobiTheta₂_add_left,
    jacobiTheta₂'_neg_left, jacobiTheta₂_neg_left, theta_zero hs hw,
    theta_derivative hs hw hk, mul_zero, sub_zero] at h
  have hp : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  apply mul_left_cancel₀ hp
  rw [h]
  ring

private theorem inversion_factor (τ : ℂ) (hn : τ ≠ 0) :
    (1 / (-I * τ) ^ (1/2 : ℂ) * cexp (-π*I*((1+τ)/2)^2 / τ) / τ)^4 =
    cexp (-π*I*(τ-(-1/τ))) / (-I*τ)^6 := by
  have hr : ((-I*τ) ^ (1/2 : ℂ)) ^ 4 = (-I*τ) ^ 2 := by
    rw [← Complex.cpow_mul_nat, ← Complex.cpow_natCast]
    norm_num
  have he : cexp (-π*I*((1+τ)/2)^2 / τ)^4 = cexp (-π*I*(τ-(-1/τ))) := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    push_cast
    field_simp
    ring
  have hd : (-I*τ)^6 = (-I*τ)^2 * τ^4 := by
    rw [show 6 = 2+4 by rfl, pow_add, mul_pow (-I) τ 4, neg_pow, I_pow_four]
    norm_num
  rw [div_pow, mul_pow, div_pow, one_pow, hr, he, hd]
  ring

/-- The twelfth-power transformation of the Euler product under inversion. -/
theorem product_inversion {τ q w : ℂ} (hτ : 0 < τ.im)
    (hq : q = cexp (2 * π * I * τ)) (hw : w = cexp (2 * π * I * (-1/τ)))
    (hj : Jacobi q) (hk : Jacobi w) :
    P q ^ 12 = cexp (-π*I*(τ-(-1/τ))) / (-I*τ)^6 * P w ^ 12 := by
  have hn : τ ≠ 0 := by rintro rfl; simp at hτ
  rw [show 12 = 3*4 by rfl, pow_mul, derivative_inversion hτ hq hw hj hk,
    mul_pow, inversion_factor τ hn, neg_pow, ← pow_mul]
  norm_num

/-- At the imaginary quadratic point τ = i/√3, inversion is tripling. -/
theorem reciprocal {q : ℝ} (hq : q = Real.exp (-2*π/√3))
    (hj : Jacobi (q : ℂ)) (hj3 : Jacobi ((q : ℂ)^3)) : Reciprocal q := by
  let τ : ℂ := ↑(1/√3 : ℝ) * I
  have hτ : 0 < τ.im := by simp [τ]
  have hn : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  have ht : τ^2 = -1/3 := by
    have h : (1/√3 : ℝ)^2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    unfold τ
    rw [mul_pow, I_sq, ← ofReal_pow, h]
    push_cast
    ring
  have hs : -1/τ = 3*τ := by
    apply (div_eq_iff hn).2
    linear_combination -3 * ht
  have hd : (-I*τ)^6 = 1/27 := by
    rw [show 6 = 2*3 by rfl, pow_mul, mul_pow, neg_sq, I_sq, ht]
    norm_num
  have hu : (q : ℂ) = cexp (2 * π * I * τ) := by
    rw [hq, ofReal_exp]
    congr 1
    unfold τ
    push_cast
    linear_combination -(2 * π / (↑(√3 : ℝ) : ℂ)) * I_sq
  have hw : (q : ℂ)^3 = cexp (2 * π * I * (-1/τ)) := by
    rw [hs, hu, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := product_inversion hτ hu hw hj hj3
  rw [hs, hd, show -π*I*(τ-3*τ) = 2*π*I*τ by ring, ← hu,
    show (q : ℂ) / (1 / 27) = 27*q by ring] at h
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (by positivity)
  rw [product_cast hq0 hq1, ← ofReal_pow q 3, product_cast (pow_pos hq0 3)
    (pow_lt_one₀ hq0.le hq1 (by decide))] at h
  unfold Reciprocal
  exact_mod_cast h

end Gauss.Products
