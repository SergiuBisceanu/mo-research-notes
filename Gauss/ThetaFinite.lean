import Gauss.ThetaDefs
import Gauss.ThetaExponent

/-!
# A finite cubic theta identity

Take the coefficient of X^(3k) in the product of three finite
q-binomial polynomials twisted by z, its inverse and 1. Factoring
each orbit of three gives a single polynomial in X³. In the triple
convolution, centering the indices at k gives the hexagonal form.
-/

namespace Gauss.Products.Theta

open Finset Polynomial
noncomputable section

variable {q z : ℂ}

private lemma part_step (q : ℂ) (n : ℕ) :
    part q (n+1) = part q n * (1 - q^(n+1)) := prod_range_succ _ _

private lemma factor_ne (hq : ‖q‖ < 1) (n : ℕ) : 1 - q^(n+1) ≠ 0 := by
  intro h
  have hl := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [← norm_pow, ← sub_eq_zero.mp h, norm_one] at hl
  exact lt_irrefl _ hl

private lemma part_nonzero (hq : ‖q‖ < 1) (n : ℕ) : part q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => factor_ne hq i)

/-- The Gaussian binomial with the ordinary, uncentered indices. -/
def gaussian (q : ℂ) (n j : ℕ) : ℂ :=
  if j ≤ n then part q n / (part q j * part q (n-j)) else 0

private lemma gaussian_zero (hq : ‖q‖ < 1) (n : ℕ) : gaussian q n 0 = 1 := by
  simp [gaussian, show part q 0 = 1 by simp [part], part_nonzero hq]

private lemma gaussian_diag (hq : ‖q‖ < 1) (n : ℕ) : gaussian q n n = 1 := by
  simp [gaussian, show part q 0 = 1 by simp [part], part_nonzero hq]

/-- Pascal's identity, including the two boundary cases. -/
theorem gaussian_succ (hq : ‖q‖ < 1) (n j : ℕ) :
    gaussian q (n+1) (j+1) = gaussian q n (j+1) + q ^ (n-j) * gaussian q n j := by
  rcases lt_trichotomy j n with hj | rfl | hj
  · have h : q ^ (n+1) = q ^ (n-j) * q ^ (j+1) := by
      rw [← pow_add, show n-j+(j+1) = n+1 by omega]
    have hn : part q (n-j) = part q (n-(j+1)) * (1-q^(n-j)) := by
      simpa only [show n-(j+1)+1 = n-j by omega] using part_step q (n-(j+1))
    have ht : 1 - q ^ (n-j) ≠ 0 := by
      simpa only [show n-(j+1)+1 = n-j by omega] using factor_ne hq (n-(j+1))
    rw [gaussian, if_pos (by omega : j+1 ≤ n+1), Nat.succ_sub_succ_eq_sub,
      gaussian, if_pos (show j+1 ≤ n from hj), gaussian, if_pos hj.le, part_step q n, part_step q j, hn, h]
    field_simp [part_nonzero hq, factor_ne hq]
    ring
  · rw [gaussian_diag hq, gaussian_diag hq]
    simp [gaussian]
  · simp [gaussian, hj.not_ge, show ¬ j+1 ≤ n by omega]

/-- Product with linear factors 1 + t q^i X, starting at i = 0. -/
def qpoly (q t : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ range n, (1 + C (t * q^i) * X)

private lemma qpoly_succ (q t : ℂ) (n : ℕ) :
    qpoly q t (n+1) = qpoly q t n + qpoly q t n * C (t*q^n) * X := by
  rw [qpoly, prod_range_succ, mul_add, mul_one, ← mul_assoc, qpoly]

private lemma choose_succ (j : ℕ) : (j+1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ j 1, Nat.choose_one_right, add_comm]

/-- Finite q-binomial theorem, for every coefficient including those
past the end of the product. -/
theorem coeff_qpoly (hq : ‖q‖ < 1) (t : ℂ) (n j : ℕ) :
    (qpoly q t n).coeff j = t^j * q^(j.choose 2) * gaussian q n j := by
  induction n generalizing j with
  | zero =>
    cases j
    · simp [qpoly, gaussian_zero hq]
    · simp [qpoly, gaussian, coeff_one]
  | succ n ih =>
    rw [qpoly_succ, coeff_add]
    cases j with
    | zero => rw [coeff_mul_X_zero, add_zero, ih, gaussian_zero hq, gaussian_zero hq]
    | succ j =>
      rw [coeff_mul_X, coeff_mul_C, ih, ih, gaussian_succ hq, choose_succ, pow_add, pow_succ t]
      by_cases hj : j ≤ n
      · have he : q^j * q^(n-j) = q^n := by rw [← pow_add, Nat.add_sub_of_le hj]
        linear_combination -(t^j * t * q^(j.choose 2) * gaussian q n j) * he
      · simp [gaussian, hj, show ¬ j+1 ≤ n by omega]

private lemma orbit_factor (hz : IsPrimitiveRoot z 3) (u : ℂ[X]) :
    (1 + C z*u) * ((1 + C z⁻¹*u) * (1 + u)) = 1 + u^3 := by
  have he : z⁻¹ = z^2 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hz.pow_eq_one)
  have hs : 1 + z + z⁻¹ = 0 := by
    rw [he]
    simpa [sum_range_succ] using hz.geom_sum_eq_zero (by decide)
  have hp : z * z⁻¹ = 1 := mul_inv_cancel₀ (hz.ne_zero (by decide))
  have hs' : 1 + C z + C z⁻¹ = 0 := by
    simpa only [map_add, map_one, map_zero] using congrArg (C : ℂ →+* ℂ[X]) hs
  have hp' : C z * C z⁻¹ = 1 := by rw [← map_mul, hp, map_one]
  linear_combination (u+u^2) * hs' + (u^2+u^3) * hp'

theorem orbit_product (hz : IsPrimitiveRoot z 3) (q : ℂ) (n : ℕ) :
    qpoly q z n * (qpoly q z⁻¹ n * qpoly q 1 n) =
      expand ℂ 3 (qpoly (q^3) 1 n) := by
  unfold qpoly
  rw [← prod_mul_distrib, ← prod_mul_distrib, map_prod]
  apply prod_congr rfl
  intro i _
  rw [map_add, map_one, map_mul (expand ℂ 3), expand_C, expand_X, one_mul, one_mul,
    show (q^3)^i = (q^i)^3 by rw [← pow_mul, mul_comm, pow_mul],
    map_pow C (q^i), ← mul_pow, C_mul, C_mul, mul_assoc (C z), mul_assoc (C z⁻¹)]
  exact orbit_factor hz (C (q^i) * X)

/-- The two free indices for a triple convolution in degree d. -/
private theorem convolution (P R S : ℂ[X]) (d : ℕ) :
    (P * (R*S)).coeff d =
      ∑ i ∈ range (d+1), ∑ j ∈ range (d-i+1),
        P.coeff i * (R.coeff j * S.coeff (d-i-j)) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]

theorem gaussian_center (q : ℂ) (k i : ℕ) :
    gaussian q (2*k) i = bin q k ((i : ℤ)-k) := by
  have hh : |(i : ℤ)-k| ≤ (k : ℤ) ↔ i ≤ 2*k := by rw [abs_le]; omega
  simp only [gaussian, bin, hh, show ((k:ℤ)+((i:ℤ)-k)).toNat = i by omega,
    show ((k:ℤ)-((i:ℤ)-k)).toNat = 2*k-i by omega]

private def summand (q z : ℂ) (k : ℕ) (x : ℤ × ℤ) : ℂ :=
  bTerm q z x * (bin q k (-(x.1+x.2)) * bin q k x.1 * bin q k x.2)

private lemma supported {k : ℕ} (x : ℤ × ℤ) (h : summand q z k x ≠ 0) :
    |x.1| ≤ (k:ℤ) ∧ |x.2| ≤ (k:ℤ) ∧ |x.1+x.2| ≤ (k:ℤ) := by
  have hb (m : ℤ) (hm : bin q k m ≠ 0) : |m| ≤ (k:ℤ) := by
    by_contra ht
    exact hm (if_neg ht)
  have hi := right_ne_zero_of_mul h
  refine ⟨hb _ (right_ne_zero_of_mul (left_ne_zero_of_mul hi)), hb _ (right_ne_zero_of_mul hi), ?_⟩
  simpa only [abs_neg] using hb _ (left_ne_zero_of_mul (left_ne_zero_of_mul hi))

private lemma twist_power (hz : IsPrimitiveRoot z 3) (k i j : ℕ) :
    z^i * (z⁻¹)^j = z ^ (((i : ℤ)-k) - ((j : ℤ)-k)) := by
  rw [sub_sub_sub_cancel_right, zpow_sub₀ (hz.ne_zero (by decide)), zpow_natCast,
    zpow_natCast, inv_pow, div_eq_mul_inv]

private theorem coeff_row (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3)
    {k i j : ℕ} (h : i+j ≤ 3*k) :
    (qpoly q z (2*k)).coeff i * ((qpoly q z⁻¹ (2*k)).coeff j *
      (qpoly q 1 (2*k)).coeff (3*k-i-j)) =
    q ^ (3 * k.choose 2) * summand q z k ((i:ℤ)-k, (j:ℤ)-k) := by
  let r := 3*k-i-j
  let a := (i:ℤ)-k
  let b := (j:ℤ)-k
  have hr : (r:ℤ)-k = -(a+b) := by unfold r a b; omega
  have he : q ^ (i.choose 2) * (q ^ (j.choose 2) * q ^ (r.choose 2)) =
      q ^ (3 * k.choose 2) * q ^ Q (a,b) := by
    rw [← pow_add, ← pow_add, ← pow_add, center_choose h]
  rw [coeff_qpoly hq, coeff_qpoly hq, coeff_qpoly hq, gaussian_center,
    gaussian_center, gaussian_center, one_pow, one_mul]
  calc
    _ = (z^i * (z⁻¹)^j) * (q ^ (i.choose 2) * (q ^ (j.choose 2) * q ^ (r.choose 2))) *
        (bin q k ((r:ℤ)-k) * bin q k a * bin q k b) := by
      unfold r a b
      ring
    _ = _ := by
      rw [twist_power hz k, he, hr]
      simp only [summand, bTerm, a, b]
      ring

private theorem centered_coefficient (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) (k : ℕ) :
    (qpoly q z (2*k) * (qpoly q z⁻¹ (2*k) * qpoly q 1 (2*k))).coeff (3*k) =
      q ^ (3 * k.choose 2) * ∑' x, summand q z k x := by
  rw [convolution, ← center_reindex (summand q z k) supported, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hi hj
  exact coeff_row hq hz (by omega)

/-- The finite cubic theta identity, before passing to the limit. -/
theorem finite_b (h0 : 0 < ‖q‖) (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) (k : ℕ) :
    (∑' x : ℤ × ℤ, bTerm q z x * (bin q k (-(x.1+x.2)) * bin q k x.1 * bin q k x.2)) =
      bin (q^3) k 0 := by
  have h3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ h0.le hq (by decide)
  have he := centered_coefficient hq hz k
  rw [orbit_product hz, coeff_expand_mul' (by decide : 0 < 3),
    coeff_qpoly h3, gaussian_center, sub_self, one_pow, one_mul, ← pow_mul] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp h0)) he.symm

end
end Gauss.Products.Theta
