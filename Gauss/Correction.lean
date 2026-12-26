import Mathlib

/-!
The identity in Gauss, Werke VIII, p. 23 and the error terms of the
one-sided, averaged and rescaled approximations to the real cube root.
-/

open Real
noncomputable section
namespace Gauss.Correction

/-- Gauss's exact error formula with denominators cleared. -/
theorem gauss {ν n a b c A B C t : ℝ} (hν : ν^3 = n)
    (hA : A = b^2-a*c) (hB : B = n*c^2-a*b) (hC : C = a^2-n*b*c)
    (ht : t = a+b*ν+c*ν^2) :
    B^2*C + C^2*A + n*A^2*B - 3*ν*A*B*C =
      t^2 * (a*(a*A-b*B) + ν*b*(b*B-c*C) + ν^2*c*(c*C-a*A)) := by
  rw [hA, hB, hC, ht, ← hν]
  ring

/-- The norm of the adjoint is the square of the norm of the original row. -/
theorem norm_adjoint {n a b c A B C D : ℝ} (hA : A = b^2-a*c) (hB : B = n*c^2-a*b)
    (hC : C = a^2-n*b*c) (hD : D = a^3+n*b^3+n^2*c^3-3*n*a*b*c) :
    D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C := by
  rw [hD, hA, hB, hC]
  ring

def G (n A B C : ℝ) := (B/A + C/B + n*A/C) / 3

def L (n A B C D : ℝ) := D^2/(9*n*A*B*C)

/-- The three cyclic corrections have mean G L, independently of the norm relation. -/
theorem mean_correction {n A B C : ℝ} (hn : n ≠ 0) (ha : A ≠ 0)
    (hb : B ≠ 0) (hc : C ≠ 0) (D : ℝ) :
    (D^2/(9*B*C^2) + D^2/(9*n*A*B^2) + D^2/(9*n*C*A^2))/3 =
      G n A B C * L n A B C D := by
  unfold G L
  field_simp
  ring

/-- The quotient on the cubed row is the rescaled estimate. -/
theorem cubed_ratio {n A B C D : ℝ} (hn : n ≠ 0) (ha : A ≠ 0)
    (hb : B ≠ 0) (hc : C ≠ 0)
    (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C) :
    G n A B C / (1 + L n A B C D) =
      n*(3*A*C^2+3*B^2*C+3*n*A^2*B) / (C^3+n*B^3+n^2*A^3+6*n*A*B*C) := by
  have h : 9*n*A*B*C ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ h]
  congr 1
  · unfold G
    field_simp
    ring
  · unfold L
    rw [hD]
    field_simp
    ring

def X (p q : ℝ) := 1+p-√3*q
def Y (p q : ℝ) := 1+p+√3*q
def Z (p : ℝ) := 1-2*p
def R (p q : ℝ) := p^2+q^2
def P (p q : ℝ) := X p q * Y p q * Z p
def H (p q : ℝ) := 3*(p^3-3*p*q^2) + √3*(3*p^2*q-q^3)
def J (p q : ℝ) := 12*p^3 - 4*√3*q^3

private theorem sq_three : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
private theorem cube_three : (√3)^3 = 3*√3 := by rw [pow_succ, sq_three]

theorem cubic_norm (p q : ℝ) :
    X p q ^ 3 + Y p q ^ 3 + Z p ^ 3 - 3*P p q = 27*R p q := by
  unfold P X Y Z R
  ring_nf
  rw [sq_three]
  ring

theorem product (p q : ℝ) :
    P p q = 1 - 3*R p q - 2*(p^3-3*p*q^2) := by
  unfold P X Y Z R
  ring_nf
  rw [sq_three]
  ring

theorem cyclic_error (p q : ℝ) :
    Y p q ^ 2 * X p q + X p q ^ 2 * Z p + Z p ^ 2 * Y p q - 3*P p q =
    9*R p q + 3*H p q := by
  unfold P X Y Z R H
  ring_nf
  rw [sq_three, cube_three]
  ring

/-- Exact error after subtracting the first marginal correction. -/
theorem one_sided {p q : ℝ}
    (hx : X p q ≠ 0) (hy : Y p q ≠ 0) (hz : Z p ≠ 0) :
    ((Y p q / Z p + X p q / Y p q + Z p / X p q)/3 -
      3*R p q / (X p q ^ 2 * Y p q) - 1) * P p q =
      H p q + 3*R p q*(X p q-Z p)/X p q := by
  have h := cyclic_error p q
  unfold P at h ⊢
  field_simp
  linear_combination X p q * h

theorem cubic_remainder (p q : ℝ) :
    H p q + 3*R p q*(3*p-√3*q) = J p q := by
  unfold H R J
  ring

theorem H_bound (p q : ℝ) : H p q ^ 2 ≤ 12 * R p q ^ 3 := by
  apply sub_nonneg.mp
  rw [show 12 * R p q ^ 3 - H p q ^ 2 =
      (√3*(p^3-3*p*q^2) - 3*(3*p^2*q-q^3))^2 by
    unfold H R
    ring_nf
    rw [sq_three]
    ring]
  exact sq_nonneg _

theorem J_bound (p q : ℝ) : J p q ^ 2 ≤ 144 * R p q ^ 3 := by
  apply sub_nonneg.mp
  rw [show 144 * R p q ^ 3 - J p q ^ 2 =
      (12*p^2*q+4*√3*q^2*p)^2 + 96*(p^2+q^2)*(3*p^2*q^2+q^4) by
    unfold J R
    ring_nf
    rw [sq_three]
    ring]
  positivity

theorem circle_bounds {p q : ℝ} (h : R p q = 1) :
    |J p q| ≤ 12 ∧ H p q ^ 2 ≤ 12 := by
  have hh := H_bound p q
  have hj := J_bound p q
  rw [h, one_pow, mul_one] at hh hj
  exact ⟨by nlinarith [sq_abs (J p q)], hh⟩

/-- The error of the uncorrected estimate after normalisation. -/
theorem uncorrected {p q : ℝ} (hx : X p q ≠ 0) (hy : Y p q ≠ 0) (hz : Z p ≠ 0) :
    ((Y p q / Z p + X p q / Y p q + Z p / X p q)/3-1) * P p q =
      3*R p q + H p q := by
  have h := cyclic_error p q
  unfold P at h ⊢
  field_simp
  linear_combination h

/-- After rescaling, the numerator of the normalised error is exactly H. -/
theorem rescaled {p q : ℝ} (hx : X p q ≠ 0) (hy : Y p q ≠ 0) (hz : Z p ≠ 0)
    (hd : P p q + 3*R p q ≠ 0) :
    (Y p q / Z p + X p q / Y p q + Z p / X p q)/3 / (1 + 3*R p q/P p q) - 1 =
      H p q / (1-2*(p^3-3*p*q^2)) := by
  have hp : P p q ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  rw [show 1-2*(p^3-3*p*q^2) = P p q + 3*R p q by rw [product]; ring,
    ← mul_div_mul_right _ (1 + 3*R p q/P p q) hp, add_mul, one_mul, div_mul_cancel₀ _ hp]
  rw [sub_eq_iff_eq_add, div_add_one hd, div_left_inj' hd]
  linear_combination uncorrected hx hy hz

/-- The mean of the three corrections has the same cubic leading term as rescaling. -/
theorem averaged {p q : ℝ} (hx : X p q ≠ 0) (hy : Y p q ≠ 0) (hz : Z p ≠ 0) :
    ((Y p q / Z p + X p q / Y p q + Z p / X p q)/3 * (1 - 3*R p q/P p q) - 1) *
      P p q ^ 2 = H p q * P p q - 3*R p q*(3*R p q + H p q) := by
  have hp : P p q ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) hz
  generalize he : (Y p q / Z p + X p q / Y p q + Z p / X p q)/3 = e
  have h := uncorrected hx hy hz
  rw [he] at h
  field_simp
  linear_combination (P p q - 3*R p q)*h

end Gauss.Correction
