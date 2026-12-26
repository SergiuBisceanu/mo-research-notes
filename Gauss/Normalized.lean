import Gauss.Envelope

/-!
Pass from the integral adjoint coefficients to the normalised plane X+Y+Z=3.
Here k is one third of the value C + νB + ν²A at the real embedding.
-/

open Real
noncomputable section
namespace Gauss.Correction

variable {n ν A B C D k p q : ℝ}

structure Coordinates (ν A B C k p q : ℝ) : Prop where
  x : X p q = C/k
  y : Y p q = ν*B/k
  z : Z p = ν^2*A/k

theorem coordinates_exist (hk : k ≠ 0) (hs : 3*k = C+ν*B+ν^2*A) :
    ∃ p q, Coordinates ν A B C k p q := by
  refine ⟨(k-ν^2*A)/(2*k), (ν*B-C)/(2*√3*k), ?_⟩
  have hr : √3 ≠ 0 := by positivity
  constructor
  · unfold X
    field_simp
    linear_combination hs
  · unfold Y
    field_simp
    linear_combination hs
  · unfold Z
    field_simp
    ring

theorem Coordinates.norm (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C) :
    D^2 = (3*k)^3 * R p q := by
  have he := cubic_norm p q
  unfold P at he
  rw [h.x,h.y,h.z] at he
  field_simp at he
  rw [hD, ← hν]
  linear_combination he

theorem Coordinates.product (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) : n*A*B*C = k^3 * P p q := by
  rw [P, h.x,h.y,h.z, ← hν]
  field_simp

theorem Coordinates.mean (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hv : ν ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    G n A B C / ν = (Y p q / Z p + X p q / Y p q + Z p / X p q)/3 := by
  rw [G, h.x, h.y, h.z, ← hν]
  field_simp

theorem Coordinates.first (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C)
    (hv : ν ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    D^2/(9*B*C^2) / ν = 3*R p q / (X p q ^ 2 * Y p q) := by
  rw [h.norm hk hν hD, h.x, h.y]
  field_simp
  ring

theorem Coordinates.relative (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C) :
    L n A B C D = 3*R p q/P p q := by
  unfold L
  rw [h.norm hk hν hD, show 9*n*A*B*C = 9*(n*A*B*C) by ring, h.product hk hν,
    show (3*k)^3 * R p q = (9*k^3)*(3*R p q) by ring, ← mul_assoc 9 (k^3),
    mul_div_mul_left _ _ (by positivity)]

/-- Direct error identity for the ratio computed from the cubed row. -/
theorem Coordinates.cubed (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hv : ν ≠ 0) (hs : 4*R p q ^ 3 < 1) :
    n*(3*A*C^2+3*B^2*C+3*n*A^2*B) / (C^3+n*B^3+n^2*A^3+6*n*A*B*C) / ν - 1 =
      rescaledError p q := by
  rw [← cubed_row_error hs, div_right_comm,
    ← mul_div_mul_left _ (X p q ^ 3 + Y p q ^ 3 + Z p ^ 3 + 6*P p q) (pow_ne_zero 3 hk),
    P, h.x, h.y, h.z, ← hν]
  congr 2 <;> field_simp
  ring

/-- Exact error of the original marginal correction in the same coordinates. -/
theorem Coordinates.marginal (h : Coordinates ν A B C k p q) (hk : k ≠ 0)
    (hν : ν^3 = n) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C)
    (hv : ν ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0) :
    ((G n A B C - D^2/(9*B*C^2))/ν - 1) * P p q =
      H p q + 3*R p q*(X p q-Z p)/X p q := by
  rw [sub_div, h.mean hk hν hv ha hb hc, h.first hk hν hD hv hb hc]
  apply one_sided
  · rw [h.x]; exact div_ne_zero hc hk
  · rw [h.y]; exact div_ne_zero (mul_ne_zero hv hb) hk
  · rw [h.z]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) ha) hk

end Gauss.Correction
