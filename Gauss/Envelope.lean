import Gauss.Correction

/-!
Sharp finite-radius bounds for the rescaled estimate. Cubing the phase turns a
level set of the error into a line. Its intersections with the circle give
every value in the resulting interval, including both endpoints.
-/

open Real
noncomputable section
namespace Gauss.Correction

private def U (p q : ℝ) := p^3-3*p*q^2
private def V (p q : ℝ) := 3*p^2*q-q^3

private theorem phase_circle (p q : ℝ) :
    U p q ^ 2 + V p q ^ 2 = R p q ^ 3 := by unfold U V R; ring

/-- Cubing a complex coordinate maps a circle onto a circle. -/
private theorem circle_lift {u m l : ℝ} (h : m^2+l^2 = u^3) :
    ∃ p q : ℝ, R p q = u ∧ U p q = m ∧ V p q = l := by
  let z := ((m : ℂ) + l*Complex.I) ^ (1/3 : ℂ)
  have he : z^3 = (m : ℂ) + l*Complex.I := by
    unfold z
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hm := congrArg Complex.re he
  have hl := congrArg Complex.im he
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im] at hm hl
  have hm' : U z.re z.im = m := by unfold U; linear_combination hm
  have hl' : V z.re z.im = l := by unfold V; linear_combination hl
  refine ⟨z.re,z.im,?_,hm',hl'⟩
  apply (show Odd 3 by decide).strictMono_pow.injective
  change R z.re z.im ^ 3 = u^3
  rw [← phase_circle, hm', hl', h]

private theorem circle_line (a e ρ : ℝ) :
    (∃ m l : ℝ, m^2+l^2 = ρ ∧ a*m+√3*l = e) ↔ e^2 ≤ ρ*(a^2+3) := by
  have hr : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨m,l,rfl,rfl⟩
    rw [show (m^2+l^2)*(a^2+3) = (a*m+√3*l)^2 + (√3*m-a*l)^2 by
      linear_combination -(m^2+l^2)*hr]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro h
    let d := √(ρ*(a^2+3)-e^2)
    have hd : d^2 = ρ*(a^2+3)-e^2 := Real.sq_sqrt (sub_nonneg.mpr h)
    have hn : a^2+3 ≠ 0 := by positivity
    refine ⟨(a*e-√3*d)/(a^2+3), (√3*e+a*d)/(a^2+3), ?_, ?_⟩
    · field_simp
      linear_combination (e^2+d^2)*hr + (a^2+3)*hd
    · field_simp
      linear_combination e*hr

/-- Exact error of the rescaled estimate in normalised coordinates. -/
def rescaledError (p q : ℝ) := H p q / (1-2*(p^3-3*p*q^2))

private theorem error_line {p q e : ℝ} (hs : 4*R p q ^ 3 < 1) :
    rescaledError p q = e ↔ (3+2*e)*U p q + √3*V p q = e := by
  have hd : 1-2*U p q ≠ 0 := by
    nlinarith [phase_circle p q, sq_nonneg (V p q)]
  change (3*U p q + √3*V p q)/(1-2*U p q) = e ↔ _
  rw [div_eq_iff hd]
  constructor <;> intro h <;> linear_combination h

/-- Closed interval of attainable errors on R = u, before taking square roots. -/
theorem sharp_square {u e : ℝ} (hs : 4*u^3 < 1) :
    (∃ p q : ℝ, R p q = u ∧ rescaledError p q = e) ↔
      ((1-4*u^3)*e - 6*u^3)^2 ≤ 12*u^3*(1-u^3) := by
  have h : (∃ p q : ℝ, R p q = u ∧ rescaledError p q = e) ↔
      ∃ m l : ℝ, m^2+l^2 = u^3 ∧ (3+2*e)*m+√3*l = e := by
    constructor
    · rintro ⟨p,q,hp,he⟩
      exact ⟨U p q,V p q, by rw [phase_circle,hp], (error_line (by rwa [hp])).mp he⟩
    · rintro ⟨m,l,hm,hl⟩
      obtain ⟨p,q,hp,rfl,rfl⟩ := circle_lift hm
      exact ⟨p,q,hp,(error_line (by rwa [hp])).mpr hl⟩
  rw [h, circle_line, ← sub_nonneg, ← sub_nonneg (b := ((1-4*u^3)*e - 6*u^3)^2)]
  have he : 12*u^3*(1-u^3) - ((1-4*u^3)*e - 6*u^3)^2 =
       (1-4*u^3) * (u^3*((3+2*e)^2+3)-e^2) := by ring
  rw [he, mul_nonneg_iff_of_pos_left (sub_pos.mpr hs)]

/-- Both finite-radius endpoints are attained. -/
theorem sharp_interval {u e : ℝ} (hu : 0 ≤ u) (hs : 4*u^3 < 1) :
    (∃ p q : ℝ, R p q = u ∧ rescaledError p q = e) ↔
      (6*u^3 - √(12*u^3*(1-u^3))) / (1-4*u^3) ≤ e ∧
      e ≤ (6*u^3 + √(12*u^3*(1-u^3))) / (1-4*u^3) := by
  have ht : 0 < 1-u^3 := by linarith
  have hr : 0 ≤ 12*u^3*(1-u^3) := by positivity
  have hd : 0 < 1-4*u^3 := sub_pos.mpr hs
  rw [sharp_square hs, ← sq_abs, ← Real.le_sqrt (abs_nonneg _) hr, abs_le,
    div_le_iff₀ hd, le_div_iff₀ hd]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

/-- The normalised ratio from the cubed row has no poles on 4R³ < 1.
This includes points where an individual cyclic ratio has a zero denominator. -/
theorem cubed_row_error {p q : ℝ} (hs : 4*R p q ^ 3 < 1) :
    3*(Y p q ^ 2 * X p q + X p q ^ 2 * Z p + Z p ^ 2 * Y p q) /
      (X p q ^ 3 + Y p q ^ 3 + Z p ^ 3 + 6*P p q) - 1 = rescaledError p q := by
  have hd : 1-2*U p q ≠ 0 := by
    nlinarith [phase_circle p q, sq_nonneg (V p q)]
  have he : P p q + 3*R p q = 1-2*U p q := by rw [product]; unfold U; ring
  have hc : X p q ^ 3 + Y p q ^ 3 + Z p ^ 3 + 6*P p q = 9*(1-2*U p q) := by
    linear_combination cubic_norm p q + 9*he
  have ht : 3*(Y p q ^ 2 * X p q + X p q ^ 2 * Z p + Z p ^ 2 * Y p q) =
      9*((1-2*U p q)+H p q) := by
    linear_combination 3*cyclic_error p q + 9*he
  rw [hc,ht,mul_div_mul_left _ _ (by norm_num : (9:ℝ) ≠ 0)]
  change _ = H p q / (1-2*U p q)
  field_simp
  ring

/-- All values allowed by the homogeneous bound for H occur. -/
theorem H_range (u e : ℝ) :
    (∃ p q : ℝ, R p q = u ∧ H p q = e) ↔ e^2 ≤ 12*u^3 := by
  rw [show 12*u^3 = u^3*((3:ℝ)^2+3) by ring, ← circle_line]
  constructor
  · rintro ⟨p,q,hp,he⟩
    exact ⟨U p q, V p q, by rw [phase_circle,hp], he⟩
  · rintro ⟨m,l,hm,hl⟩
    obtain ⟨p,q,hp,rfl,rfl⟩ := circle_lift hm
    exact ⟨p,q,hp,hl⟩

theorem J_extrema : R 1 0 = 1 ∧ R (-1) 0 = 1 ∧ J 1 0 = 12 ∧ J (-1) 0 = -12 := by
  norm_num [R,J]

end Gauss.Correction
