import MOResearchNotes.SixProductsEisenstein

/-! Division in the coordinates 1, ω. Rounding both rational coefficients
leaves an error whose norm is at most three quarters of the divisor norm. -/
namespace MOResearchNotes.SixProducts.Projective

private def rounded (a b : ℤ) := round ((a : ℚ) / b)

def quotient (a b : O) : O :=
  ⟨rounded (a*bar b).re (norm b), rounded (a*bar b).im (norm b)⟩

private theorem round_bound (a b : ℤ) (hb : 0 < b) :
    -b ≤ 2*(a-b*rounded a b) ∧ 2*(a-b*rounded a b) ≤ b := by
  have h := abs_le.mp (abs_sub_round ((a : ℚ)/b))
  have hr : (0 : ℚ) < b := by exact_mod_cast hb
  change -(1/2 : ℚ) ≤ (a:ℚ)/b - rounded a b ∧ (a:ℚ)/b - rounded a b ≤ 1/2 at h
  obtain ⟨hl,hu⟩ := h
  field_simp [hr] at hl hu
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem norm_remainder_lt (a b : O) (hb : b ≠ 0) : norm (a-b*quotient a b) < norm b := by
  let d := norm b
  let z := a*bar b
  let q := quotient a b
  let r := a-b*q
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg b) (Ne.symm (mt (norm_zero_iff b).mp hb))
  let x := z.re - d*q.re
  let y := z.im - d*q.im
  obtain ⟨xl,xu⟩ : -d ≤ 2*x ∧ 2*x ≤ d := round_bound z.re d hd
  obtain ⟨yl,yu⟩ : -d ≤ 2*y ∧ 2*y ≤ d := round_bound z.im d hd
  have xx : 4*x^2 ≤ d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-2*x) (by linarith : 0 ≤ d+2*x)]
  have yy : 4*y^2 ≤ d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-2*y) (by linarith : 0 ≤ d+2*y)]
  have hr : r*bar b = (⟨x,y⟩ : O) := by
    calc r*bar b = z - (b*bar b)*q := by dsimp [r,z]; ring
         _ = _ := by rw [product_bar]; ext <;> simp [x,y,d,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have hid := congrArg norm hr
  rw [norm_mul, norm_bar] at hid
  change norm r * d = x^2-x*y+y^2 at hid
  change norm r < d
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h hd.le, sq_nonneg (x+y)]

instance : EuclideanDomain O where
  quotient := quotient
  quotient_zero a := by ext <;> simp [quotient,rounded,norm]
  remainder a b := a-b*quotient a b
  quotient_mul_add_remainder_eq a b := by ring
  r := fun a b => (norm a).toNat < (norm b).toNat
  r_wellFounded := (measure fun a : O => (norm a).toNat).wf
  remainder_lt a b h := (Int.toNat_lt_toNat (lt_of_le_of_lt (norm_nonneg _) (norm_remainder_lt a b h))).mpr (norm_remainder_lt a b h)
  mul_left_not_lt a b hb := by
    apply not_lt_of_ge
    apply Int.toNat_le_toNat
    rw [norm_mul]
    have h : 0 < norm b := lt_of_le_of_ne (norm_nonneg b) (Ne.symm (mt (norm_zero_iff b).mp hb))
    nlinarith [mul_nonneg (norm_nonneg a) (show 0 ≤ norm b-1 by omega)]

end MOResearchNotes.SixProducts.Projective
