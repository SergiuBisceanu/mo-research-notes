import MOResearchNotes.SixProductsGroups
import Mathlib.Algebra.QuadraticAlgebra

/-! The maximal Eisenstein order, its six units and its reduction modulo 1−ω. -/

namespace MOResearchNotes.SixProducts.Projective

abbrev O := QuadraticAlgebra ℤ (-1) (-1)
def ω : O := ⟨0,1⟩

def norm (z : O) : ℤ := z.re^2 - z.re*z.im + z.im^2

theorem norm_mul (x y : O) : norm (x*y) = norm x * norm y := by
  simp [norm, QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring

theorem norm_zero_iff (z : O) : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    change z.re^2 - z.re*z.im + z.im^2 = 0 at h
    have hr : z.re^2 = 0 := by nlinarith [sq_nonneg (z.re-2*z.im),sq_nonneg z.re]
    have hi : z.im^2 = 0 := by nlinarith [sq_nonneg (2*z.re-z.im),sq_nonneg z.im]
    ext <;> simp_all
  · rintro rfl; rfl

theorem norm_nonneg (z : O) : 0 ≤ norm z := by
  unfold norm
  nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem norm_unit (u : Oˣ) : norm u = 1 := by
  have h := norm_mul (u : O) (↑u⁻¹ : O)
  rw [Units.mul_inv] at h
  change 1 = _ at h
  have pone := Int.eq_one_of_mul_eq_one_right (norm_nonneg (u : O)) h.symm
  exact pone

def bar : O ≃+* O where
  toFun z := ⟨z.re-z.im,-z.im⟩
  invFun z := ⟨z.re-z.im,-z.im⟩
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
  map_add' x y := by ext <;> simp <;> ring

@[simp] theorem bar_bar (z : O) : bar (bar z) = z := bar.left_inv z
theorem norm_bar (z : O) : norm (bar z) = norm z := by dsimp [norm,bar]; ring
theorem product_bar (z : O) : z * bar z = (norm z : ℤ) := by
  ext <;> dsimp [norm,bar,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

def reduction : O →+* ZMod 3 where
  toFun z := (z.re+z.im : ℤ)
  map_zero' := by simp
  map_one' := by rfl
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -(zmod_3_eq_zero : (3:ZMod 3) = 0) * (x.im : ZMod 3) * y.im
where
  zmod_3_eq_zero : (3:ZMod 3) = 0 := by decide

@[simp] theorem reduction_bar (z : O) : reduction (bar z) = reduction z := by
  change (((z.re-z.im) + -z.im : ℤ) : ZMod 3) = ((z.re+z.im : ℤ) : ZMod 3)
  push_cast
  have h : (3 : ZMod 3) = 0 := by decide
  linear_combination - (z.im : ZMod 3) * h

abbrev Sign := (ZMod 3)ˣ

theorem sign_cases (a : Sign) : a = 1 ∨ a = -1 := by decide +revert
theorem sign_square (a : Sign) : a^2 = 1 := by decide +revert

/-- A unit whose reduction is 1 has a square root in the Eisenstein units. -/
theorem square_of_reduction_one (u : Oˣ) (hu : reduction u = 1) :
    ∃ t : Oˣ, t^2 = u := by
  have hn := norm_unit u
  change (u : O).re^2 - (u : O).re*(u : O).im + (u : O).im^2 = 1 at hn
  have hr : (u : O).re^2 ≤ 1 := by
    by_contra! h
    have h2 : (u : O).re^2 ≥ 4 := by
      by_cases hl : (u : O).re ≤ -2
      · nlinarith [mul_self_nonneg ((u : O).re+2),mul_nonneg (by omega : 0 ≤ -(u : O).re-2) (by omega : 0 ≤ -(u : O).re+2)]
      · by_cases hh : 2 ≤ (u : O).re
        · nlinarith [mul_nonneg (by omega : 0 ≤ (u : O).re-2) (by omega : 0 ≤ (u : O).re+2)]
        · interval_cases (u : O).re <;> norm_num at h
    nlinarith [sq_nonneg ((u : O).re-2*(u : O).im)]
  have hi : (u : O).im^2 ≤ 1 := by
    nlinarith [sq_nonneg (2*(u : O).re-(u : O).im),sq_nonneg ((u : O).re-(u : O).im)]
  have hre : -1 ≤ (u : O).re ∧ (u : O).re ≤ 1 := by constructor <;> nlinarith [sq_nonneg ((u : O).re+1),sq_nonneg ((u : O).re-1)]
  have him : -1 ≤ (u : O).im ∧ (u : O).im ≤ 1 := by constructor <;> nlinarith [sq_nonneg ((u : O).im+1),sq_nonneg ((u : O).im-1)]
  refine ⟨u^2, ?_⟩
  apply Units.ext
  change ((u : O)^2)^2 = (u : O)
  change (((u : O).re + (u : O).im : ℤ) : ZMod 3) = 1 at hu
  generalize he : (u : O) = z at *
  obtain ⟨a,b⟩ := z
  dsimp at *
  obtain ⟨h₁,h₂⟩ := hre
  obtain ⟨h₃,h₄⟩ := him
  interval_cases a <;> interval_cases b <;> revert hn hu <;> decide

def form (x : Point) (u v : O) : ℤ :=
  x 0 * norm (u+v) + x 1 * norm (u-ω*v) + x 2 * norm u + x 3 * norm v

theorem form_pair (x : Point) (u v : O) :
    form x u v = Groups.hermitian x (u.re,u.im) (v.re,v.im) := by
  dsimp [form,Groups.hermitian,Groups.normSq,Groups.omegaMul,norm,ω,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem form_scale (x : Point) (u v l : O) :
    form x (l*u) (l*v) = norm l * form x u v := by
  simp only [form, ← mul_add, show ω*(l*v) = l*(ω*v) by ring, ← mul_sub,norm_mul]
  ring

end MOResearchNotes.SixProducts.Projective
