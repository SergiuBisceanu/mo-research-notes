import Mathlib

/-!
For a norm-one element of a pure cubic order which exceeds one in the
real embedding, the arguments of the powers at either nonreal embedding
are dense in the circle, even on each infinite arithmetic progression.
-/

namespace Gauss.Phase

open Real

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))

/-- Evaluation in the power basis, equally for real and nonreal embeddings. -/
def value {R : Type} [CommRing R] (x : R) (a b c : ℤ) : R :=
  (a:R) + b*x + c*x^2

def norm (n a b c : ℤ) : ℤ := a^3 + n*b^3 + n^2*c^3 - 3*n*a*b*c

theorem value_mul {R : Type} [CommRing R] {x : R} {n : ℤ} (hx : x^3 = n)
    (a b c d e f : ℤ) :
    value x a b c * value x d e f =
      value x (a*d + n*(b*f+c*e)) (a*e+b*d+n*c*f) (a*f+b*e+c*d) := by
  unfold value
  push_cast
  rw [← hx]
  ring

/-- The same integer coefficients work at both embeddings for each power. -/
theorem power_basis {ν : ℝ} {β : ℂ} {n : ℤ}
    (hν : ν^3 = n) (hβ : β^3 = n) (a b c : ℤ) (k : ℕ) :
    ∃ d e f : ℤ, (value ν a b c)^k = value ν d e f ∧
                  (value β a b c)^k = value β d e f := by
  induction k with
  | zero => exact ⟨1,0,0,by simp [value],by simp [value]⟩
  | succ k ih =>
    obtain ⟨d,e,f,hr,hc⟩ := ih
    rw [pow_succ, pow_succ, hr, hc, value_mul hν, value_mul hβ]
    exact ⟨_,_,_,rfl,rfl⟩

theorem zeta_quadratic {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) : ζ^2 = -1-ζ := by
  have H : (ζ - 1) * (ζ^2 + ζ + 1) = 0 := by
    linear_combination hζ.pow_eq_one
  have h := (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  linear_combination h

theorem zeta_coordinates {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ζ.im ≠ 0 ∧ ζ.re = -1 / 2 ∧ ζ.im^2 = 3 / 4 := by
  have hr := congrArg Complex.re (zeta_quadratic hζ)
  have hi := congrArg Complex.im (zeta_quadratic hζ)
  simp [pow_two] at hr hi
  have hn : ζ.im ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg (2*ζ.re + 1)]
  have he : ζ.re = -1 / 2 := by
    have hh : ζ.im * (2*ζ.re + 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hh).resolve_left hn]
  exact ⟨hn, he, by rw [he] at hr; nlinarith⟩

theorem coordinates {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ν : ℝ) (a b c : ℤ) :
    (value ((ν:ℂ)*ζ) a b c).re = a - (b*ν+c*ν^2)/2 ∧
    (value ((ν:ℂ)*ζ) a b c).im = (b*ν-c*ν^2)*ζ.im := by
  unfold value
  rw [mul_pow, zeta_quadratic hζ]
  simp [(zeta_coordinates hζ).2.1, pow_two]
  constructor <;> ring

theorem norm_identity {ν : ℝ} {n : ℤ} {ζ : ℂ}
    (hν : ν^3 = n) (hζ : IsPrimitiveRoot ζ 3) (a b c : ℤ) :
    value ν a b c * ‖value ((ν:ℂ)*ζ) a b c‖^2 = (norm n a b c:ℝ) := by
  obtain ⟨hr, hi⟩ := coordinates hζ ν a b c
  rw [Complex.sq_norm, Complex.normSq_apply, hr, hi, ← sq ((b*ν-c*ν^2)*ζ.im),
      mul_pow, (zeta_coordinates hζ).2.2]
  unfold norm value
  push_cast
  rw [← hν]
  ring

theorem real_conjugate {ν : ℝ} {ζ : ℂ} {a b c : ℤ}
    (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hu : (value ((ν:ℂ)*ζ) a b c).im = 0) : b = 0 ∧ c = 0 := by
  rw [(coordinates hζ ν a b c).2] at hu
  have hn : ν ≠ 0 := by simpa using hi.ne_int 0
  have hh : ((b:ℝ) - c*ν)*ν = 0 := by
    linear_combination (mul_eq_zero.mp hu).resolve_right (zeta_coordinates hζ).1
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn)
  have hc : c = 0 := by
    by_contra hc
    exact (hi.intCast_mul hc).ne_int b he.symm
  exact ⟨by simpa [hc] using he,hc⟩

/-- A real conjugate of a power would make the two embeddings coincide on
that power, in contradiction with their absolute values. -/
theorem power_nonreal {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < value ν a b c) (hu : norm n a b c = 1)
    {k : ℕ} (hk : k ≠ 0) : ((value ((ν:ℂ)*ζ) a b c)^k).im ≠ 0 := by
  have hβ : ((ν:ℂ)*ζ)^3 = n := by
    rw [mul_pow, hζ.pow_eq_one, mul_one]
    exact_mod_cast hν
  have H := norm_identity hν hζ a b c
  rw [hu, Int.cast_one] at H
  have hs : ‖value ((ν:ℂ)*ζ) a b c‖ < 1 := by
    by_contra! h
    have hh := one_le_pow₀ h (n:=2)
    nlinarith
  obtain ⟨d,e,f,hr,hc⟩ := power_basis hν hβ a b c k
  intro h
  rw [hc] at h
  obtain ⟨rfl, rfl⟩ := real_conjugate hi hζ h
  have he := one_lt_pow₀ hη hk
  have hf := pow_lt_one₀ (norm_nonneg _) hs hk
  rw [hr] at he
  rw [← norm_pow, hc] at hf
  simp [value] at he hf
  linarith [le_abs_self (d:ℝ)]

theorem infinite_order {z : ℂ} (hz : ∀ k : ℕ, k ≠ 0 → (z^k).im ≠ 0) :
    addOrderOf (z.arg : Real.Angle) = 0 := by
  by_contra h
  apply hz _ h
  rw [← Complex.norm_mul_sin_arg, ← Real.Angle.sin_coe, Complex.arg_pow_coe_angle,
      addOrderOf_nsmul_eq_zero, Real.Angle.sin_zero, mul_zero]

theorem irrational_phase {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < value ν a b c) (hu : norm n a b c = 1) :
    Irrational ((value ((ν:ℂ)*ζ) a b c).arg / (2*π)) := by
  have h := infinite_order (z := value ((ν:ℂ)*ζ) a b c)
    (fun _ hk => power_nonreal hν hi hζ hη hu hk)
  exact AddCircle.denseRange_zsmul_coe_iff.mp
    (AddCircle.denseRange_zsmul_iff.mpr h)

theorem dense_phases {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < value ν a b c) (hu : norm n a b c = 1)
    (m N : ℕ) (hm : m ≠ 0) :
    DenseRange (fun k : ℕ =>
      (((value ((ν:ℂ)*ζ) a b c)^(m*k+N)).arg : Real.Angle)) := by
  let z := value ((ν:ℂ)*ζ) a b c
  have h : addOrderOf ((z^m).arg : Real.Angle) = 0 := by
    apply infinite_order
    intro k hk
    rw [← pow_mul]
    exact power_nonreal hν hi hζ hη hu (mul_ne_zero hm hk)
  have hd : DenseRange (fun k : ℕ => k • ((z^m).arg : Real.Angle)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr h)
  let f := Homeomorph.addRight (N • (z.arg : Real.Angle))
  have hs := f.surjective.denseRange.comp hd f.continuous
  change DenseRange (fun k : ℕ => ((z ^ (m*k+N)).arg : Real.Angle))
  change DenseRange (fun k : ℕ => k • ((z^m).arg : Real.Angle) + N • (z.arg : Real.Angle)) at hs
  simpa only [Complex.arg_pow_coe_angle, add_smul, ← mul_smul, mul_comm m] using hs

end Gauss.Phase
