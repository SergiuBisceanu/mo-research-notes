import Gauss.Jacobi
import Gauss.Reciprocal

/-!
The symmetric row sum in the complex plane. The sum over each horizontal row
converges absolutely. The outer sum is the limit of finite symmetric intervals.
At the origin Lean's convention for division by zero gives the omitted term
value zero, independently of the choice of the primitive root.
-/

open Filter Topology Finset Real
noncomputable section
namespace Gauss.Products

def alpha : ℝ := (2 : ℝ)^(1/3 : ℝ)
def zeta : ℂ := Complex.exp (2*π*Complex.I/3)
def nome : ℝ := exp (-2*π/√3)
def result : ℝ := 2*π/(3*√3) * log ((1+alpha+alpha^2) / (3 : ℝ)^(1/4 : ℝ))

theorem alpha_cube : alpha ^ 3 = 2 := by
  simpa [alpha] using Real.rpow_inv_natCast_pow (x := 2) (n := 3) (by norm_num) (by decide)

theorem zeta_primitive : IsPrimitiveRoot zeta 3 := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem nome_pos : 0 < nome := Real.exp_pos _

private theorem nome_lt : nome < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (by positivity))

private theorem norm_nome : ‖(nome : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos nome_pos]
  exact nome_lt

theorem nome_reciprocal : Reciprocal nome :=
  reciprocal rfl (jacobi norm_nome) (jacobi (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) norm_nome (by decide)))

private theorem hypotheses :
    Jacobi nome ∧ Jacobi (zeta*nome) ∧ Jacobi (zeta^2*nome) ∧ Jacobi ((nome : ℂ)^9) := by
  have h := zeta_primitive.norm'_eq_one (by decide)
  refine ⟨jacobi norm_nome, jacobi ?_, jacobi ?_, jacobi ?_⟩
  · rw [norm_mul, h, one_mul]; exact norm_nome
  · rw [norm_mul, norm_pow, h, one_pow, one_mul]; exact norm_nome
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) norm_nome (by decide)

/-- Identification of the product with the small unit. -/
theorem product_unit : x nome = alpha - 1 := by
  obtain ⟨h,h₁,h₂,h₉⟩ := hypotheses
  have he := cubic nome_pos nome_lt zeta_primitive h h₁ h₂ h₉ nome_reciprocal
  have ha : 1 + x nome = alpha :=
    (show Odd 3 by decide).strictMono_pow.injective (he.trans alpha_cube.symm)
  linarith

theorem paired_limit : Tendsto lattice atTop (𝓝 result) := by
  obtain ⟨h,h₁,h₂,h₉⟩ := hypotheses
  exact lattice_value rfl alpha_cube zeta_primitive h h₁ h₂ h₉ nome_reciprocal

def summand (z : ℂ) (r m : ℤ) := z^r / ((m : ℂ)^2 + 3*(r : ℂ)^2)

private def kernel (r m : ℤ) : ℝ := 1 / ((m : ℝ)^2 + 3*(r : ℝ)^2)

private theorem summand_eq (z : ℂ) (r m : ℤ) : summand z r m = z^r * (kernel r m : ℂ) := by
  unfold summand kernel
  push_cast
  ring

theorem row_summable (z : ℂ) (r : ℤ) : Summable (summand z r) := by
  have hk : Summable (kernel r) := by
    unfold kernel
    simpa [mul_pow, Real.sq_sqrt] using line_summable (√3 * r)
  apply (Complex.summable_ofReal.mpr hk).mul_left (z^r) |>.congr
  exact fun m ↦ (summand_eq _ _ _).symm

def complexRows (z : ℂ) (N : ℕ) :=
  ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), ∑' m : ℤ, summand z r m

private theorem row_value (z : ℂ) (r : ℤ) :
    ∑' m, summand z r m = z^r * ↑(∑' m, kernel r m) := by
  simp_rw [summand_eq, tsum_mul_left, Complex.ofReal_tsum]

private theorem paired (z : ℂ) (hz : IsPrimitiveRoot z 3) (N : ℕ) :
    (∑' m, summand z (↑(N+1 : ℕ)) m) + (∑' m, summand z (-↑(N+1 : ℕ)) m) =
      ↑(2 * wt (N+1) * ∑' m : ℤ, 1 / ((m : ℝ)^2 + 3 * ((N : ℝ) + 1)^2) : ℝ) := by
  rw [row_value, row_value, zpow_natCast]
  have hK : kernel (-↑(N+1 : ℕ)) = kernel (↑(N+1 : ℕ)) := by
    funext m
    simp [kernel]
    ring
  rw [hK, ← add_mul, pair_weight hz, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  unfold kernel
  push_cast
  rfl

theorem symmetric_rows {z : ℂ} (hz : IsPrimitiveRoot z 3) (N : ℕ) :
    complexRows z N = ↑(lattice N) := by
  unfold complexRows lattice
  induction N with
  | zero =>
    simp [row_value, kernel]
  | succ N ih =>
    have hI : Icc (-↑(N+1 : ℕ) : ℤ) ↑(N+1 : ℕ) =
        insert (↑(N+1 : ℕ)) (insert (-↑(N+1 : ℕ)) (Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, ← add_assoc, paired z hz,
      sum_range_succ, ← add_assoc, ← Complex.ofReal_add]
    rw [add_comm]

/-- The symmetric lattice sum for either primitive cube root of unity. -/
theorem symmetric_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (complexRows z) atTop (𝓝 (result : ℂ)) :=
  Tendsto.congr (fun n ↦ (symmetric_rows hz n).symm)
    ((Complex.continuous_ofReal.tendsto _).comp paired_limit)

/-- Gauss's series, with the positive-angle primitive cube root. -/
theorem gauss : Tendsto (complexRows zeta) atTop (𝓝 (result : ℂ)) :=
  symmetric_limit zeta_primitive

end Gauss.Products
