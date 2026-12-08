import MOResearchNotes.SixProductsDirichlet
import MOResearchNotes.SixProductsLocalFactor

/-! Comparing the two norm-root series coefficient by coefficient. -/
namespace MOResearchNotes.SixProducts.Dirichlet

open ArithmeticFunction
open Euler (rho)

private theorem unramified_ram {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (a k : ℕ) (c : ℤ)
    (f : ArithmeticFunction ℤ) : (ram a c * f) (p^k) = f (p^k) := by
  have hn : ¬ 3^(a+1) ∣ p^k := by
    intro h
    have d := Nat.prime_three.dvd_of_dvd_pow ((dvd_pow_self 3 (Nat.succ_ne_zero a)).trans h)
    exact hp3 (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp |>.mp d).symm
  simp [ram_convolution _ _ _ (pow_ne_zero _ hp.ne_zero),hn]

private theorem at_three {m : ℕ} (hm : ¬3 ∣ m) (k : ℕ) :
    (divisorPoly m * roots 1) (3^k) = if k=0 then 1 else 0 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [divisor_convolution_prime Nat.prime_three hm0, Nat.factorization_eq_zero_of_not_dvd hm]
  simp only [Nat.min_zero,zero_add,Finset.sum_range_one,pow_zero,one_mul,Nat.sub_zero]
  have h := Euler.rho_ramified_value 0 1 k (by decide)
  rw [roots_apply _ (by positivity)]
  cases k with
  | zero => simp
  | succ k => simpa [chi3] using h

/-- Cross-multiplication removes all infinite Euler factors, including the
common factor from scalar multiples of primitive vectors. -/
theorem root_comparison (v m : ℕ) (hm : ¬3 ∣ m) :
    ram 0 3 * roots (3^v*m) =
    ram v (chi3 m * (3 : ℤ)^(v+1)) * (divisorPoly m * roots 1) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hn : 3^v*m ≠ 0 := mul_ne_zero (by positivity) hm0
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((ram_mult _ _).mul (roots_mult _)) _
    ((ram_mult _ _).mul ((divisorPoly_mult _).mul (roots_mult _)))).mpr
  intro p k hp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h3 : p=3
  · subst p
    cases k with
    | zero => simp [((ram_mult _ _).mul (roots_mult _)).1,
        ((ram_mult _ _).mul ((divisorPoly_mult _).mul (roots_mult _))).1]
    | succ k =>
      rw [ram_convolution _ _ _ (by positivity),ram_convolution _ _ _ (by positivity),at_three hm]
      have h : (3:ℕ)^(0+1) ∣ 3^(k+1) := pow_dvd_pow 3 (by omega)
      rw [if_pos h, Nat.pow_div (by omega : 0+1 ≤ k+1) (by decide : 0 < 3)]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,roots_apply _ (pow_ne_zero _ (by decide : 3 ≠ 0)),
        Nat.succ_ne_zero,if_false]
      rw [Euler.rho_ramified_difference v m k hm]
      by_cases hv : v ≤ k
      · rw [if_pos (pow_dvd_pow 3 (by omega : v+1 ≤ k+1)),Nat.pow_div (by omega : v+1 ≤ k+1) (by decide),
          at_three hm]
        by_cases he : k=v
        · simp [he]
        · simp [he,show k-v≠0 by omega]
      · have hd : ¬ (3:ℕ)^(v+1) ∣ 3^(k+1) := by rw [Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)]; omega
        simp [hd,show k≠v by omega]
  · have hnot : ¬ p ∣ 3^v := fun h =>
      h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    have hval : (3^v*m).factorization p = m.factorization p := by
      rw [Nat.factorization_mul (by positivity : 3^v ≠ 0) hm0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot,zero_add]
    rw [unramified_ram hp h3, unramified_ram hp h3, divisor_convolution_prime hp hm0,
      roots_apply _ (pow_ne_zero _ hp.ne_zero),Euler.rho_unramified_local h3 _ _ hn,hval]
    apply Finset.sum_congr rfl
    intro _ _
    rw [roots_apply _ (pow_ne_zero _ hp.ne_zero)]

end MOResearchNotes.SixProducts.Dirichlet
