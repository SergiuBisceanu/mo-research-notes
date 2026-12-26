import Gauss.EisensteinFactors
import Gauss.CubicLocal
import Gauss.EisensteinSeries

/-!
# Reciprocal Euler factors of the cubic ideal character

The primes above 2 and 3 lie outside the support of the character.
An inert prime contributes a single term of norm p². A split prime
contributes a conjugate pair whose sum is determined by Gauss's criterion.
-/

namespace Gauss.Cubic.Eisenstein

open NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]

private theorem above_factor (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 F)) :
    P ∈ above F p ↔ P ∈ normalizedFactors (span {(p : 𝓞 F)}) := by
  letI := Int.ideal_span_isMaximal_of_prime p
  change P ∈ (↑(above F p) : Set (Ideal (𝓞 F))) ↔ _
  rw [above_coe, Ideal.mem_primesOver_iff_mem_normalizedFactors _
    (by simp [NeZero.ne p]), map_span, Set.image_singleton, map_natCast]

private theorem above_single (p : ℕ) [Fact p.Prime] (h : (span {(p : 𝓞 F)}).IsPrime) :
    above F p = {span {(p : 𝓞 F)}} := by
  have hp := Ideal.prime_of_isPrime (by simp [NeZero.ne p]) h
  ext P
  rw [above_factor, normalizedFactors_irreducible hp.irreducible,
    normalize_eq, Multiset.mem_singleton, Finset.mem_singleton]

private theorem above_pair (p : ℕ) [Fact p.Prime] {I J : Ideal (𝓞 F)}
    (hi : I.IsPrime) (hj : J.IsPrime) (he : I * J = span {(p : 𝓞 F)}) :
    above F p = {I, J} := by
  have h : I * J ≠ 0 := by rw [he, Ideal.zero_eq_bot]; simp [NeZero.ne p]
  have hi' := Ideal.prime_of_isPrime (show I ≠ ⊥ from left_ne_zero_of_mul h) hi
  have hj' := Ideal.prime_of_isPrime (show J ≠ ⊥ from right_ne_zero_of_mul h) hj
  ext P
  rw [above_factor, ← he, normalizedFactors_mul hi'.ne_zero hj'.ne_zero,
    normalizedFactors_irreducible hi'.irreducible,
    normalizedFactors_irreducible hj'.irreducible, normalize_eq, normalize_eq]
  simp

private theorem above_six (p : ℕ) [Fact p.Prime] (hd : p ∣ 6)
    (P : Ideal (𝓞 F)) (hP : P ∈ above F p) : ¬ IsCoprime P (span {(6 : 𝓞 F)}) := by
  rw [above_factor, Ideal.mem_normalizedFactors_iff (by simp [NeZero.ne p])] at hP
  have hd' : span {(p : 𝓞 F)} ∣ span {(6 : 𝓞 F)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 F) hd
  intro hc
  exact hP.1.ne_top (Ideal.isUnit_iff.mp
    (hc.isUnit_of_dvd (dvd_trans (Ideal.dvd_iff_le.mpr hP.2) hd')))

private theorem pair_polynomial {x y : ℂ} {b : ℤ} (hm : x * y = 1)
    (ha : x + y = if (3 : ℤ) ∣ b then 2 else -1) (t : ℝ) :
    (1 - x * t) * (1 - y * t) =
      ((if (3 : ℤ) ∣ b then (1 - t)^2 else 1 + t + t^2 : ℝ) : ℂ) := by
  have he : (1 - x * t) * (1 - y * t) =
      1 - (x+y)*t + (x*y)*(t : ℂ)^2 := by ring
  rw [he, hm, ha]
  by_cases h : (3 : ℤ) ∣ b <;> simp [h]
  ring

variable [IsCyclotomicExtension {3} ℚ F] {ω : F} (hw : IsPrimitiveRoot ω 3)

/-- The Euler polynomial of the character is the same local factor that
appears in the quotient of the cubic and rational Dedekind zeta functions. -/
theorem local_character {z : ℂ} (hz : IsPrimitiveRoot z 3) (p : ℕ) [hp : Fact p.Prime] (s : ℝ) :
    (∏ P ∈ above F p, (1 - χ hw hz P * (((absNorm P : ℝ) ^ (-s) : ℝ) : ℂ))) =
      (localL p ((p : ℝ) ^ (-s)) : ℂ) := by
  rw [localL]
  by_cases h : p = 2 ∨ p = 3
  · rw [if_pos h, Complex.ofReal_one]
    have hd : p ∣ 6 := by rcases h with rfl | rfl <;> decide
    apply Finset.prod_eq_one
    intro P hP
    have hc : χ hw hz P = 0 := of_not_not (mt (χ_support hw hz P).mp (above_six p hd P hP))
    rw [hc, zero_mul, sub_zero]
  have h3 : 3 < p := by have := hp.out.two_le; omega
  rw [if_neg h]
  by_cases hi : p % 3 = 2
  · obtain ⟨hP, hn⟩ := inert_prime hw hp.out h3 hi
    have he : toIdeal hw ((p : ℤ),0) = span {(p : 𝓞 F)} := by simp [toIdeal, element]
    have hc : χ hw hz (span {(p : 𝓞 F)}) = 1 := by
      rw [← he, χ_toIdeal, weight_p hz h3]
    rw [if_pos hi, above_single p hP, Finset.prod_singleton, hc, one_mul, hn,
      Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity), Complex.ofReal_sub, Complex.ofReal_one]
  rw [if_neg hi]
  have hmod : p % 3 = 1 := by
    have ht : ¬ 3 ∣ p := by rw [Nat.dvd_prime hp.out]; omega
    omega
  obtain ⟨u,v,hn,hc⟩ := split_rep p h3 hmod
  have hx : sqN (u,v) = p := hn
  obtain ⟨hI,hJ,h₁,h₂,hne,he⟩ := split_primes hw hp.out h3 hx
  obtain ⟨hm,ha⟩ := weight_pair hz h3 hx
  rw [above_pair p hI hJ he, Finset.prod_pair hne, χ_toIdeal, χ_toIdeal, h₁, h₂]
  simp only [hc]
  exact pair_polynomial hm ha _

end Gauss.Cubic.Eisenstein
