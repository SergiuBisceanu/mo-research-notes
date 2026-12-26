import Mathlib

/-!
# The integral basis of the pure cubic field of radicand 2

The discriminant of the rational power basis bounds the denominators of an
algebraic integer. We remove their 2-part using the original polynomial
and their 3-part using its translate by 1. Both are Eisenstein.
-/

open Algebra Polynomial NumberField
open scoped NumberField

noncomputable section
namespace Gauss.Cubic

def cubic : ℤ[X] := X ^ 3 - C 2

def poly : ℚ[X] := X ^ 3 - C 2

theorem cubic_monic : cubic.Monic := monic_X_pow_sub_C 2 (by decide)

theorem poly_monic : poly.Monic := monic_X_pow_sub_C 2 (by decide)

theorem cubic_degree : cubic.natDegree = 3 := natDegree_X_pow_sub_C

theorem poly_degree : poly.natDegree = 3 := natDegree_X_pow_sub_C

theorem cubic_map : cubic.map (algebraMap ℤ ℚ) = poly := by
  rw [cubic, poly, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat]

private theorem two_prime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).2 Int.prime_two

private theorem three_prime : (Ideal.span {(3 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).2 Int.prime_three

theorem cubic_eisenstein : cubic.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  refine cubic_monic.isEisensteinAt_of_mem_of_notMem two_prime.ne_top ?_ ?_
  · intro i hi
    rw [cubic_degree] at hi
    interval_cases i <;>
      norm_num [Ideal.mem_span_singleton, cubic, coeff_sub, coeff_X_pow, coeff_C]
  · norm_num [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      cubic, coeff_sub, coeff_X_pow, coeff_C]

theorem cubic_irred : Irreducible cubic :=
  cubic_eisenstein.irreducible two_prime cubic_monic.isPrimitive (by rw [cubic_degree]; decide)

instance poly_irred : Fact (Irreducible poly) := by
  constructor
  rw [← cubic_map]
  exact (cubic_monic.irreducible_iff_irreducible_map_fraction_map).mp cubic_irred

def shifted : ℤ[X] := cubic.comp (X - C 1)

theorem shifted_eisenstein : shifted.IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  have hm : shifted.Monic := cubic_monic.comp (monic_X_sub_C 1) (by rw [natDegree_X_sub_C]; decide)
  have he : shifted = X ^ 3 - C 3 * X ^ 2 + C 3 * X - C 3 := by
    norm_num [shifted, cubic]
    ring
  refine hm.isEisensteinAt_of_mem_of_notMem three_prime.ne_top ?_ ?_
  · intro i hi
    rw [shifted, natDegree_comp, cubic_degree, natDegree_X_sub_C, mul_one] at hi
    interval_cases i <;>
      norm_num [Ideal.mem_span_singleton, he, coeff_add, coeff_sub, coeff_X_pow, coeff_X,
        coeff_C_mul, coeff_C]
  · norm_num [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      he, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C]

abbrev K : Type := AdjoinRoot poly

def root : K := AdjoinRoot.root poly

def rationalBasis : PowerBasis ℚ K := AdjoinRoot.powerBasis poly_monic.ne_zero

theorem rationalBasis_gen : rationalBasis.gen = root := rfl

theorem minpoly_root_rat : minpoly ℚ root = poly :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic poly_monic

theorem rationalBasis_dim : rationalBasis.dim = 3 := by
  rw [← rationalBasis.natDegree_minpoly, rationalBasis_gen, minpoly_root_rat, poly_degree]

theorem finrank : Module.finrank ℚ K = 3 :=
  rationalBasis.finrank.trans rationalBasis_dim

theorem root_cube : root ^ 3 = 2 := by
  have h := minpoly.aeval ℚ root
  rw [minpoly_root_rat] at h
  simpa [poly, sub_eq_zero] using h

theorem root_integral : IsIntegral ℤ root :=
  ⟨cubic, cubic_monic, by simp [cubic, root_cube]⟩

def a : 𝓞 K := ⟨root, root_integral⟩

theorem a_cube : a ^ 3 = 2 := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K (a ^ 3) = algebraMap (𝓞 K) K 2
  rw [map_pow, map_ofNat]
  exact root_cube

theorem minpoly_root : minpoly ℤ root = cubic := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ root_integral, minpoly_root_rat, cubic_map]

theorem minpoly_a : minpoly ℤ a = cubic := by
  rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) RingOfIntegers.coe_injective a]
  exact minpoly_root

theorem minpoly_shifted : minpoly ℤ (root + 1) = shifted := by
  have hi : IsIntegral ℤ (root + 1) := root_integral.add isIntegral_one
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, shifted, map_comp, cubic_map]
  simpa [minpoly_root_rat] using minpoly.add_algebraMap root (1 : ℚ)

theorem adjoin_shifted (R : Type) [CommRing R] [Algebra R K] :
    Algebra.adjoin R ({root + 1} : Set K) = Algebra.adjoin R ({root} : Set K) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr (Subalgebra.add_mem _
      (self_mem_adjoin_singleton R root) (Subalgebra.one_mem _))
  · apply Algebra.adjoin_le
    have hh := Subalgebra.sub_mem _ (self_mem_adjoin_singleton R (root + 1))
      (Subalgebra.one_mem _)
    rw [add_sub_cancel_right] at hh
    exact Set.singleton_subset_iff.mpr hh

def shiftedBasis : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop ((show IsIntegral ℚ root from rationalBasis.isIntegral_gen).add
    isIntegral_one) ((adjoin_shifted ℚ).trans rationalBasis.adjoin_gen_eq_top)

theorem shiftedBasis_gen : shiftedBasis.gen = root + 1 := rfl

theorem norm_root : Algebra.norm ℚ root = 2 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly rationalBasis
  rw [rationalBasis_gen, rationalBasis_dim, minpoly_root_rat] at h
  norm_num [poly, coeff_sub, coeff_X_pow, coeff_C] at h
  exact h

theorem discr_rational : Algebra.discr ℚ rationalBasis.basis = -108 := by
  rw [Algebra.discr_powerBasis_eq_norm, finrank, rationalBasis_gen, minpoly_root_rat]
  have h : aeval root (derivative poly) = algebraMap ℚ K 3 * root ^ 2 := by
    norm_num [poly, derivative_X_pow]
  rw [h, map_mul, map_pow, Algebra.norm_algebraMap, finrank, norm_root]
  norm_num


/-- The order generated by the cube root is maximal at both possible index primes. -/
theorem mem_order {x : K} (hx : IsIntegral ℤ x) :
    x ∈ Algebra.adjoin ℤ ({root} : Set K) := by
  have hd := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := rationalBasis) root_integral hx
  rw [discr_rational, rationalBasis_gen] at hd
  have hm : (2 : ℤ) ^ 2 • ((3 : ℤ) ^ 3 • x) ∈ Algebra.adjoin ℤ ({root} : Set K) := by
    have hc : (2 : ℤ) ^ 2 • ((3 : ℤ) ^ 3 • x) = -((-108 : ℚ) • x) := by
      rw [← mul_smul, zsmul_eq_mul, Algebra.smul_def]
      norm_num
    rw [hc]
    exact Subalgebra.neg_mem _ hd
  have h2 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (B := rationalBasis) (n := 2) Int.prime_two root_integral (hx.smul ((3 : ℤ) ^ 3))
    hm (by rw [rationalBasis_gen, minpoly_root]; exact cubic_eisenstein)
  rw [rationalBasis_gen, ← adjoin_shifted ℤ] at h2
  rw [← adjoin_shifted ℤ]
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (B := shiftedBasis) (n := 3) Int.prime_three (root_integral.add isIntegral_one)
    hx h2 (by rw [shiftedBasis_gen, minpoly_shifted]; exact shifted_eisenstein)

theorem adjoin_a : Algebra.adjoin ℤ ({a} : Set (𝓞 K)) = ⊤ := by
  apply top_unique
  intro x _
  have hx := mem_order (x := (x : K)) x.property
  rw [adjoin_singleton_eq_range_aeval] at hx ⊢
  obtain ⟨p,hp⟩ := hx
  refine ⟨p, RingOfIntegers.coe_injective ?_⟩
  change algebraMap (𝓞 K) K (aeval a p) = _
  rw [← aeval_algebraMap_apply]
  exact hp

/-- An integral power basis of the full ring of integers. -/
def basis : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (RingOfIntegers.isIntegral a) adjoin_a

theorem basis_gen : basis.gen = a := PowerBasis.ofAdjoinEqTop'_gen _ _

theorem basis_dim : basis.dim = 3 := by
  rw [← basis.finrank, RingOfIntegers.rank, finrank]

/-- Comparison with the integral basis, after extending scalars to ℚ. -/
theorem disc : NumberField.discr K = -108 := by
  apply Int.cast_injective (α := ℚ)
  rw [← NumberField.discr_eq_discr K basis.basis]
  change algebraMap ℤ ℚ (Algebra.discr ℤ basis.basis) = ((-108 : ℤ) : ℚ)
  rw [← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  have h : ((-108 : ℤ) : ℚ) = -108 := by norm_num
  rw [h, ← discr_rational, ← Algebra.discr_reindex ℚ rationalBasis.basis
    (finCongr (rationalBasis_dim.trans basis_dim.symm))]
  congr 1
  funext i
  rw [Module.Basis.localizationLocalization_apply, PowerBasis.basis_eq_pow, basis_gen,
    map_pow, Function.comp_apply, PowerBasis.basis_eq_pow, rationalBasis_gen]
  rfl

end Gauss.Cubic
