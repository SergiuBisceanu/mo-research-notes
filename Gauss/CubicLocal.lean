import Gauss.CubicClass
import Gauss.EulerFactors

/-!
# Reciprocal Euler factors of the pure cubic field

Kummer–Dedekind identifies the primes over p with the distinct monic
irreducible factors of X³ − 2 in characteristic p.  For p greater than
three the possible degree partitions are 3, 1 + 2 and 1 + 1 + 1.
The ramified primes are treated by direct principal ideal arithmetic.
-/

open NumberField Ideal Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace Gauss.Cubic

noncomputable section

variable (K : Type) [Field K] [NumberField K]
variable (a : 𝓞 K) (ha : a ^ 3 = 2)
variable (b : PowerBasis ℤ (𝓞 K)) (hg : b.gen = a) (hd : b.dim = 3)

include ha hg hd in
theorem cubic_minpoly : minpoly ℤ a = X ^ 3 - C (2 : ℤ) := by
  have hm : (X ^ 3 - C (2 : ℤ)).Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval a (X ^ 3 - C (2 : ℤ)) = 0 := by
    rw [map_sub, aeval_X_pow, aeval_C, map_ofNat, ha, sub_self]
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic a.isIntegral) hm
    (minpoly.isIntegrallyClosed_dvd a.isIntegral he) ?_).symm
  rw [← hg, b.natDegree_minpoly, hd, natDegree_X_pow_sub_C]

omit [NumberField K] in
include hg in
theorem cubic_exponent : RingOfIntegers.exponent a = 1 := by
  rw [← hg, RingOfIntegers.exponent_eq_one_iff]
  exact b.adjoin_gen_eq_top

attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem above_coe (p : ℕ) [Fact p.Prime] :
    (↑(above K p) : Set (Ideal (𝓞 K))) = primesOver (span {(p : ℤ)}) (𝓞 K) :=
  coe_primesOverFinset (by simp [NeZero.ne p]) _

include hd in
theorem above_of_cube (p : ℕ) [hp : Fact p.Prime] (x : 𝓞 K)
    (h : span {x} ^ 3 = span {(p : 𝓞 K)}) : above K p = {span {x}} := by
  apply Finset.coe_injective
  rw [above_coe, Finset.coe_singleton]
  ext P
  change (P.IsPrime ∧ P.LiesOver (span {(p : ℤ)})) ↔ P = span {x}
  constructor
  · rintro ⟨hP, hPp⟩
    apply eq_of_cube K b hd x p hp.out h P hP
    have hm := (mem_of_liesOver P (span {(p : ℤ)}) p).mp (mem_span_singleton_self _)
    rwa [map_natCast] at hm
  · rintro rfl
    refine ⟨prime_of_cube K b hd x p hp.out h, (liesOver_iff _ _).mpr ?_⟩
    have hn := norm_of_cube K b hd x p h
    have hspan := span_singleton_absNorm (I := span {x}) (hn.symm ▸ hp.out)
    rw [hn] at hspan
    exact hspan

include ha hd in
theorem above_two : above K 2 = {span {a}} :=
  above_of_cube K b hd 2 a (by simpa using factor_two K a ha)

include ha hd in
theorem above_three : above K 3 = {span {a + 1}} :=
  above_of_cube K b hd 3 (a + 1) (by simpa using factor_three K a ha)

private def degreeProduct {F : Type} [Field F] [DecidableEq F] (f : F[X]) (z : ℝ) : ℝ :=
  ∏ Q ∈ (normalizedFactors f).toFinset, (1 - z ^ Q.natDegree)

include ha hg hd in
private theorem localK_product (p : ℕ) [hp : Fact p.Prime] (s : ℝ) :
    localK K p s = degreeProduct (X ^ 3 - C (2 : ZMod p)) ((p : ℝ) ^ (-s)) := by
  have hn : ¬ p ∣ RingOfIntegers.exponent a := by
    rw [cubic_exponent K a b hg]
    exact hp.out.not_dvd_one
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hn
  let e' : ↥(RingOfIntegers.monicFactorsMod a p) ≃ ↥(above K p) :=
    e.symm.trans (Equiv.setCongr (above_coe K p).symm)
  have hred : (X ^ 3 - C (2 : ZMod p)) = (minpoly ℤ a).map (Int.castRingHom (ZMod p)) := by
    rw [cubic_minpoly K a ha b hg hd, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_ofNat (Int.castRingHom (ZMod p))]
  rw [hred]
  unfold localK degreeProduct
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (normalizedFactors _).toFinset]
  symm
  refine Fintype.prod_equiv e' _ _ ?_
  rintro ⟨Q, hQ⟩
  let P := (e.symm ⟨Q, hQ⟩ : Ideal (𝓞 K))
  have hP : P.LiesOver (span {(p : ℤ)}) := (e.symm ⟨Q, hQ⟩).prop.2
  have hdeg : inertiaDeg (span {(p : ℤ)}) P = Q.natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hn hQ
  change 1 - ((p : ℝ) ^ (-s)) ^ Q.natDegree = 1 - (absNorm P : ℝ) ^ (-s)
  rw [absNorm_eq_pow_inertiaDeg P (Nat.prime_iff_prime_int.mp hp.out),
    Int.natAbs_natCast, hdeg, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm, Real.rpow_mul_natCast (by positivity)]

section Splitting
variable {F : Type} [Field F] [DecidableEq F]

private theorem noRoot (h : ¬∃ x : F, x^3 = 2) (z : ℝ) :
    degreeProduct (X ^ 3 - C (2 : F)) z = 1 - z ^ 3 := by
  have hm : (X ^ 3 - C (2 : F)).Monic := monic_X_pow_sub_C _ (by decide)
  have hi : Irreducible (X ^ 3 - C (2 : F)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    · intro x hx
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
      exact h ⟨x, hx⟩
  rw [degreeProduct, normalizedFactors_irreducible hi, hm.normalize_eq_self,
    Multiset.toFinset_singleton, Finset.prod_singleton, natDegree_X_pow_sub_C]

private theorem oneRoot (r : F) (hr : r ^ 3 = 2) (hr0 : r ≠ 0) (h3 : (3 : F) ≠ 0)
    (hu : ∀ x : F, x ^ 3 = 2 → x = r) (z : ℝ) :
    degreeProduct (X ^ 3 - C (2 : F)) z = (1 - z) * (1 - z ^ 2) := by
  let q : F[X] := X ^ 2 + (C r * X + C (r ^ 2))
  have hm : q.Monic := by
    apply monic_X_pow_add
    simpa [-map_pow] using (degree_linear_lt (a := r) (b := r ^ 2))
  have hdq : q.natDegree = 2 := by
    simpa [q, add_assoc, -map_pow] using
      (natDegree_quadratic (a := (1 : F)) (b := r) (c := r ^ 2) one_ne_zero)
  have hi : Irreducible q := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdq]
      decide
    · intro x hx
      have he : x ^ 2 + (r * x + r ^ 2) = 0 := by
        simpa only [q, IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hx
      have hc : x ^ 3 = 2 := by
        rw [← hr]
        linear_combination (x - r) * he
      rw [hu x hc] at he
      apply mul_ne_zero h3 (pow_ne_zero 2 hr0)
      linear_combination he
  have hf : X ^ 3 - C (2 : F) = (X - C r) * q := by
    rw [← hr, map_pow]
    unfold q
    rw [map_pow]
    ring
  have hne : X - C r ∉ ({q} : Finset F[X]) := by
    rw [Finset.mem_singleton]
    intro he
    have := congrArg Polynomial.natDegree he
    rw [natDegree_X_sub_C, hdq] at this
    contradiction
  rw [degreeProduct, hf, normalizedFactors_mul (monic_X_sub_C r).ne_zero hm.ne_zero,
    normalizedFactors_irreducible (irreducible_X_sub_C r), normalizedFactors_irreducible hi,
    (monic_X_sub_C r).normalize_eq_self, hm.normalize_eq_self, Multiset.toFinset_add,
    Multiset.toFinset_singleton, Multiset.toFinset_singleton, Finset.singleton_union,
    Finset.prod_insert hne, Finset.prod_singleton, natDegree_X_sub_C, hdq, pow_one]

private theorem threeLinear (r s t : F) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (z : ℝ) :
    degreeProduct ((X - C r) * ((X - C s) * (X - C t))) z = (1 - z) ^ 3 := by
  have inj : Function.Injective (fun x : F => X - C x) :=
    fun _ _ h => C_injective (sub_right_inj.mp h)
  have hrs' : X - C r ≠ X - C s := inj.ne hrs
  have hrt' : X - C r ≠ X - C t := inj.ne hrt
  have hst' : X - C s ≠ X - C t := inj.ne hst
  have hr := (monic_X_sub_C r).ne_zero
  have hs := (monic_X_sub_C s).ne_zero
  have ht := (monic_X_sub_C t).ne_zero
  rw [degreeProduct, normalizedFactors_mul hr (mul_ne_zero hs ht), normalizedFactors_mul hs ht,
    normalizedFactors_irreducible (irreducible_X_sub_C r),
    normalizedFactors_irreducible (irreducible_X_sub_C s),
    normalizedFactors_irreducible (irreducible_X_sub_C t),
    (monic_X_sub_C r).normalize_eq_self, (monic_X_sub_C s).normalize_eq_self,
    (monic_X_sub_C t).normalize_eq_self]
  simp only [Multiset.toFinset_add, Multiset.toFinset_singleton, Finset.singleton_union]
  rw [Finset.prod_insert (by simp [hrs', hrt']), Finset.prod_insert (by simp [hst']),
    Finset.prod_singleton, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  ring

private theorem threeRoots (r ζ : F) (hr : r ^ 3 = 2) (hr0 : r ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) (z : ℝ) :
    degreeProduct (X ^ 3 - C (2 : F)) z = (1 - z) ^ 3 := by
  have hsum : (1 : F) + ζ + ζ ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
  have hc : 1 + C ζ + C ζ ^ 2 = 0 := by
    simpa only [map_add, map_one, map_pow, map_zero] using congrArg (C : F →+* F[X]) hsum
  have hc3 : C ζ ^ 3 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hf : X ^ 3 - C (2 : F) =
      (X - C r) * ((X - C (ζ * r)) * (X - C (ζ ^ 2 * r))) := by
    rw [← hr, map_pow, map_mul, map_mul, map_pow]
    linear_combination (C r * X ^ 2 - C r ^ 2 * X) * hc + (C r ^ 3 - C r ^ 2 * X) * hc3
  have hinj : Set.InjOn (fun i : ℕ => ζ ^ i * r) (Set.Iio 3) :=
    fun _ hi _ hj h => hζ.pow_inj hi hj (mul_right_cancel₀ hr0 h)
  rw [hf]
  apply threeLinear
  · simpa using hinj.ne (x := 0) (y := 1) (by decide) (by decide) (by decide)
  · simpa using hinj.ne (x := 0) (y := 2) (by decide) (by decide) (by decide)
  · simpa using hinj.ne (x := 1) (y := 2) (by decide) (by decide) (by decide)

end Splitting

private theorem unique_cube {p : ℕ} [hp : Fact p.Prime] (h : p % 3 = 2) :
    ∃! x : ZMod p, x ^ 3 = 2 := by
  let d := 2 * (p / 3) + 1
  have hd : 3 * d = p + (p - 1) := by unfold d; omega
  have hinv (x : ZMod p) : (x ^ 3) ^ d = x := by
    rw [← pow_mul, hd, pow_add, ZMod.pow_card, ← pow_succ',
      Nat.sub_add_cancel hp.out.pos, ZMod.pow_card]
  refine ⟨2 ^ d, ?_, ?_⟩
  · change ((2 : ZMod p) ^ d) ^ 3 = 2
    rw [← pow_mul, mul_comm, pow_mul, hinv]
  · intro x hx
    rw [← hx, hinv]

private theorem primitive_cube {p : ℕ} [hp : Fact p.Prime] (hlt : 3 < p) (h : p % 3 ≠ 2) :
    ∃ ζ : ZMod p, IsPrimitiveRoot ζ 3 := by
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    have hn : ¬3 ∣ p := by
      intro hd
      have := hp.out.eq_one_or_self_of_dvd _ hd
      omega
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  exact ⟨↑u, IsPrimitiveRoot.coe_units_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)⟩

private theorem unramifiedProduct (p : ℕ) [hp : Fact p.Prime] (h : ¬(p = 2 ∨ p = 3))
    (z : ℝ) :
    degreeProduct (X ^ 3 - C (2 : ZMod p)) z = (1 - z) * localL p z := by
  have hlt : 3 < p := by have := hp.out.two_le; omega
  have hn (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hlt)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) hlt
  have hr0 (r : ZMod p) (hr : r ^ 3 = 2) : r ≠ 0 := by
    intro he
    apply h2
    rw [← hr, he, zero_pow (by decide)]
  rw [localL, if_neg h]
  by_cases hm : p % 3 = 2
  · obtain ⟨r, hr, hu⟩ := unique_cube hm
    rw [if_pos hm]
    exact oneRoot r hr (hr0 r hr) h3 hu z
  rw [if_neg hm]
  by_cases he : ∃ x : ZMod p, x ^ 3 = 2
  · rw [if_pos he]
    obtain ⟨r, hr⟩ := he
    obtain ⟨ζ, hζ⟩ := primitive_cube hlt hm
    rw [threeRoots r ζ hr (hr0 r hr) hζ]
    ring
  · rw [if_neg he, noRoot he]
    ring

include ha hg hd in
theorem localK_eq (p : ℕ) [Fact p.Prime] (s : ℝ) :
    localK K p s = (1 - (p : ℝ) ^ (-s)) * localL p ((p : ℝ) ^ (-s)) := by
  by_cases h : p = 2 ∨ p = 3
  · rcases h with rfl | rfl
    · simp [localK, localL, above_two K a ha b hd, norm_two K a ha b hd]
    · simp [localK, localL, above_three K a ha b hd, norm_three K a ha b hd]
  rw [localK_product K a ha b hg hd p s, unramifiedProduct p h]

end
end Gauss.Cubic
