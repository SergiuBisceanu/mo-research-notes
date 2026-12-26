import Mathlib

/-!
# Gauss's cubic criterion for the integer 2

Take the Jacobi sum of a cubic character with itself. We use its norm and
its primary congruence, then pair x with 1 − x to compute it modulo 2.
In the coordinates of the Eisenstein integers the latter congruence tells
us which unit multiple to use to get a representation by X² + 3Y².
-/

open Algebra
open scoped ComplexConjugate

namespace Gauss.Cubic

section Eisenstein

variable {ω : ℂ}

private lemma cyclo (hω : IsPrimitiveRoot ω 3) : ω ^ 2 + ω + 1 = 0 := by
  have h := hω.geom_sum_eq_zero (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one] at h
  linear_combination h

private lemma conjugate (hω : IsPrimitiveRoot ω 3) : conj ω = ω ^ 2 := by
  rw [← Complex.inv_eq_conj (hω.norm'_eq_one (by decide))]
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hω.pow_eq_one)

private lemma eisenstein_coords (hω : IsPrimitiveRoot ω 3) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) :
    ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * ω := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = ω := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a+c, b+d, ?_⟩
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d, a*d+b*c-b*d, ?_⟩
    push_cast
    linear_combination (b : ℂ) * d * cyclo hω

private lemma second_coord (hω : IsPrimitiveRoot ω 3) {a b c d : ℤ}
    (h : (a : ℂ) + b * ω = c + d * ω) : b = d := by
  have hc := congrArg (conj : ℂ → ℂ) h
  rw [map_add, map_add, map_mul, map_mul, map_intCast, map_intCast, map_intCast,
    map_intCast, conjugate hω] at hc
  have hw : ω - ω ^ 2 ≠ 0 := by
    rw [sq]
    exact sub_ne_zero.mpr (fun he => hω.ne_one (by decide)
      (mul_left_cancel₀ (hω.ne_zero (by decide)) (he.symm.trans (mul_one ω).symm)))
  have ht : ((b : ℂ) - d) * (ω - ω ^ 2) = 0 := by linear_combination h - hc
  exact Int.cast_injective (α := ℂ) (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hw))

private lemma eisenstein_norm (hω : IsPrimitiveRoot ω 3) {a b : ℤ} {p : ℕ}
    (h : ((a : ℂ) + b * ω) * conj ((a : ℂ) + b * ω) = p) :
    a ^ 2 - a*b + b ^ 2 = p := by
  rw [map_add, map_mul, map_intCast, map_intCast, conjugate hω] at h
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination h - (a : ℂ) * b * cyclo hω - (b : ℂ) ^ 2 * hω.pow_eq_one

end Eisenstein

section Characters

variable {p : ℕ} {χ : MulChar (ZMod p) ℂ}

private lemma char_cube (hχ : orderOf χ = 3) : χ ^ 3 = 1 :=
  hχ ▸ pow_orderOf_eq_one χ

private lemma char_ne (hχ : orderOf χ = 3) : χ ≠ 1 := by
  intro he
  rw [he, orderOf_one] at hχ
  contradiction

variable [Fact p.Prime]

/-- A cubic character on the prime field has the cubes as its nonzero kernel. -/
private lemma cube_iff (hχ : orderOf χ = 3) {x : ZMod p} (hx : x ≠ 0) :
    (∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1 := by
  have hv : ∀ t : ZMod p, t ≠ 0 → χ t ^ 3 = 1 := by
    intro t ht
    rw [← χ.pow_apply' (by decide : 3 ≠ 0), char_cube hχ, MulChar.one_apply ht.isUnit]
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_pow]
    exact hv y (fun h => hx (by simp [h]))
  · intro hx'
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have hgen : χ g ≠ 1 := by
      intro h
      apply char_ne hχ
      rw [MulChar.eq_one_iff]
      intro t
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg t)
      rw [Units.val_pow_eq_pow_val, map_pow, h, one_pow]
    have hord := orderOf_eq_prime (hv g g.ne_zero) hgen
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg hx.isUnit.unit)
    have hn' : (g : ZMod p) ^ n = x := by
      rw [← Units.val_pow_eq_pow_val, hn, IsUnit.unit_spec]
    have hdiv : 3 ∣ n := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one, ← map_pow, hn', hx']
    obtain ⟨k, rfl⟩ := hdiv
    exact ⟨(g : ZMod p) ^ k, by rw [← pow_mul, mul_comm k, hn']⟩

private lemma jacobi_norm (hχ : orderOf χ = 3) :
    jacobiSum χ χ * conj (jacobiSum χ χ) = p := by
  have hchar : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (NeZero.ne p).symm
  have hsq : χ * χ ≠ 1 := by
    rw [← sq, Ne, ← orderOf_dvd_iff_pow_eq_one, hχ]
    decide
  have hc : conj (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
    rw [← MulChar.star_eq_inv]
    exact (jacobiSum_ringHomComp χ χ (starRingEnd ℂ)).symm
  rw [hc, jacobiSum_mul_jacobiSum_inv hchar (char_ne hχ) (char_ne hχ) hsq, ZMod.card]

variable {ω : ℂ}

/-- The primary congruence fixes the coordinates modulo 3. -/
private lemma jacobi_primary (hχ : orderOf χ = 3) (hω : IsPrimitiveRoot ω 3)
    (hd : 3 ∣ Fintype.card (ZMod p) - 1) :
    ∃ u v : ℤ, jacobiSum χ χ = u + (v : ℂ) * ω ∧ (3 : ℤ) ∣ u + 1 ∧ (3 : ℤ) ∣ v := by
  obtain ⟨z, hz, hj⟩ :=
    exists_jacobiSum_eq_neg_one_add (χ := χ) (ψ := χ) (n := 3) (μ := ω) (by decide)
      (char_cube hχ) (char_cube hχ) hd hω
  obtain ⟨r,s,rfl⟩ := eisenstein_coords hω hz
  refine ⟨3*s-1, 3*(s-r), ?_, ⟨s, by ring⟩, ⟨s-r, rfl⟩⟩
  rw [hj]
  push_cast
  linear_combination ((r : ℂ) + s * ω - 3 * s) * cyclo hω

/-- Pair the summands under x ↦ 1 − x. Only x = 1/2 is fixed. -/
private lemma jacobi_pairing (hχ : orderOf χ = 3) (hω : IsPrimitiveRoot ω 3)
    (ht : (2 : ZMod p) ≠ 0) :
    ∃ z ∈ Algebra.adjoin ℤ ({ω} : Set ℂ), jacobiSum χ χ = χ 2 + 2 * z := by
  let f (x : ZMod p) := χ x * χ (1 - x)
  let g (x : ZMod p) := if x.val < (1-x).val then f x else 0
  let y := (2 : ZMod p)⁻¹
  have hfix (x : ZMod p) : x = 1 - x ↔ x = y := by
    rw [eq_sub_iff_add_eq, ← two_mul]
    exact ⟨fun h => (inv_eq_of_mul_eq_one_right h).symm,
      fun h => h ▸ mul_inv_cancel₀ ht⟩
  have hmid : f y = χ 2 := by
    have hh : χ 2 ^ 3 = 1 := by
      rw [← χ.pow_apply' (by decide : 3 ≠ 0), char_cube hχ, MulChar.one_apply ht.isUnit]
    have hy : (y * y) * 2 ^ 3 = 2 := by
      dsimp [y]
      field_simp
    dsimp [f]
    rw [← (hfix y).mpr rfl, ← map_mul, ← mul_one (χ (y * y)), ← hh,
      ← map_pow, ← map_mul, hy]
  have hid (x : ZMod p) : f x = (if x = y then χ 2 else 0) + g x + g (1 - x) := by
    by_cases h : x = y
    · subst x
      simp [g, ← (hfix y).mpr rfl, hmid]
    have hne := mt (hfix x).mp h
    have hs : f (1 - x) = f x := by simp [f, mul_comm]
    have hval : x.val ≠ (1-x).val := fun e => hne (ZMod.val_injective p e)
    dsimp [g]
    rw [if_neg h, sub_sub_cancel, hs]
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hgt, hgt.not_gt]
  refine ⟨∑ x, g x, ?_, ?_⟩
  · apply Subalgebra.sum_mem
    intro x _
    unfold g
    split
    · exact Subalgebra.mul_mem _
        (MulChar.apply_mem_algebraAdjoin_of_pow_eq_one (char_cube hχ) hω x)
        (MulChar.apply_mem_algebraAdjoin_of_pow_eq_one (char_cube hχ) hω (1-x))
    · exact Subalgebra.zero_mem _
  · change ∑ x, f x = _
    have hr : ∑ x, g (1-x) = ∑ x, g x := (Equiv.subLeft (1 : ZMod p)).sum_comp g
    simp_rw [hid]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr]
    simp [two_mul, add_assoc]

private lemma jacobi_parity (hχ : orderOf χ = 3) (hω : IsPrimitiveRoot ω 3)
    (ht : (2 : ZMod p) ≠ 0) {u v : ℤ} (hj : jacobiSum χ χ = u + (v : ℂ) * ω) :
    χ 2 = 1 ↔ (2 : ℤ) ∣ v := by
  obtain ⟨z,hz,he⟩ := jacobi_pairing hχ hω ht
  obtain ⟨r,s,rfl⟩ := eisenstein_coords hω hz
  have hc : ∃ c d : ℤ, χ 2 = c + (d : ℂ) * ω ∧ (χ 2 = 1 ↔ (2 : ℤ) ∣ d) := by
    obtain ⟨k, hk, h⟩ := MulChar.exists_apply_eq_pow (char_cube hχ) hω ht
    interval_cases k
    · exact ⟨1, 0, by simp [h], by simp [h]⟩
    · exact ⟨0, 1, by simp [h], by simp [h, hω.ne_one (by decide)]⟩
    · refine ⟨-1, -1, ?_, ?_⟩
      · rw [h]
        push_cast
        linear_combination cyclo hω
      · rw [h, hω.pow_eq_one_iff_dvd]
        decide
  obtain ⟨c,d,hc,hd⟩ := hc
  have hv : v = d + 2*s := by
    apply second_coord hω (a := u) (c := c+2*r)
    rw [← hj, he, hc]
    push_cast
    ring
  rw [hd, hv]
  omega

end Characters

/-- Choose among the three rotations of the Jacobi sum so its second
coordinate is even, then pass from the basis (1,ω) to (1,√−3). -/
private lemma rotate {u v : ℤ} (hu : (3 : ℤ) ∣ u + 1) (hv : (3 : ℤ) ∣ v) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = u ^ 2 - u*v + v ^ 2 ∧ ((2 : ℤ) ∣ v ↔ (3 : ℤ) ∣ b) := by
  by_cases h : (2 : ℤ) ∣ v
  · obtain ⟨k, rfl⟩ := h
    exact ⟨u - k, k, by ring, by omega⟩
  by_cases h' : (2 : ℤ) ∣ u
  · obtain ⟨k, rfl⟩ := h'
    exact ⟨v - k, k, by ring, by omega⟩
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ u - v := by omega
  have he : u = v + 2*k := by omega
  exact ⟨v + k, k, by rw [he]; ring, by omega⟩

/-- Gauss's criterion. For primes greater than 3 congruent to 1 modulo 3,
one representation by X² + 3Y² detects whether 2 is a cubic residue. -/
theorem split_rep (p : ℕ) [Fact p.Prime] (hp : 3 < p) (h : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p ∧ ((∃ x : ZMod p, x ^ 3 = 2) ↔ (3 : ℤ) ∣ b) := by
  have ht : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun hd => (Nat.le_of_dvd (by decide : 0 < 2) hd).not_gt (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  have hω := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd hω
  obtain ⟨u,v,hj,hu,hv⟩ := jacobi_primary hχ hω hd
  have hn := jacobi_norm hχ
  rw [hj] at hn
  obtain ⟨a,b,he,hab⟩ := rotate hu hv
  exact ⟨a, b, he.trans (eisenstein_norm hω hn),
    (cube_iff hχ ht).trans ((jacobi_parity hχ hω ht hj).trans hab)⟩

end Gauss.Cubic
