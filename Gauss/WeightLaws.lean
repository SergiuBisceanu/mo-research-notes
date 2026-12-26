import Gauss.PrimeLattice
import Gauss.LatticeWeight

/-!
# Multiplication of the cubic lattice weights

On its support the weight is z raised to the product of the two coordinates.
Reduction modulo 3 turns this product into an additive exponent.
-/

namespace Gauss.Cubic

private lemma weight_phase {z : ℂ} (hz : IsPrimitiveRoot z 3) {m n : ℤ}
    (h : m ≡ n [ZMOD 3]) : z ^ m = z ^ n := by
  have hn := hz.ne_zero (by decide)
  rw [← div_eq_one_iff_eq (zpow_ne_zero n hn), ← zpow_sub₀ hn,
    hz.zpow_eq_one_iff_dvd]
  exact h.symm.dvd

private lemma weight_formula {z : ℂ} (hz : IsPrimitiveRoot z 3) (x : Pair) :
    weight z x = if (3 : ℤ) ∣ x.1 ∨ (2 : ℤ) ∣ x.1 + x.2 then 0 else z ^ (x.1*x.2) := by
  have he : x.1 % 2 = x.2 % 2 ↔ (2 : ℤ) ∣ x.1 + x.2 := by omega
  simp only [weight, he]
  split
  · rfl
  · rename_i h
    split
    · have h₁ : x.1 ≡ 1 [ZMOD 3] := by rw [Int.modEq_iff_dvd]; omega
      exact weight_phase hz (by simpa using (h₁.mul_right x.2).symm)
    · have h₁ : x.1 ≡ -1 [ZMOD 3] := by rw [Int.modEq_iff_dvd]; omega
      exact weight_phase hz (by simpa using (h₁.mul_right x.2).symm)

private lemma bad_times (x y : Pair) :
    ((3 : ℤ) ∣ (times x y).1 ∨ (2 : ℤ) ∣ (times x y).1 + (times x y).2) ↔
      ((3 : ℤ) ∣ x.1 ∨ (2 : ℤ) ∣ x.1 + x.2) ∨
      ((3 : ℤ) ∣ y.1 ∨ (2 : ℤ) ∣ y.1 + y.2) := by
  have h₃ : (3 : ℤ) ∣ (times x y).1 ↔ (3 : ℤ) ∣ x.1 * y.1 := by
    simp only [times, mul_assoc]
    omega
  have h₂ : (2 : ℤ) ∣ (times x y).1 + (times x y).2 ↔
      (2 : ℤ) ∣ (x.1 + x.2) * (y.1 + y.2) := by
    have he : (times x y).1 + (times x y).2 =
        (x.1 + x.2) * (y.1 + y.2) - 4 * (x.2*y.2) := by simp only [times]; ring
    rw [he]
    omega
  rw [h₃, h₂, Int.prime_three.dvd_mul, Int.prime_two.dvd_mul]
  tauto

private lemma sq_mod_three {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) : a^2 ≡ 1 [ZMOD 3] := by
  have he : a ≡ 1 [ZMOD 3] ∨ a ≡ -1 [ZMOD 3] := by
    simp only [Int.modEq_iff_dvd]
    omega
  rcases he with h | h <;> simpa using h.pow 2

private lemma phase_times (x y : Pair) (hx : ¬ (3 : ℤ) ∣ x.1) (hy : ¬ (3 : ℤ) ∣ y.1) :
    (times x y).1 * (times x y).2 ≡ x.1*x.2 + y.1*y.2 [ZMOD 3] := by
  have h : (times x y).1 ≡ x.1 * y.1 [ZMOD 3] := by
    simp only [times, Int.modEq_iff_dvd, mul_assoc]
    omega
  apply (h.mul_right (times x y).2).trans
  have he : x.1 * y.1 * (times x y).2 = x.1*x.2*y.1^2 + y.1*y.2*x.1^2 := by
    simp only [times]
    ring
  rw [he]
  simpa using ((sq_mod_three hy).mul_left (x.1*x.2)).add ((sq_mod_three hx).mul_left (y.1*y.2))

theorem weight_times {z : ℂ} (hz : IsPrimitiveRoot z 3) (x y : Pair) :
    weight z (times x y) = weight z x * weight z y := by
  simp only [weight_formula hz, bad_times]
  by_cases hx : (3 : ℤ) ∣ x.1 ∨ (2 : ℤ) ∣ x.1 + x.2
  · simp [hx]
  by_cases hy : (3 : ℤ) ∣ y.1 ∨ (2 : ℤ) ∣ y.1 + y.2
  · simp [hy]
  rw [if_neg (not_or.mpr ⟨hx,hy⟩), if_neg hx, if_neg hy,
    ← zpow_add₀ (hz.ne_zero (by decide))]
  exact weight_phase hz (phase_times x y (not_or.mp hx).1 (not_or.mp hy).1)

theorem weight_p {z : ℂ} (hz : IsPrimitiveRoot z 3) {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    weight z ((p : ℤ),0) = 1 := by
  have h₂ : ¬ 2 ∣ p := by rw [Nat.dvd_prime Fact.out]; omega
  have h₃ : ¬ 3 ∣ p := by rw [Nat.dvd_prime Fact.out]; omega
  have ht : ¬ (2 : ℤ) ∣ p := by exact_mod_cast h₂
  have hh : ¬ (3 : ℤ) ∣ p := by exact_mod_cast h₃
  simp [weight_formula hz, ht, hh]


private lemma cubic_trace {u v : ℂ} (h : u * v = 1) (hc : u ^ 3 = 1) :
    u + v = if u = 1 then 2 else -1 := by
  split
  · rename_i he
    rw [he, one_mul] at h
    rw [he, h]
    norm_num
  · rename_i hn
    have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hs : u ^ 2 = v := by
      apply mul_left_cancel₀ hu
      rw [← pow_succ', hc, h]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hs + h

theorem weight_pair {z : ℂ} (hz : IsPrimitiveRoot z 3) {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {x : Pair} (hx : sqN x = p) :
    weight z x * weight z (bar x) = 1 ∧
    weight z x + weight z (bar x) = if (3 : ℤ) ∣ x.2 then 2 else -1 := by
  have hm : weight z x * weight z (bar x) = 1 := by
    rw [← weight_times hz, times_bar, hx, weight_p hz hp]
  have hgood : ¬ ((3 : ℤ) ∣ x.1 ∨ (2 : ℤ) ∣ x.1 + x.2) := by
    intro he
    rw [weight_formula hz x, if_pos he, zero_mul] at hm
    exact zero_ne_one hm
  have hw : weight z x = z ^ (x.1 * x.2) := by rw [weight_formula hz, if_neg hgood]
  have hc : weight z x ^ 3 = 1 := by
    rw [hw, ← zpow_natCast, ← zpow_mul, hz.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  have he : weight z x = 1 ↔ (3 : ℤ) ∣ x.2 := by
    rw [hw, hz.zpow_eq_one_iff_dvd, Nat.cast_ofNat, Int.prime_three.dvd_mul]
    exact or_iff_right (not_or.mp hgood).1
  exact ⟨hm, by simpa only [he] using cubic_trace hm hc⟩

end Gauss.Cubic
