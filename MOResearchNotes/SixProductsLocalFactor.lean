import MOResearchNotes.SixProductsEuler

/-! Coefficientwise multiplication of the local norm-root generating series. -/
namespace MOResearchNotes.SixProducts.Euler

private theorem chi_square {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) : (chi3 p)^2=1 := by
  have hn : ¬3 ∣ p := by
    intro h; exact hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Fact.out).mp h).symm
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hm with he|he <;> simp [chi3,he]

private theorem rho_unit_at {p m : ℕ} [Fact p.Prime] (hp : p ≠ 3) (hm : ¬p ∣ m) (k : ℕ) :
    (rho m (p^(k+1)) : ℤ) = ((p:ℤ)-chi3 p)*p^k := by
  rw [rho_pow_unit hm,Nat.cast_mul,rho_prime hp,if_neg hm,Nat.cast_pow]; ring

private theorem unit_same {p m : ℕ} [Fact p.Prime] (hp : p ≠ 3) (hm : ¬p ∣ m) (k : ℕ) :
    rho m (p^k) = rho 1 (p^k) := by
  cases k with
  | zero => simp
  | succ k =>
    have H := rho_unit_at hp hm k
    exact_mod_cast H.trans (rho_unit_at hp (Nat.Prime.not_dvd_one Fact.out) k).symm

private theorem lifting_step {p m : ℕ} [Fact p.Prime] (hp : p ≠ 3) (hm : ¬p ∣ m)
    (e k : ℕ) :
    (rho (p^(e+1)*m) (p^(k+1)):ℤ) =
      rho 1 (p^(k+1)) + (chi3 p * p) * rho (p^e*m) (p^k) := by
  have hone : ¬p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  have hchi := chi_square hp
  induction e generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [Nat.zero_add,pow_one,pow_zero,one_mul,rho_one,Nat.cast_one]
      rw [rho_prime hp,rho_prime hp,if_pos (dvd_mul_right _ _),if_neg hone]
      ring
    | succ k =>
      simp only [Nat.zero_add,pow_one,pow_zero,one_mul]
      rw [rho_bad_once hp hm,rho_unit_at hp hone,rho_unit_at hp hm]
      rw [pow_succ (p:ℤ) k]
      linear_combination (p:ℤ)^k * p * hchi
  | succ e ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add,pow_one,pow_zero,rho_one,Nat.cast_one]
      have hd : p ∣ p^(e+1+1)*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      rw [rho_prime hp,rho_prime hp,if_pos hd,if_neg hone]
      ring
    | succ k =>
      have he : p^(e+1+1)*m = p^2*(p^e*m) := by ring
      rw [he,rho_bad_square hp,ih k,rho_unit_at hp hone,rho_unit_at hp hone]
      rw [pow_succ (p:ℤ) k]
      linear_combination ((p:ℤ)^k * p - (p:ℤ)^2 * (rho (p^e*m) (p^k):ℤ)) * hchi

private theorem expand_local {p m : ℕ} [Fact p.Prime] (hp : p ≠ 3) (hm : ¬p ∣ m)
    (step : ∀ e k, (rho (p^(e+1)*m) (p^(k+1)):ℤ) =
      rho 1 (p^(k+1)) + (chi3 p * p) * rho (p^e*m) (p^k)) (e k : ℕ) :
    (rho (p^e*m) (p^k):ℤ) =
      ∑ j ∈ Finset.range (min k e+1), (chi3 p*p)^j * rho 1 (p^(k-j)) := by
  induction e generalizing k with
  | zero => simp [unit_same hp hm]
  | succ e ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [step,ih,mul_comm (chi3 p * p),Finset.sum_mul]
      rw [show min (k+1) (e+1) = min k e +1 by omega,Finset.sum_range_succ' _ (min k e+1)]
      simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]; ring

/-- The unramified local series for n equals the unit-target series times
the finite sum from j=0 to the p-adic valuation of n. -/
theorem rho_unramified_local {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (n k : ℕ) (hn : n ≠ 0) :
    (rho n (p^k):ℤ) = ∑ j ∈ Finset.range (min k (n.factorization p)+1),
      (chi3 p*p)^j * rho 1 (p^(k-j)) := by
  have hm := Nat.not_dvd_ordCompl (p := p) Fact.out hn
  have he := expand_local hp hm (lifting_step hp hm) (n.factorization p) k
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at he

private theorem rho_three_unit {m : ℕ} (hm : ¬3 ∣ m) :
    (rho m 3 : ℤ) = (1-chi3 m)*3 := by
  have hh : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rw [rho,card_roots_three,← ZMod.natCast_mod m 3]
  rcases hh with h|h <;> rw [h] <;> simp [chi3,h]
  decide

/-- At the ramified prime the numerator contributes a single coefficient after
multiplication by 1−3X. -/
theorem rho_ramified_value (e m k : ℕ) (hm : ¬3 ∣ m) :
    (rho (3^e*m) (3^k):ℤ) = (if k ≤ e then 1 else 1-chi3 m) * 3^k := by
  induction e generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [pow_zero,one_mul,if_neg (show ¬k+1 ≤ 0 by omega)]
      rw [rho_pow_unit hm,Nat.cast_mul,rho_three_unit hm,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      ring
  | succ e ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hn : 3^(e+1)*m = 3*(3^e*m) := by ring
      rw [hn,pow_succ' (3:ℕ) k,rho_three_mul,Nat.cast_mul,ih]
      simp only [Nat.succ_le_succ_iff,Nat.cast_ofNat]
      rw [pow_succ]; ring

theorem rho_ramified_difference (e m k : ℕ) (hm : ¬3 ∣ m) :
    (rho (3^e*m) (3^(k+1)):ℤ) - 3*rho (3^e*m) (3^k) =
      if k=e then -(chi3 m)*3^(e+1) else 0 := by
  rw [rho_ramified_value _ _ _ hm,rho_ramified_value _ _ _ hm]
  rcases lt_trichotomy k e with h|rfl|h
  · simp [Nat.succ_le_of_lt h,h.le,h.ne,pow_succ]; ring
  · simp [pow_succ]; ring
  · simp [Nat.not_le_of_lt h,show ¬k+1 ≤ e by omega,h.ne',pow_succ]; ring

end MOResearchNotes.SixProducts.Euler
