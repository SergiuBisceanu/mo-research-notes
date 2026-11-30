import Mathlib
/-! An elementary uniform estimate for the number of signed divisors. Only
the exponent matters in the geometry; the deliberately loose constant keeps
the prime-power proof short. -/
namespace MOResearchNotes.ParabolaDivisors
open Finset

private lemma small_prime_power (e : ℕ) : (e+1)^3 ≤ 64*2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 3
    · interval_cases e <;> decide
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 3≤e)
    have hstep : (e+2)^3 ≤ 2*(e+1)^3 := by
      rw [ha]
      ring_nf
      omega
    change (e+2)^3 ≤ 64*2^(e+1)
    rw [pow_succ 2]
    omega

private lemma one_factor (p e : ℕ) (hp : 2 ≤ p) :
    (e+1)^3 ≤ (if p<8 then 64 else 1)*p^e := by
  split_ifs with h
  · exact (small_prime_power _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
  · rw [one_mul]
    have hbase : e+1 ≤ 2^e := Nat.lt_two_pow_self
    calc (e+1)^3 ≤ (2^e)^3 := Nat.pow_le_pow_left hbase _
         _ = (2^3)^e := by rw [←pow_mul, Nat.mul_comm, pow_mul]
         _ ≤ p^e := Nat.pow_le_pow_left (by omega : 8 ≤ p) _

theorem divisor_cube (n : ℕ) : n.divisors.card^3 ≤ 64^8*n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [Nat.card_divisors hn,←Finset.prod_pow]
  calc (∏ p ∈ n.primeFactors, (n.factorization p+1)^3) ≤
          ∏ p ∈ n.primeFactors, (if p<8 then 64 else 1)*p^(n.factorization p) :=
            Finset.prod_le_prod' fun p hp => one_factor _ _ (Nat.prime_of_mem_primeFactors hp).two_le
       _ = (64^(n.primeFactors.filter (·<8)).card)*n := by
            rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const]
            congr 1
            simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hn
       _ ≤ _ := by
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right (by decide)
            exact (Finset.card_le_card (show n.primeFactors.filter (·<8) ⊆ range 8 from
              fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)

def signedDivisors (m : ℤ) : Finset ℤ :=
  (m.natAbs.divisors.image (fun d : ℕ => (d : ℤ))) ∪
  (m.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)))

theorem mem_signed {m f : ℤ} (hm : m≠0) (h : f ∣ m) : f ∈ signedDivisors m := by
  have hdiv : f.natAbs ∣ m.natAbs := by
    obtain ⟨z,hz⟩ := h
    exact ⟨z.natAbs,by rw [hz,Int.natAbs_mul]⟩
  have hmem := Nat.mem_divisors.mpr ⟨hdiv,Int.natAbs_ne_zero.mpr hm⟩
  rcases f.natAbs_eq with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨_,hmem,h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,hmem,by omega⟩)

theorem signed_cube (m : ℤ) : (signedDivisors m).card^3 ≤ (8*64^8)*m.natAbs := by
  have hcard : (signedDivisors m).card ≤ 2*m.natAbs.divisors.card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  calc (signedDivisors m).card^3 ≤ (2*m.natAbs.divisors.card)^3 := Nat.pow_le_pow_left hcard _
       _ = 8*m.natAbs.divisors.card^3 := by ring
       _ ≤ 8*(64^8*m.natAbs) := Nat.mul_le_mul_left _ (divisor_cube m.natAbs)
       _ = _ := by ring

/-- For fixed height and Q, a nonzero integer of size at most H n² has
at most n/Q signed divisors for all sufficiently large n. -/
theorem divisor_budget (H Q n : ℕ) (hQ : 0<Q) (hn : (8*64^8)*H*Q^3 ≤ n)
    (m : ℤ) (hm : m.natAbs ≤ H*n^2) : (signedDivisors m).card ≤ n/Q := by
  apply (Nat.le_div_iff_mul_le hQ).mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc ((signedDivisors m).card * Q)^3 = (signedDivisors m).card^3 * Q^3 := mul_pow _ _ _
       _ ≤ ((8*64^8)*(H*n^2))*Q^3 := Nat.mul_le_mul_right _ ((signed_cube m).trans (Nat.mul_le_mul_left _ hm))
       _ = ((8*64^8)*H*Q^3)*n^2 := by ring
       _ ≤ n*n^2 := Nat.mul_le_mul_right _ hn
       _ = n^3 := by ring

end MOResearchNotes.ParabolaDivisors
