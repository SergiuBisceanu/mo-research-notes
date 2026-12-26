import Gauss.EulerSieve

/-! The Euler factors of the Dedekind zeta function, grouped by the
rational prime below each prime ideal. Everything here works for an
arbitrary number field and real s > 1. -/
namespace Gauss.Cubic
noncomputable section
open scoped Classical NumberField
open Filter Topology Ideal NumberField IsDedekindDomain Asymptotics
variable (K : Type) [Field K] [NumberField K]

def zK (s : ℝ) : ℝ := ∑' I : Ideal (𝓞 K), (absNorm I : ℝ)^(-s)

private def counts (n : ℕ) : ℝ :=
  Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

-- The summation by norms below adapts the count in Xavier Roblot's
-- Mathlib/NumberTheory/NumberField/DedekindZeta.lean (2025, Apache 2.0).
-- We need absolute convergence for each s > 1, before taking the residue.
theorem dedekind_summable {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s := by
  have ht : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, counts K k) / (n:ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [counts, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOf_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa [counts] using ht)

private theorem coefficients {s : ℝ} (hs : 1 < s) :
    Summable (fun n => counts K n * (n:ℝ)^(-s)) ∧
    (↑(∑' n, counts K n * (n:ℝ)^(-s)) : ℂ) = dedekindZeta K s := by
  have h : LSeriesSummable (fun n => (counts K n : ℂ)) s := dedekind_summable K hs
  have he (n : ℕ) : LSeries.term (fun n => (counts K n : ℂ)) s n =
      ↑(counts K n * (n:ℝ)^(-s)) := by
    rw [LSeries.term_def]
    split
    · subst n
      simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    rw [Real.rpow_neg (by positivity), Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, div_eq_mul_inv]
  constructor
  · apply h.norm.of_norm_bounded
    intro n
    exact le_of_eq (by rw [he, Complex.norm_real])
  rw [Complex.ofReal_tsum]
  change _ = LSeries (fun n => (counts K n : ℂ)) s
  exact tsum_congr fun n => (he n).symm

private theorem fiber (s : ℝ) (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, (absNorm I.val : ℝ)^(-s)) =
      counts K n * (n:ℝ)^(-s) := by
  letI : Fintype {I : Ideal (𝓞 K) // absNorm I = n} := (finite_setOf_absNorm_eq n).fintype
  rw [tsum_fintype]
  simp [fun I : {I : Ideal (𝓞 K) // absNorm I = n} => I.property, counts,
    Nat.card_eq_fintype_card]

theorem summable_ideals {s : ℝ} (hs : 1 < s) :
    Summable (fun I : Ideal (𝓞 K) => (absNorm I : ℝ)^(-s)) := by
  rw [summable_partition (s := fun n => {I : Ideal (𝓞 K) | absNorm I = n})
    (fun I => by dsimp; positivity) (fun I => ⟨_,rfl,fun _ h => Eq.symm h⟩)]
  constructor
  · intro n
    letI : Fintype ↥{I : Ideal (𝓞 K) | absNorm I = n} := (finite_setOf_absNorm_eq n).fintype
    exact (hasSum_fintype _).summable
  exact (coefficients K hs).1.congr fun n => (fiber K s n).symm

theorem zK_eq {s : ℝ} (hs : 1 < s) : (zK K s : ℂ) = dedekindZeta K s := by
  have h := (summable_ideals K hs).hasSum.tsum_fiberwise (fun I => absNorm I)
  rw [zK, ← h.tsum_eq, ← (coefficients K hs).2]
  exact congrArg Complex.ofReal (tsum_congr (fiber K s))


private theorem above_iff (p : Nat.Primes) (P : Ideal (𝓞 K)) :
    P ∈ above K p.val ↔ P ∈ primesOver (span {(p.val : ℤ)}) (𝓞 K) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI := Int.ideal_span_isMaximal_of_prime p.val
  have hn : span {(p.val : ℤ)} ≠ ⊥ := by simp [p.property.ne_zero]
  rw [← coe_primesOverFinset hn]
  exact Iff.rfl

/-- Sieve the ideal series by the underlying rational primes. -/
theorem ideal_sieve {B : Type} [RCLike B] (f : Ideal (𝓞 K) → B) (hf : Summable f)
    (hm : ∀ I J, f (I*J) = f I * f J) (h1 : f 1 = 1) (h0 : f 0 = 0) :
    Tendsto (fun S : Finset Nat.Primes =>
      (∏ p ∈ S, ∏ P ∈ above K p.val, (1 - f P)) * ∑' I, f I) atTop (𝓝 1) := by
  apply sift_limit f hf hm h1 h0 (fun p : Nat.Primes => above K p.val)
  · intro p P h
    have hv := (above_iff K p P).mp h
    exact (Ideal.prime_iff_isPrime
      (ne_bot_of_mem_primesOver (by simp [p.property.ne_zero]) hv)).mpr hv.1
  · intro p q P hp hq
    have e := ((above_iff K p P).mp hp).2.over.trans ((above_iff K q P).mp hq).2.over.symm
    apply Subtype.ext
    apply Nat.dvd_antisymm
    · exact Int.natCast_dvd_natCast.mp (span_singleton_dvd_span_singleton_iff_dvd.mp
        (dvd_of_eq e))
    exact Int.natCast_dvd_natCast.mp (span_singleton_dvd_span_singleton_iff_dvd.mp
      (dvd_of_eq e.symm))
  · intro I hI hI'
    obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I (by rwa [← one_eq_top])
    letI : NeZero P := ⟨fun h => hI (by rw [Ideal.zero_eq_bot] at h ⊢; exact le_bot_iff.mp (h ▸ hIP : I ≤ ⊥))⟩
    let p : Nat.Primes := ⟨_,Nat.absNorm_under_prime P⟩
    exact ⟨p,P,(above_iff K p P).mpr ⟨hP.isPrime,Int.liesOver_span_absNorm P⟩,
      Ideal.dvd_iff_le.mpr hIP⟩

theorem sieveK {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S : Finset Nat.Primes => (∏ p ∈ S, localK K p.val s) * zK K s)
      atTop (𝓝 1) := by
  apply ideal_sieve K _ (summable_ideals K hs)
  · intros
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  · simp
  · simp [Real.zero_rpow (show -s ≠ 0 by linarith)]

end
end Gauss.Cubic
