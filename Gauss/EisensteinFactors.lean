import Gauss.EisensteinIdeal
import Gauss.FullCriterion
import Gauss.WeightLaws

/-! The two decompositions of (p) in the Eisenstein integers, in the
coordinates used by the lattice sieve. -/
namespace Gauss.Cubic.Eisenstein
noncomputable section
open NumberField Ideal
open scoped NumberField

variable {F : Type*} [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ F]
  {ω : F} (hw : IsPrimitiveRoot ω 3)
  {p : ℕ} (hp : p.Prime) (h3 : 3 < p)

include hw in
private theorem absNorm_scalar (p : ℕ) :
    absNorm (span {(p : 𝓞 F)}) = p^2 := by
  have hn := absNorm_toIdeal hw ((p:ℤ),0)
  simp only [toIdeal, element, sqN, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
  exact_mod_cast hn

include hp h3 hw in
theorem inert_prime (hi : p % 3 = 2) :
    (span {(p : 𝓞 F)}).IsPrime ∧ absNorm (span {(p : 𝓞 F)}) = p^2 := by
  have hn := absNorm_scalar hw p
  have hd (I : Ideal (𝓞 F)) : span {(p : 𝓞 F)} ∣ I ↔ p ∣ absNorm I := by
    constructor
    · intro h
      have hh := map_dvd absNorm h
      rw [hn] at hh
      exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hh
    · obtain ⟨x,rfl⟩ := ideal_surjective hw I
      intro h
      have h' := Int.natCast_dvd_natCast.mpr h
      rw [absNorm_toIdeal] at h'
      obtain ⟨y,rfl⟩ := (inert_dvd hp h3 hi x).mp h'
      rw [toIdeal_times]
      simp [toIdeal,element]
  have hn0 : span {(p : 𝓞 F)} ≠ ⊥ := by simp [hp.ne_zero]
  refine ⟨(Ideal.prime_iff_isPrime hn0).mp ⟨?_,?_,?_⟩,hn⟩
  · rwa [Ideal.zero_eq_bot]
  · intro hu
    exact hp.not_dvd_one (by simpa using (hd 1).mp (isUnit_iff_dvd_one.mp hu))
  intro I J hIJ
  rw [hd,map_mul,hp.dvd_mul] at hIJ
  rwa [hd,hd]

include hp h3 in
private theorem normalized {x : Pair} (hx : sqN x = p) : admissible x := by
  rw [← coprime_sqN,hx,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,
    hp.coprime_iff_not_dvd]
  rw [show (6:ℤ).natAbs = 2*3 by decide, hp.dvd_mul, Nat.dvd_prime Nat.prime_two,
    Nat.dvd_prime Nat.prime_three]
  omega

include hp h3 in
theorem split_primes {x : Pair} (hx : sqN x = p) :
    (toIdeal hw x).IsPrime ∧ (toIdeal hw (bar x)).IsPrime ∧
    absNorm (toIdeal hw x) = p ∧ absNorm (toIdeal hw (bar x)) = p ∧
    toIdeal hw x ≠ toIdeal hw (bar x) ∧
    toIdeal hw x * toIdeal hw (bar x) = span {(p : 𝓞 F)} := by
  have hn (y : Pair) (hy : sqN y = p) : absNorm (toIdeal hw y) = p :=
    Int.ofNat_inj.mp ((absNorm_toIdeal hw y).trans hy)
  have hp' (y : Pair) (hy : sqN y = p) : (toIdeal hw y).IsPrime :=
    isPrime_of_irreducible_absNorm ((hn y hy).symm ▸ (Nat.prime_iff.mp hp).irreducible)
  have hb : sqN (bar x) = p := by rwa [sqN_bar]
  refine ⟨hp' x hx,hp' _ hb,hn x hx,hn _ hb,?_,?_⟩
  · intro h
    have hg := normalized hp h3 hx
    rcases (toIdeal_eq_iff hw hg _).mp h with h|h
    · have he := congrArg Prod.snd h
      simp only [bar] at he
      have h0 : x.2 = 0 := by omega
      rw [sqN, h0] at hx
      simp at hx
      have pr : Prime (x.1^2) := by
        rw [hx,Int.prime_iff_natAbs_prime,Int.natAbs_natCast]
        exact hp
      exact (not_prime_pow (by decide : 2 ≠ 1)) pr
    have he := congrArg Prod.fst h
    change x.1 = -x.1 at he
    exact hg.1 (by omega)
  rw [← toIdeal_times, times_bar, hx]
  simp [toIdeal,element]

end
end Gauss.Cubic.Eisenstein
