import Gauss.EisensteinIdeal
import Gauss.IdealCharacter
import Gauss.WeightLaws

/-!
The ideal character and its Dirichlet series.

A representative of an ideal prime to six gives the same value of the
character with either sign. We extend the character by zero at all
other ideals. Summing by fibers of the principal ideal map explains
the exact factor two in front of the ideal series.
-/

namespace Gauss.Cubic.Eisenstein

open NumberField Ideal Gauss.Products
open scoped NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ω : K} (hw : IsPrimitiveRoot ω 3)
variable {z : ℂ} {s : ℝ}

private def representative (I : Ideal (𝓞 K)) : Pair :=
  Function.surjInv (ideal_surjective hw) I

private theorem toIdeal_rep (I : Ideal (𝓞 K)) : toIdeal hw (representative hw I) = I :=
  Function.surjInv_eq (ideal_surjective hw) I

private theorem weight_neg (hz : IsPrimitiveRoot z 3) (x : Pair) :
    weight z (-x) = weight z x := by
  have h : weight z (-1,0) = 1 := by norm_num [weight]
  rw [show -x = times (-1,0) x by ext <;> simp,weight_times hz,h,one_mul]

private theorem inadmissible (z : ℂ) {x : Pair} (hx : ¬admissible x) : weight z x = 0 := by
  have h : (3:ℤ) ∣ x.1 ∨ x.1 % 2 = x.2 % 2 := by unfold admissible at hx; tauto
  rw [weight,if_pos h]

open scoped Classical in
private def idealWeight (z : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if IsCoprime I (span {(6:𝓞 K)}) then weight z (representative hw I) else 0

private theorem idealWeight_eq (hz : IsPrimitiveRoot z 3) (x : Pair) :
    idealWeight hw z (toIdeal hw x) = weight z x := by
  have he := toIdeal_rep hw (toIdeal hw x)
  unfold idealWeight
  split
  · rename_i h
    have hx := (ideal_coprime_iff hw x).mp h
    rcases (toIdeal_eq_iff hw hx _).mp he.symm with H|H
    · exact congrArg (weight z) H.symm
    · rw [← weight_neg hz,← H]
  · rename_i h
    exact (inadmissible z (mt (ideal_coprime_iff hw x).mpr h)).symm

/-- The cubic character on all integral ideals, including the zero
ideal and the other ideals not coprime to six. -/
def χ (hz : IsPrimitiveRoot z 3) : Ideal (𝓞 K) →*₀ ℂ where
  toFun := idealWeight hw z
  map_zero' := by
    have h : toIdeal hw (0,0) = 0 := by simp [toIdeal,element]
    rw [← h,idealWeight_eq hw hz]
    norm_num [weight]
  map_one' := by
    have h : toIdeal hw (1,0) = 1 := by simp [toIdeal,element]
    rw [← h,idealWeight_eq hw hz]
    norm_num [weight]
  map_mul' I J := by
    obtain ⟨x,rfl⟩ := ideal_surjective hw I
    obtain ⟨y,rfl⟩ := ideal_surjective hw J
    rw [← toIdeal_times,idealWeight_eq hw hz,idealWeight_eq hw hz,idealWeight_eq hw hz,
      weight_times hz]

theorem χ_toIdeal (hz : IsPrimitiveRoot z 3) (x : Pair) :
    χ hw hz (toIdeal hw x) = weight z x := idealWeight_eq hw hz x

theorem χ_mul (hz : IsPrimitiveRoot z 3) (I J : Ideal (𝓞 K)) :
    χ hw hz (I*J) = χ hw hz I * χ hw hz J := map_mul _ _ _

theorem χ_support (hz : IsPrimitiveRoot z 3) (I : Ideal (𝓞 K)) :
    χ hw hz I ≠ 0 ↔ IsCoprime I (span {(6:𝓞 K)}) := by
  obtain ⟨x,rfl⟩ := ideal_surjective hw I
  rw [ideal_coprime_iff,χ_toIdeal]
  constructor
  · exact fun h => of_not_not fun hn => h (inadmissible z hn)
  · intro hx
    rw [weight,if_neg (not_or.mpr hx)]
    split <;> exact zpow_ne_zero _ (hz.ne_zero (by decide))

theorem χ_cube (hz : IsPrimitiveRoot z 3) (I : Ideal (𝓞 K))
    (hI : IsCoprime I (span {(6:𝓞 K)})) : χ hw hz I ^ 3 = 1 := by
  obtain ⟨x,rfl⟩ := ideal_surjective hw I
  have hx := (ideal_coprime_iff hw x).mp hI
  rw [χ_toIdeal,weight,if_neg (not_or.mpr hx)]
  have he (m : ℤ) : (z^m)^3 = 1 := by
    rw [← zpow_natCast,← zpow_mul,hz.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  split <;> exact he _

theorem χ_toIdeal_eq_one (hz : IsPrimitiveRoot z 3) {x : Pair} (hx : admissible x) :
    χ hw hz (toIdeal hw x) = 1 ↔ (3:ℤ) ∣ x.2 := by
  rw [χ_toIdeal,weight,if_neg (not_or.mpr hx)]
  split <;> simp only [hz.zpow_eq_one_iff_dvd,Nat.cast_ofNat,dvd_neg]

/-- At one of the primes above seven the value is the chosen primitive
root itself, so the character has exact order three on its support. -/
theorem χ_at_seven (hz : IsPrimitiveRoot z 3) :
    ∃ I : Ideal (𝓞 K), I.IsPrime ∧ absNorm I = 7 ∧ χ hw hz I = z := by
  have hn : absNorm (toIdeal hw (2,-1)) = 7 :=
    Int.ofNat_inj.mp ((absNorm_toIdeal hw (2,-1)).trans (by decide))
  refine ⟨toIdeal hw (2,-1),isPrime_of_irreducible_absNorm ?_,hn,?_⟩
  · rw [hn]
    exact (Nat.prime_iff.mp (by decide : Nat.Prime 7)).irreducible
  · rw [χ_toIdeal]
    norm_num [weight]

/-- The fiber over each ideal prime to six consists of two lattice points. -/
def twoGenerators (I : Ideal (𝓞 K)) (hI : IsCoprime I (span {(6:𝓞 K)})) :
    Bool ≃ ↥(toIdeal hw ⁻¹' {I}) := by
  let x := representative hw I
  have hx : toIdeal hw x = I := toIdeal_rep hw I
  have ha := (ideal_coprime_iff hw x).mp (hx.symm ▸ hI)
  have hn : x ≠ -x := by
    intro he
    have hm := congrArg Prod.fst he
    rw [Prod.fst_neg] at hm
    have h := ha.1
    omega
  let f : Bool → ↥(toIdeal hw ⁻¹' {I}) :=
    fun b => ⟨if b then -x else x, by
      change toIdeal hw _ = I
      split
      · rw [toIdeal,element_neg,span_singleton_neg]
        exact hx
      · exact hx⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b c h
    have he := congrArg Subtype.val h
    cases b <;> cases c
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  · rintro ⟨y,hy⟩
    change toIdeal hw y = I at hy
    rcases (toIdeal_eq_iff hw ha y).mp (hx.trans hy.symm) with h|h
    · exact ⟨false,Subtype.ext h⟩
    · exact ⟨true,Subtype.ext (show -x = y by rw [h,neg_neg])⟩

private theorem term_eq (hz : IsPrimitiveRoot z 3) (s : ℝ)
    {I : Ideal (𝓞 K)} {x : Pair} (h : toIdeal hw x = I) :
    weight z x * (mass s x : ℂ) = χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ) := by
  subst I
  have hh : (absNorm (toIdeal hw x) : ℝ) = (x.1:ℝ)^2 + 3*(x.2:ℝ)^2 := by
    have he := absNorm_toIdeal hw x
    unfold sqN at he
    exact_mod_cast he
  rw [χ_toIdeal,mass_as_rpow,hh]

theorem ideal_summable (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (fun I : Ideal (𝓞 K) => χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ)) := by
  have h : Function.LeftInverse (toIdeal hw) (representative hw) := toIdeal_rep hw
  exact ((character_summable hz hs).comp_injective h.injective).congr
    fun I => term_eq hw hz s (toIdeal_rep hw I)

private theorem fiber_sum (hz : IsPrimitiveRoot z 3) (s : ℝ) (I : Ideal (𝓞 K)) :
    (∑' x : ↥(toIdeal hw ⁻¹' {I}), weight z x.val * (mass s x.val : ℂ)) =
      2 * (χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ)) := by
  have ht (x : ↥(toIdeal hw ⁻¹' {I})) :
      weight z x.val * (mass s x.val : ℂ) =
        χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ) :=
    term_eq hw hz s (x := x.val) x.property
  simp_rw [ht]
  by_cases hI : IsCoprime I (span {(6:𝓞 K)})
  · rw [← (twoGenerators hw I hI).tsum_eq,tsum_bool,two_mul]
  · have h : χ hw hz I = 0 := of_not_not (mt (χ_support hw hz I).mp hI)
    simp [h]

/-- Summation by fibers of the principal ideal map. Coprimality at 6
is built into the character. Every supported ideal occurs twice. -/
theorem ideal_series (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' x : Pair, weight z x * (mass s x : ℂ)) =
      2 * ∑' I : Ideal (𝓞 K), χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ) := by
  rw [← ((character_summable hz hs).hasSum.tsum_fiberwise (toIdeal hw)).tsum_eq,
    ← tsum_mul_left]
  exact tsum_congr (fiber_sum hw hz s)

theorem ideal_identity (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    complexSeries z s =
      2 * (∑' I : Ideal (𝓞 K), χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ)) +
      ↑(((3:ℝ)^(1-2*s)-(3:ℝ)^(-s))/2 * unweighted s) := by
  rw [character_identity hz hs,ideal_series hw hz hs]

open Filter Topology Real in
theorem ideal_limit (hz : IsPrimitiveRoot z 3) :
    Tendsto (fun s : ℝ => ∑' I : Ideal (𝓞 K), χ hw hz I * (((absNorm I : ℝ)^(-s) : ℝ) : ℂ))
      (𝓝[>] 1) (𝓝 ((π/(3*√3)*log (1+alpha+alpha^2) : ℝ) : ℂ)) := by
  have h := (character_limit hz).div_const 2
  rw [show ((2*π/(3*√3)*log (1+alpha+alpha^2):ℝ):ℂ)/2 =
    ((π/(3*√3)*log (1+alpha+alpha^2):ℝ):ℂ) by push_cast; ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [ideal_series hw hz hs]
  ring

/-- Specialization to the concrete third cyclotomic field over ℚ. -/
theorem cyclotomic_ideal_series (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' x : Pair, weight z x * (mass s x : ℂ)) =
      2 * ∑' I : Ideal (𝓞 (CyclotomicField 3 ℚ)),
        χ (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hz I *
          (((absNorm I : ℝ)^(-s) : ℝ) : ℂ) :=
  ideal_series (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hz hs

end
end Gauss.Cubic.Eisenstein
