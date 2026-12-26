import Gauss.IdealEuler

/-!
# The rational factor of the Dedekind zeta function

Transport ideals through the canonical identification of the rational
integers with ℤ. Their absolute norms index them bijectively by ℕ,
including the zero ideal.
-/

namespace Gauss.Cubic

open Ideal NumberField
open scoped NumberField

noncomputable section

/-- An ideal of the rational integers is determined by its absolute norm. -/
def ratIdealNorm : Ideal (𝓞 ℚ) ≃ ℕ where
  toFun := absNorm
  invFun n := (span {(n : ℤ)}).map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ)
  left_inv I := by
    have he : absNorm I = absNorm (I.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)) :=
      Nat.card_congr (Ideal.quotientEquiv I _ Rat.ringOfIntegersEquiv rfl).toEquiv
    dsimp only
    rw [he, Int.ideal_span_absNorm_eq_self, Ideal.map_of_equiv]
  right_inv n := by
    calc
      _ = absNorm (span {(n : ℤ)}) :=
        (Nat.card_congr (Ideal.quotientEquiv (span {(n : ℤ)}) _
          Rat.ringOfIntegersEquiv.symm rfl).toEquiv).symm
      _ = n := by simp

theorem rational_zeta {s : ℝ} (hs : 1 < s) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [← zK_eq ℚ hs, ← zQ_eq hs]
  exact congrArg Complex.ofReal (ratIdealNorm.tsum_eq (fun n : ℕ => (n : ℝ) ^ (-s)))

end
end Gauss.Cubic
