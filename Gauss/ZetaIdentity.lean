import Gauss.IdealEuler
import Gauss.CubicLocal
import Gauss.CubicField
import Gauss.EisensteinSeries
import Gauss.CharacterFactor

/-! Compare the three finite products over the same rational primes.
Each tends to a limit after multiplication by its own Dirichlet series.
We need no division by an infinite product. -/

namespace Gauss.Cubic
noncomputable section
open Products NumberField Filter Topology Eisenstein Ideal

theorem finite_factors (s : ℝ) (S : Finset Nat.Primes) :
    (∏ p ∈ S, localK K p.val s) =
      (∏ p ∈ S, (1 - (p.val:ℝ)^(-s))) * ∏ p ∈ S, localL p.val ((p.val:ℝ)^(-s)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact localK_eq K a a_cube basis basis_gen basis_dim p.val s

variable {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ F]
  {ω : F} (hw : IsPrimitiveRoot ω 3) {z : ℂ} {s : ℝ}

theorem sieve_character (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Tendsto (fun S : Finset Nat.Primes =>
      ↑(∏ p ∈ S, localL p.val ((p.val:ℝ)^(-s))) *
      ∑' I : Ideal (𝓞 F), χ hw hz I * ↑((absNorm I:ℝ)^(-s))) atTop (𝓝 (1:ℂ)) := by
  let f := fun I : Ideal (𝓞 F) => χ hw hz I * (↑((absNorm I:ℝ)^(-s)) : ℂ)
  have hm (I J : Ideal (𝓞 F)) : f (I*J) = f I * f J := by
    unfold f
    rw [map_mul, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Complex.ofReal_mul]
    ring
  have ht := ideal_sieve F f (ideal_summable hw hz hs) hm
    (by unfold f; rw [map_one,map_one]; simp) (by unfold f; rw [map_zero,zero_mul])
  apply ht.congr
  intro S
  rw [Complex.ofReal_prod]
  refine congrArg (· * ∑' I, f I) (Finset.prod_congr rfl fun p _ => ?_)
  letI : Fact p.val.Prime := ⟨p.property⟩
  exact local_character hw hz p.val s

/-- The ideal character series, with the primes over 2 and 3 excluded
by its support, is the quotient of the two zeta functions. -/
theorem ideal_quotient (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' I : Ideal (𝓞 F), χ hw hz I * ↑((absNorm I:ℝ)^(-s))) =
      dedekindZeta K s / riemannZeta s := by
  rw [← zK_eq K hs, ← zQ_eq hs, eq_div_iff (Complex.ofReal_ne_zero.mpr (zQ_pos hs).ne')]
  let L := ∑' I : Ideal (𝓞 F), χ hw hz I * (↑((absNorm I:ℝ)^(-s)) : ℂ)
  have ht := ((sieveK K hs).ofReal.mul_const L).mul_const (zQ s : ℂ)
  have hu := ((sieve_character hw hz hs).mul (sieveQ hs).ofReal).mul_const (zK K s : ℂ)
  rw [Complex.ofReal_one, one_mul] at ht
  rw [Complex.ofReal_one, one_mul, one_mul] at hu
  refine tendsto_nhds_unique ht (hu.congr fun S => ?_)
  dsimp only [L]
  rw [finite_factors]
  push_cast
  ring

theorem character_quotient (z : ℂ) (hz : IsPrimitiveRoot z 3) (s : ℝ) (hs : 1 < s) :
    (∑' x, weight z x * (mass s x : ℂ)) = 2 * dedekindZeta K s / riemannZeta s := by
  rw [cyclotomic_ideal_series hz hs, ideal_quotient _ hz hs, mul_div_assoc]

end
end Gauss.Cubic
