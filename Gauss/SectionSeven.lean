import Gauss.ClassFormula
import Gauss.ZetaIdentity
import Gauss.RationalZeta

/-! The fourth root of three in the lattice value comes from the
columns divisible by three. We recover the regulator from the
right limit of the weighted series and the class number formula. -/
namespace Gauss.Cubic
noncomputable section
open Real Filter Topology NumberField Products

/-- Equation (6), for either primitive cube root of unity. -/
theorem equation_six {z : ℂ} (hz : IsPrimitiveRoot z 3) {s : ℝ} (hs : 1 < s) :
    complexSeries z s = 2 * dedekindZeta K s / riemannZeta s +
      ↑(((3 : ℝ) ^ (1 - 2*s) - (3 : ℝ) ^ (-s)) / 2 * unweighted s) := by
  rw [character_identity hz hs, character_quotient z hz s hs]

/-- The same identity with both zeta functions defined by counting ideals. -/
theorem equation_six_fields {z : ℂ} (hz : IsPrimitiveRoot z 3) {s : ℝ} (hs : 1 < s) :
    complexSeries z s = 2 * dedekindZeta K s / dedekindZeta ℚ s +
      ↑(((3 : ℝ) ^ (1 - 2*s) - (3 : ℝ) ^ (-s)) / 2 * unweighted s) := by
  rw [rational_zeta hs, equation_six hz hs]

/-- At one the correction has a finite, nonzero limit. -/
theorem lattice_value :
    result = 2 * (π * NumberField.Units.regulator K / (3*√3)) - π / (6*√3) * log 3 := by
  have ht := (quotient_limit.const_mul (2 : ℂ)).add
    ((Complex.continuous_ofReal.tendsto _).comp Forms.third_limit)
  apply Complex.ofReal_injective
  rw [sub_eq_add_neg, ← neg_mul, ← neg_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  apply tendsto_nhds_unique (complex_right_value zeta_primitive)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [equation_six zeta_primitive hs, mul_div_assoc]
  rfl

theorem regulator_from_lattice :
    NumberField.Units.regulator K = (3*√3) / (2*π) * result + 1/4 * log 3 := by
  rw [lattice_value]
  have hπ := Real.pi_pos
  field_simp
  ring

/-- The regulator computed by the lattice series, independently of
the proof that the norm-one unit is fundamental. -/
theorem regulator_by_series :
    NumberField.Units.regulator K = log (1 + alpha + alpha ^ 2) := by
  have ha : 0 < alpha := by unfold alpha; positivity
  have hπ := Real.pi_pos
  rw [regulator_from_lattice, result, Real.log_div (by positivity) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  field_simp
  ring

open NumberField.Units

/-- The regulator computation from (6) gives index one directly.
There is no use of the classification of integral triples here. -/
theorem fundamental_by_series :
    Subgroup.closure (Set.range (fun _ : Fin (rank K) => expandingUnit a a_cube)) ⊔
      NumberField.Units.torsion K = ⊤ := by
  apply Subgroup.index_eq_one.mp
  apply Nat.cast_injective (R := ℝ)
  rw [← regOfFamily_div_regulator, Nat.cast_one, singleton_regulator K a a_cube
    signature.1 signature.2 alpha alpha_cube, ← regulator_by_series]
  exact div_self (regulator_ne_zero K)

end
end Gauss.Cubic
