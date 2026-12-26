import Gauss.CubicField
import Gauss.CubicClass
import Gauss.CubicRegulator
import Gauss.Lattice

/-! Specialization of the analytic class number formula to ℚ(∛2).
The final theorem computes the regulator independently by units. -/
namespace Gauss.Cubic
noncomputable section
open Real Filter Topology NumberField Products
open scoped NumberField

theorem signature : InfinitePlace.nrRealPlaces K = 1 ∧ InfinitePlace.nrComplexPlaces K = 1 :=
  ⟨realPlaces K a a_cube basis basis_gen basis_dim,
   complexPlaces K a a_cube basis basis_gen basis_dim⟩

theorem class_one : NumberField.classNumber K = 1 :=
  classNumber_one K a a_cube basis basis_gen basis_dim disc

theorem torsion_two : NumberField.Units.torsionOrder K = 2 := torsion K basis basis_dim

theorem residue : dedekindZeta_residue K =
    π * NumberField.Units.regulator K / (3*√3) := by
  rw [dedekindZeta_residue_def, signature.1, signature.2, class_one, torsion_two, disc]
  norm_num
  rw [show (108:ℝ) = 6^2*3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

theorem class_limit :
    Tendsto (fun s : ℝ => (s-1) * dedekindZeta K s)
      (𝓝[>] 1) (𝓝 ((π * NumberField.Units.regulator K / (3*√3) : ℝ) : ℂ)) := by
  rw [← residue]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT K

theorem quotient_limit :
    Tendsto (fun s : ℝ => dedekindZeta K s / riemannZeta s)
      (𝓝[>] 1) (𝓝 ((π * NumberField.Units.regulator K / (3*√3) : ℝ) : ℂ)) := by
  have hc : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun s hs => by simpa using (show 1 < s from hs).ne')
  have ht := class_limit.div (riemannZeta_residue_one.comp hc) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : (s:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using (show 1 < s from hs).ne')
  exact mul_div_mul_left _ _ hn

/-- An arithmetic check of the regulator using the norm-one equation. -/
theorem regulator_by_units : NumberField.Units.regulator K = log (1+alpha+alpha^2) :=
  regulator_eq K a a_cube basis basis_gen basis_dim signature.1 signature.2 alpha alpha_cube

end
end Gauss.Cubic
