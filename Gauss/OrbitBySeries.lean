import Gauss.SectionSeven
import Gauss.OrderBasis

/-!
The norm-one orbit recovered from the lattice series.

The regulator comparison gives generation modulo torsion. At the real
place every torsion factor has absolute value one, and norm-one triples
have positive real value. The power basis recovers the coefficients.
-/

namespace Gauss.Cubic
open NumberField NumberField.InfinitePlace Products
open scoped NumberField
noncomputable section

/-- At every infinite place the absolute value of a unit is a power
of the absolute value of the expanding unit. -/
theorem unit_place_by_series (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    ∃ k : ℤ, w (u : K) = w (expandingUnit a a_cube : K) ^ k := by
  let e := expandingUnit a a_cube
  let S := Subgroup.closure (Set.range (fun _ : Fin (NumberField.Units.rank K) => e))
  have hu : u ∈ S ⊔ NumberField.Units.torsion K := by
    rw [show S ⊔ NumberField.Units.torsion K = ⊤ from fundamental_by_series]
    exact Subgroup.mem_top u
  have hs : S ≤ Subgroup.zpowers e := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_,rfl⟩
    exact Subgroup.mem_zpowers e
  obtain ⟨x,hx,y,hy,rfl⟩ := Subgroup.mem_sup.mp hu
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hs hx)
  refine ⟨k,?_⟩
  rw [NumberField.Units.coe_mul,map_mul,(NumberField.Units.mem_torsion K).mp hy w,
    mul_one,NumberField.Units.coe_zpow,map_zpow₀]

private def integralValue (p : Gauss.Units.Triple) : 𝓞 K :=
  p.1 + p.2.1 * a + p.2.2 * a^2

private theorem unit_of_norm_one (p : Gauss.Units.Triple) (hp : Gauss.Units.norm p = 1) :
    IsUnit (integralValue p) := by
  let x : 𝓞 K := p.1
  let y : 𝓞 K := p.2.1
  let z : 𝓞 K := p.2.2
  have hm := congrArg (Int.cast : ℤ → 𝓞 K) hp
  unfold Gauss.Units.norm at hm
  push_cast at hm
  change x^3 + 2*y^3 + 4*z^3 - 6*x*y*z = 1 at hm
  apply isUnit_of_mul_eq_one _ (x^2-2*y*z + (2*z^2-x*y)*a + (y^2-x*z)*a^2)
  change (x+y*a+z*a^2)*_ = 1
  linear_combination hm + (y^3-2*x*y*z+2*z^3+(y^2*z-x*z^2)*a)*a_cube

private theorem absolute_value {w : InfinitePlace K} (hw : IsReal w) (p : Gauss.Units.Triple) :
    w (integralValue p : K) = |Gauss.Units.value alpha p| := by
  let σ : 𝓞 K →+* ℝ := (embedding_of_isReal hw).comp (algebraMap (𝓞 K) K)
  have he : σ a = alpha := by
    apply (show Odd 3 by decide).strictMono_pow.injective
    change σ a ^ 3 = alpha ^ 3
    rw [← map_pow,a_cube,alpha_cube,map_ofNat]
  rw [← norm_embedding_of_isReal hw,Real.norm_eq_abs]
  change |σ (integralValue p)| = _
  simp [integralValue,Gauss.Units.value,he]

private theorem real_value_injective : Function.Injective (Gauss.Units.value alpha) := by
  have hc : alpha^3 = ((2:ℤ):ℝ) := by simpa using alpha_cube
  have hi : Irrational alpha := by
    refine PaperOpening.irrational_root hc ?_
    rintro ⟨m,hm⟩
    have ho : Odd 3 := by decide
    have hl : (1:ℤ) < m := ho.pow_lt_pow.mp (by rw [hm]; decide)
    have hu : m < (2:ℤ) := ho.pow_lt_pow.mp (by rw [hm]; decide)
    omega
  rintro ⟨x,y,z⟩ ⟨r,s,t⟩ he
  have hh : Descent.Triple.mk x y z = Descent.Triple.mk r s t :=
    PaperOpening.eval_injective hc hi he
  obtain ⟨rfl,rfl,rfl⟩ := Descent.Triple.mk.inj hh
  rfl

/-- The integral norm-one equation, with existence and uniqueness of
the exponent deduced from the series computation of the regulator. -/
theorem classification_by_series (p : Gauss.Units.Triple) :
    Gauss.Units.norm p = 1 ↔ ∃! k : ℤ, p = Gauss.Units.unitPower k := by
  classical
  constructor
  · intro hp
    obtain ⟨u,hu⟩ := unit_of_norm_one p hp
    obtain ⟨w,_⟩ := Fintype.card_eq_one_iff.mp signature.1
    obtain ⟨k,hk⟩ := unit_place_by_series u w.val
    have hε := (Gauss.Units.eps_bounds alpha_cube).1
    have he : w.val (expandingUnit a a_cube : K) = Gauss.Units.eps alpha := by
      have h := absolute_value w.property (1,1,1)
      rw [← abs_of_pos (zero_lt_one.trans hε)]
      simpa [integralValue,Gauss.Units.value,expandingUnit,Gauss.Units.eps] using h
    rw [← NumberField.Units.coe_coe,hu,absolute_value w.property,
      abs_of_pos (Gauss.Units.value_pos alpha_cube p hp),he] at hk
    refine ⟨k,real_value_injective (hk.trans (Gauss.Units.value_unitPower alpha_cube k).symm),?_⟩
    intro j hj
    apply (zpow_right_strictMono₀ hε).injective
    exact (Gauss.Units.value_unitPower alpha_cube j).symm.trans
      ((congrArg (Gauss.Units.value alpha) hj.symm).trans hk)
  · rintro ⟨k,rfl,_⟩
    rw [Gauss.Units.unitPower,Gauss.Units.norm_step_pow]
    decide

end
end Gauss.Cubic
