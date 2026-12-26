import Gauss.SectionSeven
import Gauss.FullCriterion
import Gauss.PaperSeries

/-!
# The norm equation and the correction in (6)

Identify the diary's polynomial with the norm in the field used in (6),
and evaluate the two unweighted subsums and the derivative of their
coefficient. The correction survives the limit at the pole.
-/

namespace Gauss.Cubic
noncomputable section
open Real NumberField Filter Topology Products
open scoped NumberField

private def coords (x y z : ℤ) : 𝓞 K := x + y*a + z*a^2

/-- The arithmetic norm in the full ring of integers. -/
theorem norm_integral (x y z : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 K) + y*a + z*a^2) = Gauss.Units.norm (x,y,z) := by
  let B := basis.basis.reindex (finCongr basis_dim)
  have he (i : Fin 3) : B i = a ^ (i : ℕ) := by
    unfold B
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, basis_gen]
    rfl
  have hc (u v w : ℤ) : B.equivFun (coords u v w) = ![u,v,w] := by
    apply B.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
    simp [he, zsmul_eq_mul, coords]
  have h₀ : coords x y z * B 0 = coords x y z := by simp [he]
  have h₁ : coords x y z * B 1 = coords (2*z) x y := by
    simp [he,coords]
    linear_combination (z : 𝓞 K) * a_cube
  have h₂ : coords x y z * B 2 = coords (2*y) (2*z) x := by
    simp [he,coords]
    linear_combination ((y : 𝓞 K) + z*a) * a_cube
  change Algebra.norm ℤ (coords x y z) = _
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,h₀,h₁,h₂,← Module.Basis.equivFun_apply,hc]
  simp [Gauss.Units.norm]
  ring

/-- The corrected reading of the diary's equation in K = ℚ(∛2). -/
theorem norm_polynomial (x y z : ℤ) :
    Algebra.norm ℚ ((x : K) + y*root + z*root^2) =
      ↑(x^3 + 2*y^3 + 4*z^3 - 6*x*y*z : ℤ) := by
  have he := Algebra.coe_norm_int (coords x y z)
  change _ = Algebra.norm ℚ (algebraMap (𝓞 K) K (coords x y z)) at he
  unfold coords at he
  simp only [norm_integral, map_add (algebraMap (𝓞 K) K), map_intCast (algebraMap (𝓞 K) K),
    map_mul (algebraMap (𝓞 K) K), map_pow (algebraMap (𝓞 K) K)] at he
  exact he.symm

theorem norm_one_iff (x y z : ℤ) :
    Algebra.norm ℚ ((x : K) + y*root + z*root^2) = 1 ↔
      ∃! k : ℤ, (x,y,z) = Gauss.Units.unitPower k := by
  rw [norm_polynomial, ← Gauss.Units.classification, ← Int.cast_one (R:=ℚ)]
  exact Int.cast_inj

theorem minkowski_value :
    (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        √|(NumberField.discr K : ℝ)|) = 16*√3/(3*π) ∧ 16*√3/(3*π) < 3 := by
  have ht := minkowski_lt_three K a a_cube basis basis_gen basis_dim Gauss.Cubic.disc
  suffices he : (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        √|(NumberField.discr K : ℝ)|) = 16*√3/(3*π) from ⟨he, he ▸ ht⟩
  rw [signature.2, Gauss.Cubic.finrank, Gauss.Cubic.disc]
  norm_num [Nat.factorial]
  rw [show (108 : ℝ) = 6^2*3 by norm_num,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  ring

/-- Interchanging the indices after taking every third column. -/
theorem third_columns (s : ℝ) :
    (∑' u : ℤ × ℤ, if 3 ∣ u.1 then mass s u else 0) = (3 : ℝ)^(-s) * unweighted s := by
  let f := fun u : ℤ × ℤ => if 3 ∣ u.1 then mass s u else 0
  let g := fun u : ℤ × ℤ => (3*u.2,u.1)
  have hg : Function.Injective g := by
    rintro ⟨m,r⟩ ⟨i,j⟩ h
    simp only [g,Prod.mk.injEq] at h ⊢
    omega
  have hr : Function.support f ⊆ Set.range g := by
    rintro ⟨m,r⟩ h
    have hm : 3 ∣ m := by by_contra hn; exact h (if_neg hn)
    obtain ⟨j,rfl⟩ := hm
    exact ⟨(r,j),rfl⟩
  change (∑' u, f u) = _
  rw [← hg.tsum_eq hr, unweighted, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [show f (g u) = mass s (3*u.2,u.1) from if_pos (dvd_mul_right _ _),
    mass_as_rpow, mass_as_rpow, ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  push_cast
  ring

theorem third_sublattice (s : ℝ) :
    (∑' u : ℤ × ℤ, if 3 ∣ u.1 ∧ 3 ∣ u.2 then mass s u else 0) =
      (3 : ℝ)^(-2*s) * unweighted s := by
  let f := fun u : ℤ × ℤ => if 3 ∣ u.1 ∧ 3 ∣ u.2 then mass s u else 0
  let g := fun u : ℤ × ℤ => (3*u.1,3*u.2)
  have hg : Function.Injective g := by
    rintro ⟨m,r⟩ ⟨i,j⟩ h
    simp only [g,Prod.mk.injEq] at h ⊢
    omega
  have hr : Function.support f ⊆ Set.range g := by
    rintro ⟨m,r⟩ h
    have hm : 3 ∣ m ∧ 3 ∣ r := by by_contra hn; exact h (if_neg hn)
    obtain ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩ := hm
    exact ⟨(j,k),rfl⟩
  change (∑' u, f u) = _
  rw [← hg.tsum_eq hr, unweighted, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [show f (g u) = mass s (3*u.1,3*u.2) from if_pos ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩,
    mass_as_rpow,mass_as_rpow,show -2*s = ↑(2 : ℕ)*(-s) by push_cast; ring,
    Real.rpow_natCast_mul (by norm_num),← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  push_cast
  ring

/-- The factor on Z(s) in (6). -/
def correction (s : ℝ) : ℝ := ((3 : ℝ)^(1-2*s) - (3 : ℝ)^(-s))/2

theorem correction_zero : correction 1 = 0 := by norm_num [correction]

theorem correction_derivative :
    HasDerivAt correction (-(1/6) * log 3) 1 := by
  let f := fun s : ℝ => exp (log 3 * (1-2*s))
  let g := fun s : ℝ => exp (log 3 * (-s))
  have hf := ((((hasDerivAt_id' (1:ℝ)).const_mul 2).const_sub 1).const_mul (log 3)).exp
  have hg := (((hasDerivAt_id' (1:ℝ)).neg).const_mul (log 3)).exp
  have he : correction = fun s => (f s - g s) / 2 := by
    funext s
    rw [correction, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  rw [he]
  convert (hf.sub hg).div_const 2 using 1
  norm_num [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3)]
  ring

/-- The slope at one times the residue, with the normalization of (6). -/
theorem correction_limit :
    Tendsto (fun s => correction s * unweighted s) (𝓝[>] 1) (𝓝 (-π/(6*√3)*log 3)) := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp correction_derivative).2.mul
    Ellipse.residue_from_count
  rw [show -(1/6)*log 3*(π/√3) = -π/(6*√3)*log 3 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  rw [slope_def_field, correction_zero, sub_zero]
  field_simp

/-- The bijection at an inert prime, on the whole residue field. -/
theorem cubing_bijective (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 2) :
    Function.Bijective (fun t : ZMod p => t^3) := by
  let d := 2 * (p / 3) + 1
  have hd : 3 * d = p + (p - 1) := by unfold d; omega
  have hinv (t : ZMod p) : (t ^ 3) ^ d = t := by
    rw [← pow_mul, hd, pow_add, ZMod.pow_card, ← pow_succ',
      Nat.sub_add_cancel hp.out.pos, ZMod.pow_card]
  refine ⟨fun x y hxy => (hinv x).symm.trans ((congrArg (· ^ d) hxy).trans (hinv y)),
    fun x => ⟨x^d, ?_⟩⟩
  change (x ^ d)^3 = x
  rw [← pow_mul, mul_comm, pow_mul, hinv]

open scoped Classical in
open Polynomial in
/-- Count distinct roots at a split prime, in the representation criterion's notation. -/
theorem split_root_count (p : ℕ) [Fact p.Prime] (hp : 3 < p) (h : p % 3 = 1) :
    {x : ZMod p | x ^ 3 = 2}.ncard =
      if ∃ m b : ℤ, m ^ 2 + 27 * b ^ 2 = p then 3 else 0 := by
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  have hz : IsPrimitiveRoot (u : ZMod p) 3 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)
  have ht : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun hd => (Nat.le_of_dvd (by decide : 0 < 2) hd).not_gt (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  rw [← nthRootsFinset_toSet (by decide : 0 < 3) (2 : ZMod p), Set.ncard_coe_finset,
    nthRootsFinset_def, ← Multiset.toFinset_eq (hz.nthRoots_nodup ht), Finset.card_mk,
    hz.card_nthRoots, cubic_iff p hp h]

namespace Eisenstein

variable {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {3} ℚ F]
  {ω : F} (hw : IsPrimitiveRoot ω 3)

omit [NumberField F] [IsCyclotomicExtension {3} ℚ F] in
theorem sqrt_neg_three : (1 + 2 * hw.toInteger)^2 = -3 := by
  have h := hw.toInteger_isPrimitiveRoot.geom_sum_eq_zero (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one] at h
  linear_combination 4 * h

theorem norm_mod_three (m r : ℤ) :
    Algebra.norm ℤ (element hw (m,r)) ≡ m^2 [ZMOD 3] := by
  rw [norm_element, sqN, Int.modEq_iff_dvd]
  exact ⟨-r^2, by dsimp; ring⟩

private theorem coords_exist (u : 𝓞 F) : ∃ a b : ℤ, u = a + b * hw.toInteger := by
  let B := hw.integralPowerBasis'.basis.reindex (finCongr
    (show hw.integralPowerBasis'.dim = 2 by
      rw [IsPrimitiveRoot.power_basis_int'_dim, Nat.totient_prime Nat.prime_three]))
  have he (i : Fin 2) : B i = hw.toInteger ^ (i : ℕ) := by
    unfold B
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, IsPrimitiveRoot.integralPowerBasis'_gen]
    rfl
  refine ⟨B.equivFun u 0, B.equivFun u 1, ?_⟩
  have h := B.equivFun.symm_apply_apply u
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two] at h
  simpa [he,zsmul_eq_mul] using h.symm

/-- Like parity describes the entire doubled Eisenstein lattice. -/
theorem parity_lattice (u : 𝓞 F) :
    (∃ p : Pair, p.1 % 2 = p.2 % 2 ∧ element hw p = u) ↔ 2 ∣ u := by
  constructor
  · rintro ⟨⟨m,r⟩,hp,rfl⟩
    dsimp only at hp
    obtain ⟨k,hk⟩ : (2 : ℤ) ∣ m+r := by omega
    refine ⟨(k : 𝓞 F) + r * hw.toInteger, ?_⟩
    have hc : (m : 𝓞 F) + r = 2*k := by exact_mod_cast hk
    simp only [element]
    linear_combination hc
  rintro ⟨v,rfl⟩
  obtain ⟨a,b,rfl⟩ := coords_exist hw v
  refine ⟨(2*a-b,b), by dsimp; omega, ?_⟩
  simp only [element]
  push_cast
  ring

omit [IsCyclotomicExtension {3} ℚ F] in
theorem odd_generator {m r : ℤ} (h : m % 2 ≠ r % 2) : 2 ∣ element hw (m,r) - 1 := by
  obtain ⟨k,hk⟩ : (2 : ℤ) ∣ m+r-1 := by omega
  refine ⟨(k : 𝓞 F) + r * hw.toInteger, ?_⟩
  have hc : (m : 𝓞 F) + r - 1 = 2*k := by exact_mod_cast hk
  simp only [element]
  linear_combination hc

omit [IsCyclotomicExtension {3} ℚ F] in
theorem rotation_coordinates {m r : ℤ} (h : m % 2 = r % 2) :
    element hw (m,r) * hw.toInteger = element hw (-(m+3*r)/2,(m-r)/2) := by
  have hx : 2 * ((-(m+3*r)/2 : ℤ) : 𝓞 F) = -(m+3*r : 𝓞 F) := by
    exact_mod_cast (show 2*(-(m+3*r)/2) = -(m+3*r) by omega)
  have hy : 2 * (((m-r)/2 : ℤ) : 𝓞 F) = (m-r : 𝓞 F) := by
    exact_mod_cast (show 2*((m-r)/2) = m-r by omega)
  simp only [element]
  apply mul_left_cancel₀ (show (2 : 𝓞 F) ≠ 0 by norm_num)
  linear_combination (r : 𝓞 F) * sqrt_neg_three hw - hx - (1+2*hw.toInteger)*hy

theorem exactly_one_even (a b : ℤ)
    (h : IsCoprime ((a : 𝓞 F) + b*hw.toInteger) 6) :
    (2 ∣ b ∧ ¬ 2 ∣ a-b ∧ ¬ 2 ∣ -a) ∨ (¬ 2 ∣ b ∧ 2 ∣ a-b ∧ ¬ 2 ∣ -a) ∨
      (¬ 2 ∣ b ∧ ¬ 2 ∣ a-b ∧ 2 ∣ -a) := by
  have hn : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    have hd : (2 : 𝓞 F) ∣ ↑(2*u : ℤ) + ↑(2*v : ℤ) * hw.toInteger :=
      ⟨(u : 𝓞 F) + v*hw.toInteger, by push_cast; ring⟩
    have hc := h.of_isCoprime_of_dvd_left hd
    have hb : admissible (2,0) := by
      rw [← ideal_coprime_iff hw, toIdeal, Ideal.isCoprime_span_singleton_iff]
      simpa [element] using hc
    exact (by unfold admissible; decide : ¬admissible (2,0)) hb
  omega

/-- The ideal character is z raised to r/m in the residue field. -/
theorem character_exponent {z : ℂ} (hz : IsPrimitiveRoot z 3) {m r : ℤ}
    (h : admissible (m,r)) :
    χ hw hz (toIdeal hw (m,r)) = z ^ ((r : ZMod 3) / m).val := by
  have he (j : ℤ) (x : ZMod 3) (hj : (j : ZMod 3) = x) : z ^ j = z ^ x.val := by
    rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ (hz.ne_zero (by decide))),
      ← zpow_sub₀ (hz.ne_zero (by decide)), hz.zpow_eq_one_iff_dvd,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hj]
  obtain ⟨hm,hp⟩ := h
  dsimp only at hm hp
  rw [χ_toIdeal,weight, if_neg (not_or.mpr ⟨hm,hp⟩)]
  dsimp only
  split
  next h₁ =>
    have h' : (m : ZMod 3) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_ofNat]
      omega
    exact he _ _ (by rw [h',div_one])
  next h₁ =>
    have h' : (m : ZMod 3) = -1 := by
      rw [← Int.cast_one, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_ofNat]
      omega
    exact he _ _ (by rw [h',div_neg,div_one,Int.cast_neg])

end Eisenstein

/-- The punctured double sum written with the denominator raised to s. -/
def punctured (w : ℤ × ℤ → ℂ) (s : ℝ) :=
  ∑' x : ℤ × ℤ, if x = (0,0) then 0 else
    w x / (↑(((x.1 : ℝ)^2 + 3*(x.2 : ℝ)^2)^s : ℝ) : ℂ)

theorem punctured_eq (w : ℤ × ℤ → ℂ) {s : ℝ} (hs : 0 < s) :
    punctured w s = ∑' x, w x * (mass s x : ℂ) := by
  unfold punctured
  apply tsum_congr
  intro u
  split
  next h => rw [h, mass_origin hs, Complex.ofReal_zero, mul_zero]
  rw [mass_as_rpow, Real.rpow_neg (by positivity), Complex.ofReal_inv, div_eq_mul_inv]

theorem punctured_Z {s : ℝ} (hs : 0 < s) :
    punctured (fun _ => 1) s = (unweighted s : ℂ) := by
  rw [punctured_eq _ hs, unweighted, Complex.ofReal_tsum]
  simp only [one_mul]

/-- Equation (6) entirely in terms of punctured lattice sums and ideal zeta functions. -/
theorem equation_six_punctured {z : ℂ} (hz : IsPrimitiveRoot z 3) {s : ℝ} (hs : 1 < s) :
    punctured (fun x => z^x.2) s =
      2 * dedekindZeta K s / dedekindZeta ℚ s +
      ↑(((3 : ℝ)^(1-2*s) - (3 : ℝ)^(-s))/2) * punctured (fun _ => 1) s := by
  rw [punctured_eq _ (zero_lt_one.trans hs), punctured_Z (zero_lt_one.trans hs),
    ← Complex.ofReal_mul]
  exact equation_six_fields hz hs

theorem punctured_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (punctured (fun x => z^x.2)) (𝓝[>] 1) (𝓝 (result : ℂ)) := by
  apply (complex_right_value hz).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (punctured_eq _ (zero_lt_one.trans (show 1 < s from hs))).symm

theorem other_index {z : ℂ} (hz : IsPrimitiveRoot z 3) {s : ℝ} (hs : 1 < s) :
    punctured (fun x => z^x.1) s =
      ↑(((3 : ℝ)^(1-s)-1)/2) * punctured (fun _ => 1) s := by
  rw [punctured_eq _ (zero_lt_one.trans hs), punctured_Z (zero_lt_one.trans hs),
    ← Complex.ofReal_mul]
  exact swapped_value hz hs

theorem other_index_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (punctured (fun x => z^x.1)) (𝓝[>] 1) (𝓝 ((-π/(2*√3)*log 3 : ℝ) : ℂ)) := by
  apply (Forms.swap_limit hz).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (punctured_eq _ (zero_lt_one.trans (show 1 < s from hs))).symm

end
end Gauss.Cubic
