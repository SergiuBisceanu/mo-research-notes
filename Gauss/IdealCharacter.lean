import Gauss.LatticeWeight

/-!
The character on lattice points prime to six.

Reflect the rows in each column m ≡ -1 mod 3. Away from the columns
3 ∣ m the weight has now become z^(r/m), with the quotient taken modulo
three. The points of like parity form the lattice 2ℤ[ω]. Multiplication
by ω preserves the mass there and subtracts one from r/m modulo three.
Their total contribution therefore vanishes.
-/
namespace Gauss.Cubic
open Gauss.Products

noncomputable section

variable {z : ℂ} {s : ℝ}

private def reflectColumn (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1, if x.1 % 3 = 2 then -x.2 else x.2)

private theorem reflect_twice : Function.Involutive reflectColumn := by
  rintro ⟨m,r⟩
  by_cases h : m % 3 = 2 <;> simp [reflectColumn,h]

private theorem reflect_mass (s : ℝ) (x : ℤ × ℤ) :
    mass s (reflectColumn x) = mass s x := by
  by_cases h : x.1 % 3 = 2 <;> simp [mass,reflectColumn,h]

/-- Reflection followed by the removal of the columns 3 ∣ m. -/
private def primeToThree (z : ℂ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  if 3 ∣ x.1 then 0 else weighted z s (reflectColumn x)

private theorem primeToThree_sum (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (primeToThree z s) ∧
    (∑' x, primeToThree z s x) =
      complexSeries z s - ↑(((3:ℝ)^(1-2*s) - (3:ℝ)^(-s))/2 * unweighted s) := by
  let f := fun x => weighted z s (reflectColumn x)
  let g := fun x : ℤ × ℤ => if 3 ∣ x.1 then weighted z s x else 0
  have hf : Summable f := (weighted_summable hz hs).comp_injective reflect_twice.injective
  have hg : Summable g := by
    apply Summable.of_norm_bounded (weighted_summable hz hs).norm
    intro x
    unfold g
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have he (x : ℤ × ℤ) : primeToThree z s x = f x - g x := by
    by_cases h : 3 ∣ x.1
    · have h' : x.1 % 3 ≠ 2 := by omega
      simp [primeToThree,f,g,h,reflectColumn,h']
    · simp [primeToThree,f,g,h]
  have hsum : (∑' x, f x) = complexSeries z s :=
    (reflect_twice.toPerm reflectColumn).tsum_eq (weighted z s)
  refine ⟨(hf.sub hg).congr (fun x => (he x).symm), ?_⟩
  rw [tsum_congr he,hf.tsum_sub hg,hsum]
  exact congrArg (complexSeries z s - ·) (divisible_value hz hs)

/-- Extend multiplication by ω on the parity sublattice by the identity. -/
private def rotatePoint (x : ℤ × ℤ) : ℤ × ℤ :=
  if x.1 % 2 = x.2 % 2 then (-(x.1+3*x.2)/2,(x.1-x.2)/2) else x

private theorem rotate_thrice (x : ℤ × ℤ) :
    rotatePoint (rotatePoint (rotatePoint x)) = x := by
  by_cases h : x.1 % 2 = x.2 % 2
  · have h₁ : (rotatePoint x).1 = -(x.1+3*x.2)/2 ∧
        (rotatePoint x).2 = (x.1-x.2)/2 := by simp [rotatePoint,h]
    have h₂ : (rotatePoint x).1 % 2 = (rotatePoint x).2 % 2 := by omega
    have h₃ : (rotatePoint (rotatePoint x)).1 = (-x.1+3*x.2)/2 ∧
        (rotatePoint (rotatePoint x)).2 = (-x.1-x.2)/2 := by
      rw [rotatePoint,if_pos h₂]
      dsimp only
      omega
    rw [rotatePoint,if_pos (by omega)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · simp [rotatePoint,h]

private def rotation : Equiv.Perm (ℤ × ℤ) where
  toFun := rotatePoint
  invFun x := rotatePoint (rotatePoint x)
  left_inv := rotate_thrice
  right_inv := rotate_thrice

private theorem rotate_mass (s : ℝ) (x : ℤ × ℤ) : mass s (rotatePoint x) = mass s x := by
  by_cases h : x.1 % 2 = x.2 % 2
  · have hf : 2 * (rotatePoint x).1 = -(x.1+3*x.2) := by
      rw [rotatePoint,if_pos h]; dsimp only; omega
    have hg : 2 * (rotatePoint x).2 = x.1-x.2 := by
      rw [rotatePoint,if_pos h]; dsimp only; omega
    have he : (rotatePoint x).1^2 + 3*(rotatePoint x).2^2 = x.1^2 + 3*x.2^2 := by
      have hh := congrArg (fun m : ℤ => m^2) hf
      have hi := congrArg (fun m : ℤ => m^2) hg
      dsimp only at hh hi
      linarith
    have he' : ((rotatePoint x).1:ℝ)^2 + 3*((rotatePoint x).2:ℝ)^2 =
        (x.1:ℝ)^2 + 3*(x.2:ℝ)^2 := by exact_mod_cast he
    rw [mass,mass,he']
  · rw [rotatePoint,if_neg h]

private def sameParity (z : ℂ) (s : ℝ) (x : ℤ × ℤ) : ℂ :=
  if x.1 % 2 = x.2 % 2 then primeToThree z s x else 0

private theorem shift_exponent (hz : IsPrimitiveRoot z 3) (a b : ℤ)
    (h : 3 ∣ 1+a-b) : z * z^a = z^b := by
  obtain ⟨k,hk⟩ := h
  have h3 : z ^ (3:ℤ) = 1 := by exact_mod_cast hz.pow_eq_one
  have h0 := hz.ne_zero (by decide)
  calc
    _ = z^(1+a) := by rw [zpow_add₀ h0,zpow_one]
    _ = z^(b+3*k) := by rw [show 1+a = b+3*k by omega]
    _ = _ := by rw [zpow_add₀ h0,zpow_mul,h3,one_zpow,mul_one]

private theorem rotate_character (hz : IsPrimitiveRoot z 3) (s : ℝ) (x : ℤ × ℤ) :
    z * sameParity z s (rotatePoint x) = sameParity z s x := by
  by_cases h : x.1 % 2 = x.2 % 2
  · have h₁ : (rotatePoint x).1 = -(x.1+3*x.2)/2 ∧
        (rotatePoint x).2 = (x.1-x.2)/2 := by simp [rotatePoint,h]
    have h₂ : (rotatePoint x).1 % 2 = (rotatePoint x).2 % 2 := by omega
    have hm : (rotatePoint x).1 % 3 = x.1 % 3 := by omega
    rw [sameParity,if_pos h₂,sameParity,if_pos h,primeToThree,primeToThree]
    by_cases hm' : 3 ∣ x.1
    · rw [if_pos (by omega),if_pos hm',mul_zero]
    rw [if_neg (by omega),if_neg hm',weighted,weighted,reflect_mass,reflect_mass,rotate_mass,
      ← mul_assoc,shift_exponent hz]
    simp only [reflectColumn,hm]
    split <;> omega
  · rw [rotatePoint,if_neg h,sameParity,if_neg h,mul_zero]

/-- The sublattice of like parity contributes zero after reflection. -/
private theorem parity_zero (hz : IsPrimitiveRoot z 3) (s : ℝ) :
    ∑' x, sameParity z s x = 0 := by
  have he : z * (∑' x, sameParity z s x) = ∑' x, sameParity z s x := by
    conv_lhs => rw [← rotation.tsum_eq (sameParity z s),← tsum_mul_left]
    exact tsum_congr (rotate_character hz s)
  exact (mul_eq_zero.mp (show (z-1)*(∑' x, sameParity z s x) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))

private theorem split_point (z : ℂ) (s : ℝ) (x : ℤ × ℤ) :
    weight z x * (mass s x : ℂ) = primeToThree z s x - sameParity z s x := by
  by_cases hp : x.1 % 2 = x.2 % 2
  · simp [weight,sameParity,hp]
  by_cases h : 3 ∣ x.1
  · simp [weight,sameParity,primeToThree,h,hp]
  rw [weight,if_neg (by tauto),sameParity,if_neg hp,sub_zero,primeToThree,if_neg h,
    weighted,reflect_mass]
  by_cases hm : x.1 % 3 = 1
  · simp [reflectColumn,hm]
  · simp [reflectColumn,show x.1 % 3 = 2 by omega]

/-- Absolute convergence of the lattice series with the ideal character. -/
theorem character_summable (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (fun x => weight z x * (mass s x : ℂ)) := by
  apply Summable.of_norm_bounded (mass_summable hs)
  intro x
  by_cases h : 3 ∣ x.1 ∨ x.1 % 2 = x.2 % 2
  · simpa [weight,h] using mass_nonneg s x
  rw [weight,if_neg h]
  split <;> rw [norm_mul,norm_zpow,hz.norm'_eq_one (by decide),one_zpow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg s x)]

/-- The correction for 3 ∣ m is the entire difference between the
cubic lattice series and its ideal character part. -/
theorem character_identity (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    complexSeries z s =
      (∑' x, weight z x * (mass s x : ℂ)) +
      ↑(((3:ℝ)^(1-2*s)-(3:ℝ)^(-s))/2 * unweighted s) := by
  obtain ⟨hp,he⟩ := primeToThree_sum hz hs
  have hq : Summable (sameParity z s) := by
    apply Summable.of_norm_bounded hp.norm
    intro x
    unfold sameParity
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [tsum_congr (split_point z s),hp.tsum_sub hq,parity_zero hz,he,sub_zero,sub_add_cancel]

/-- The character sum is also the difference of the two form series. -/
theorem character_forms (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' x, weight z x * (mass s x : ℂ)) = ((Forms.seriesA s - Forms.seriesB s : ℝ) : ℂ) := by
  have he := (character_identity hz hs).symm.trans (Forms.theta_split hz hs)
  rw [Complex.ofReal_add] at he
  exact add_right_cancel he

open Filter Topology Real in
/-- The limit at one is the regulator term, before division by the
number of normalized generators of each ideal. -/
theorem character_limit (hz : IsPrimitiveRoot z 3) :
    Tendsto (fun s : ℝ => ∑' x, weight z x * (mass s x : ℂ)) (𝓝[>] 1)
      (𝓝 ((2*π/(3*√3)*log (1+alpha+alpha^2) : ℝ) : ℂ)) := by
  apply ((Complex.continuous_ofReal.tendsto _).comp Forms.difference_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (character_forms hz hs).symm

end
end Gauss.Cubic
