import Gauss.Cutoff

/-!
For real s > 1 the original complex sum over the punctured lattice
converges absolutely. Pairing its columns then gives the continuous
extension already computed by symmetric truncation.
-/

namespace Gauss.Products
open Filter Topology Real

noncomputable section

/-- At the origin the value is zero for every positive exponent. -/
def mass (s : ℝ) (x : ℤ × ℤ) : ℝ :=
  (1 / ((x.1:ℝ)^2 + 3*(x.2:ℝ)^2)) ^ s

def weighted (z : ℂ) (s : ℝ) (x : ℤ × ℤ) : ℂ := z^x.2 * (mass s x : ℂ)

def complexSeries (z : ℂ) (s : ℝ) : ℂ := ∑' x : ℤ × ℤ, weighted z s x

def unweighted (s : ℝ) : ℝ := ∑' x : ℤ × ℤ, mass s x

variable {s : ℝ} {z : ℂ}

theorem mass_origin (hs : 0 < s) : mass s (0,0) = 0 := by
  simp [mass,Real.zero_rpow hs.ne']

theorem mass_nonneg (s : ℝ) (x : ℤ × ℤ) : 0 ≤ mass s x := by
  unfold mass
  positivity

theorem mass_as_rpow (s : ℝ) (x : ℤ × ℤ) :
    mass s x = ((x.1:ℝ)^2 + 3*(x.2:ℝ)^2) ^ (-s) := by
  rw [mass,one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]

private def size (m : ℤ) := if m = 0 then (1:ℝ) else |(m:ℝ)|

private theorem size_pos (m : ℤ) : 0 < size m := by
  unfold size
  split
  · norm_num
  · positivity

private theorem size_summable (hs : 1 < s) : Summable (fun m => size m ^ (-s)) := by
  have he : Summable (fun m : ℤ => if m = 0 then (1:ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    simp at hm
    exact if_neg hm
  refine ((Real.summable_abs_int_rpow hs).add he).congr ?_
  intro m
  by_cases hm : m = 0
  · simp [hm,size,Real.zero_rpow (show -s ≠ 0 by linarith)]
  · simp [hm,size]

private theorem size_le (m : ℤ) (hm : m ≠ 0) : |(m:ℝ)| ≤ (m:ℝ)^2 := by
  have h : 1 ≤ |(m:ℝ)| := by
    have hu : 1 ≤ |m| := by
      have hh := abs_pos.mpr hm
      omega
    exact_mod_cast hu
  nlinarith [sq_abs (m:ℝ)]

private theorem mass_bound (hs : 1 < s) (x : ℤ × ℤ) :
    mass s x ≤ size x.1 ^ (-s) * size x.2 ^ (-s) := by
  rcases x with ⟨m,r⟩
  by_cases h : m = 0 ∧ r = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [mass_origin (by linarith)]
    simp [size]
  have hm := size_pos m
  have hr := size_pos r
  rw [mass_as_rpow,← Real.mul_rpow hm.le hr.le]
  apply Real.rpow_le_rpow_of_nonpos (mul_pos hm hr) _ (by linarith)
  dsimp only [size]
  by_cases h₁ : m = 0
  · have h₂ : r ≠ 0 := fun h₂ => h ⟨h₁,h₂⟩
    rw [if_pos h₁,if_neg h₂]
    nlinarith [size_le r h₂,sq_nonneg (m:ℝ)]
  by_cases h₂ : r = 0
  · rw [if_pos h₂,if_neg h₁]
    nlinarith [size_le m h₁,sq_nonneg (r:ℝ)]
  rw [if_neg h₁,if_neg h₂]
  nlinarith [sq_nonneg (|(m:ℝ)|-|(r:ℝ)|),sq_abs (m:ℝ),sq_abs (r:ℝ)]

/-- A product of two p-series bounds the mass, with a value of one
substituted at zero in each one-dimensional majorant. -/
theorem mass_summable (hs : 1 < s) : Summable (mass s) := by
  have hp : (0 : ℤ → ℝ) ≤ fun m => size m ^ (-s) :=
    fun m => Real.rpow_nonneg (size_pos m).le _
  exact Summable.of_nonneg_of_le (mass_nonneg s) (mass_bound hs)
    ((size_summable hs).mul_of_nonneg (size_summable hs) hp hp)

theorem weighted_norm (hz : IsPrimitiveRoot z 3) (s : ℝ) (x : ℤ × ℤ) :
    ‖weighted z s x‖ = mass s x := by
  rw [weighted,norm_mul,norm_zpow,hz.norm'_eq_one (by decide),one_zpow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)]

theorem absolute_summable (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (fun x => ‖weighted z s x‖) :=
  (mass_summable hs).congr fun x => (weighted_norm hz s x).symm

theorem weighted_summable (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (weighted z s) := (absolute_summable hz hs).of_norm

theorem column_value (hz : IsPrimitiveRoot z 3) (hs : 1 < s) (m : ℤ) :
    (∑' r : ℤ, weighted z s (m,r)) = (column m s : ℂ) := by
  have hp (i : ℕ) :
      weighted z s (m,↑(i+1:ℕ)) + weighted z s (m,-↑(i+1:ℕ)) =
        ↑(2*wt (i+1)*ray m i ^ s : ℝ) := by
    simp only [weighted,mass,Int.cast_neg,neg_sq,← add_mul,zpow_natCast,
      pair_weight hz,Complex.ofReal_mul,Complex.ofReal_ofNat,ray]
    push_cast
    rfl
  have h0 : weighted z s (m,0) = ((axis m ^ s:ℝ):ℂ) := by
    simp [weighted,mass,axis]
  have hm := (weighted_summable hz hs).prod_factor m
  have he := tsum_nat_add_neg hm
  rw [hm.nat_add_neg.tsum_eq_zero_add] at he
  simp only [Nat.cast_zero,neg_zero,h0,hp,← Complex.ofReal_tsum] at he
  rw [column,Complex.ofReal_add]
  linear_combination -he

/-- Fubini applied only inside the half-line of absolute convergence. -/
theorem complexSeries_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    complexSeries z s = (realSeries s : ℂ) := by
  rw [complexSeries,(weighted_summable hz hs).tsum_prod,realSeries,Complex.ofReal_tsum]
  exact tsum_congr (column_value hz hs)

/-- The right limit of the absolutely convergent complex double sum
equals the symmetric value at exponent one. -/
theorem complex_right_value (hz : IsPrimitiveRoot z 3) :
    Tendsto (complexSeries z) (𝓝[>] 1) (𝓝 (result:ℂ)) := by
  have ht := right_value.mono_left (nhdsWithin_mono _ (Set.Ioi_subset_Ici_self (a := (1:ℝ))))
  apply ((Complex.continuous_ofReal.tendsto _).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (complexSeries_eq hz hs).symm


/-- The companion series, with the weight on the first coordinate. -/
def swapped (z : ℂ) (s : ℝ) (x : ℤ × ℤ) := z^x.1 * (mass s x : ℂ)

theorem swapped_summable (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    Summable (swapped z s) := by
  apply Summable.of_norm_bounded (mass_summable hs)
  intro x
  rw [swapped,norm_mul,norm_zpow,hz.norm'_eq_one (by decide),one_zpow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)]

private def thirds (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) := if 3 ∣ x.1 then f x else 0

private theorem thirds_summable {f : ℤ × ℤ → ℂ} (hf : Summable f) : Summable (thirds f) := by
  apply Summable.of_norm_bounded hf.norm
  intro x
  unfold thirds
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private theorem thirds_sum (f : ℤ × ℤ → ℂ) :
    ∑' x, thirds f x = ∑' x : ℤ × ℤ, f (3*x.2,x.1) := by
  let g := fun x : ℤ × ℤ => (3*x.2,x.1)
  have hg : Function.Injective g := by
    rintro ⟨m,r⟩ ⟨a,b⟩ h
    simp only [g,Prod.mk.injEq] at h ⊢
    omega
  have hh : Function.support (thirds f) ⊆ Set.range g := by
    rintro ⟨m,r⟩ h
    have hm : 3 ∣ m := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨k,rfl⟩ := hm
    exact ⟨(r,k),rfl⟩
  rw [← hg.tsum_eq hh]
  exact tsum_congr fun x => if_pos (dvd_mul_right 3 x.2)

private theorem third_mass (s : ℝ) (x : ℤ × ℤ) :
    mass s (3*x.2,x.1) = (3:ℝ)^(-s) * mass s x := by
  rw [mass_as_rpow,mass_as_rpow,← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  push_cast
  ring

private theorem third_character (hz : IsPrimitiveRoot z 3) (m : ℤ) :
    z^m + z^(-m) = (if 3 ∣ m then (3:ℂ) else 0) - 1 := by
  have h (a : ℕ) :
      z^(a:ℤ)+z^(-(a:ℤ)) = (if (3:ℤ) ∣ (a:ℤ) then (3:ℂ) else 0) - 1 := by
    rw [zpow_natCast,pair_weight hz,wt]
    have hh : (3:ℤ) ∣ (a:ℤ) ↔ 3 ∣ a := by exact_mod_cast Iff.rfl
    by_cases ha : 3 ∣ a
    · rw [if_pos ha,if_pos (hh.mpr ha)]
      norm_num
    · rw [if_neg ha,if_neg (mt hh.mp ha)]
      norm_num
  obtain ⟨a,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · exact h a
  · simp only [neg_neg,dvd_neg]
    rw [add_comm]
    exact h a

/-- Pairing opposite points and interchanging the coordinates gives
the companion sum explicitly as a multiple of the untwisted sum. -/
theorem swapped_value (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' x, swapped z s x) = (((3:ℝ)^(1-s)-1)/2 * unweighted s : ℝ) := by
  let f := fun x => (mass s x : ℂ)
  have hf : Summable f := Complex.summable_ofReal.mpr (mass_summable hs)
  have ht := swapped_summable hz hs
  have hn : Summable (fun x => swapped z s (-x)) := ht.comp_injective neg_injective
  have hmain (x : ℤ × ℤ) :
      swapped z s x + swapped z s (-x) = 3*thirds f x - f x := by
    have he : mass s (-x) = mass s x := by simp [mass]
    rw [swapped,swapped,he,← add_mul]
    change (z^x.1 + z^(-x.1))*_ = _
    rw [third_character hz,thirds]
    unfold f
    split <;> ring
  have he := tsum_congr (L := SummationFilter.unconditional _) hmain
  have hn' : (∑' x, swapped z s (-x)) = (∑' x, swapped z s x) :=
    (Equiv.neg (ℤ × ℤ)).tsum_eq (swapped z s)
  have hs₁ : ∑' x, f x = (unweighted s:ℂ) := (Complex.ofReal_tsum _).symm
  have hs₂ : ∑' x, thirds f x = ((3:ℝ)^(-s) * unweighted s : ℝ) := by
    rw [thirds_sum,Complex.ofReal_mul,← hs₁]
    simp only [f,third_mass,Complex.ofReal_mul,tsum_mul_left]
  rw [ht.tsum_add hn,hn',((thirds_summable hf).mul_left 3).tsum_sub hf,
    tsum_mul_left,hs₁,hs₂] at he
  rw [sub_eq_add_neg (1:ℝ),Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one]
  push_cast at he ⊢
  linear_combination he/2

/-- The entire contribution from 3 ∣ m to the original weighted
lattice sum, including the coefficient of Z(s) in the class formula. -/
theorem divisible_value (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    (∑' x : ℤ × ℤ, if 3 ∣ x.1 then weighted z s x else 0) =
      (((3:ℝ)^(1-2*s) - (3:ℝ)^(-s))/2 * unweighted s : ℝ) := by
  have hf (x : ℤ × ℤ) : weighted z s (3*x.2,x.1) = ((3:ℝ)^(-s):ℝ) * swapped z s x := by
    rw [weighted,swapped,third_mass,Complex.ofReal_mul]
    ring
  change (∑' x, thirds (weighted z s) x) = _
  rw [thirds_sum]
  simp_rw [hf]
  rw [tsum_mul_left,swapped_value hz hs,← Complex.ofReal_mul,
    show 1-2*s = -s+(1-s) by ring,Real.rpow_add (by norm_num : (0:ℝ)<3)]
  congr 1
  ring

end
end Gauss.Products
