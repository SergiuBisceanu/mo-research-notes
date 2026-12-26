import Gauss.Absolute
import Gauss.FormSplit

/-!
The four lines modulo three partition the punctured lattice with an
extra multiplicity of three on their common intersection. Summing this
incidence identity produces a difference of two quadratic-form series
and the explicit contribution of the sublattice with 3 dividing m.
-/

namespace Gauss.Forms
open Real Gauss.Products
noncomputable section

/-- The diagonal form of discriminant -108. -/
def termA (s : ℝ) (x : ℤ × ℤ) := ((x.1:ℝ)^2 + 27*(x.2:ℝ)^2)^(-s)

/-- The other form, written with middle coefficient 2. -/
def termB (s : ℝ) (x : ℤ × ℤ) := (4*(x.1:ℝ)^2+2*x.1*x.2+7*(x.2:ℝ)^2)^(-s)

def seriesA (s : ℝ) := ∑' x, termA s x
def seriesB (s : ℝ) := ∑' x, termB s x

variable {s : ℝ} {z : ℂ}

private def restrict (s : ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P] (x : ℤ × ℤ) :=
  if P x then mass s x else 0

private theorem restrict_sum (s : ℝ) (P : ℤ × ℤ → Prop) [DecidablePred P]
    (g : ℤ × ℤ → ℤ × ℤ) (hg : Function.Injective g)
    (hi : ∀ x, P (g x)) (ho : ∀ y, P y → ∃ x, g x = y) :
    (∑' x, restrict s P x) = ∑' x, mass s (g x) := by
  have hh : Function.support (restrict s P) ⊆ Set.range g := by
    intro x h
    apply ho x
    by_contra hn
    exact h (if_neg hn)
  rw [← hg.tsum_eq hh]
  exact tsum_congr fun x => if_pos (hi x)

private theorem restrict_summable (hs : 1 < s) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    Summable (restrict s P) := by
  apply Summable.of_norm_bounded (mass_summable hs)
  intro x
  unfold restrict
  split
  · rw [norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)]
  · rw [norm_zero]
    exact mass_nonneg _ _

private def hor (x : ℤ × ℤ) := (x.1,3*x.2)
private def diag (x : ℤ × ℤ) := (x.1-2*x.2,x.1+x.2)
private def anti (x : ℤ × ℤ) := (x.1-2*x.2,-(x.1+x.2))

private theorem hor_injective : Function.Injective hor := by
  rintro ⟨m,r⟩ ⟨a,b⟩ h
  simp only [hor,Prod.mk.injEq] at h ⊢
  omega

private theorem diag_injective : Function.Injective diag :=
  Subtype.val_injective.comp diagonal.injective

private theorem anti_injective : Function.Injective anti := by
  rintro ⟨m,r⟩ ⟨a,b⟩ h
  simp only [anti,Prod.mk.injEq] at h ⊢
  omega

private theorem hor_mass (s : ℝ) (x : ℤ × ℤ) : mass s (hor x) = termA s x := by
  rw [mass_as_rpow,termA,hor]
  congr 1
  push_cast
  ring

private theorem diag_mass (s : ℝ) (x : ℤ × ℤ) : mass s (diag x) = termB s x := by
  rw [mass_as_rpow,termB,diag]
  congr 1
  push_cast
  ring

private theorem anti_mass (s : ℝ) (x : ℤ × ℤ) : mass s (anti x) = termB s x := by
  rw [mass_as_rpow,termB,anti]
  congr 1
  push_cast
  ring

theorem form_summable (hs : 1 < s) : Summable (termA s) ∧ Summable (termB s) :=
  ⟨((mass_summable hs).comp_injective hor_injective).congr (hor_mass s),
   ((mass_summable hs).comp_injective diag_injective).congr (diag_mass s)⟩

private theorem horizontal_value (s : ℝ) :
    (∑' x, restrict s (fun y => 3 ∣ y.2) x) = seriesA s := by
  rw [restrict_sum s _ hor hor_injective (fun x => dvd_mul_right 3 x.2) (by
    rintro ⟨m,r⟩ ⟨k,hk⟩
    exact ⟨(m,k),Prod.ext rfl hk.symm⟩)]
  exact tsum_congr (hor_mass s)

private theorem diagonal_value (s : ℝ) :
    (∑' x, restrict s (fun y => 3 ∣ y.1-y.2) x) = seriesB s := by
  have hi : ∀ x, 3 ∣ (diag x).1-(diag x).2 := by
    intro x
    simp only [diag]
    omega
  have ho : ∀ y : ℤ × ℤ, 3 ∣ y.1-y.2 → ∃ x, diag x = y := by
    intro y hy
    obtain ⟨x,hx⟩ := diagonal.surjective ⟨y,by omega⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  rw [restrict_sum s _ diag diag_injective hi ho]
  exact tsum_congr (diag_mass s)

private theorem antidiagonal_value (s : ℝ) :
    (∑' x, restrict s (fun y => 3 ∣ y.1+y.2) x) = seriesB s := by
  have hi : ∀ x, 3 ∣ (anti x).1+(anti x).2 := by
    intro x
    simp only [anti]
    omega
  have ho : ∀ y : ℤ × ℤ, 3 ∣ y.1+y.2 → ∃ x, anti x = y := by
    rintro ⟨m,r⟩ hy
    refine ⟨(-r-(-r-m)/3,(-r-m)/3),?_⟩
    simp only [anti,Prod.mk.injEq] at hy ⊢
    omega
  rw [restrict_sum s _ anti anti_injective hi ho]
  exact tsum_congr (anti_mass s)

private theorem vertical_value (s : ℝ) :
    (∑' x, restrict s (fun y => 3 ∣ y.1) x) = (3:ℝ)^(-s) * unweighted s := by
  let g := fun x : ℤ × ℤ => (3*x.2,x.1)
  have hg : Function.Injective g := by
    rintro ⟨m,r⟩ ⟨a,b⟩ h
    simp only [g,Prod.mk.injEq] at h ⊢
    omega
  rw [restrict_sum s _ g hg (fun x => dvd_mul_right 3 x.2) (by
    rintro ⟨m,r⟩ ⟨k,hk⟩
    exact ⟨(r,k),Prod.ext hk.symm rfl⟩),unweighted,← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [mass_as_rpow,mass_as_rpow,← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  dsimp only [g]
  push_cast
  ring

private theorem intersection_value (s : ℝ) :
    (∑' x, restrict s (fun y => 3 ∣ y.1 ∧ 3 ∣ y.2) x) =
      ((3:ℝ)^(-s))^2 * unweighted s := by
  let g := fun x : ℤ × ℤ => (3*x.1,3*x.2)
  have hg : Function.Injective g := by
    rintro ⟨m,r⟩ ⟨a,b⟩ h
    simp only [g,Prod.mk.injEq] at h ⊢
    omega
  rw [restrict_sum s _ g hg (fun x => ⟨dvd_mul_right 3 x.1,dvd_mul_right 3 x.2⟩) (by
    rintro ⟨m,r⟩ ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha.symm hb.symm⟩),unweighted,← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [mass_as_rpow,mass_as_rpow,sq ((3:ℝ)^(-s)),← Real.mul_rpow (by norm_num) (by norm_num),
    ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  dsimp only [g]
  push_cast
  ring


private theorem mass_incidence (s : ℝ) (x : ℤ × ℤ) :
    restrict s (fun y => 3 ∣ y.1) x + restrict s (fun y => 3 ∣ y.2) x +
      restrict s (fun y => 3 ∣ y.1-y.2) x + restrict s (fun y => 3 ∣ y.1+y.2) x =
    mass s x + 3*restrict s (fun y => 3 ∣ y.1 ∧ 3 ∣ y.2) x := by
  have he := congrArg (fun a : ℤ => (a:ℝ)*mass s x) (incidence x.1 x.2)
  dsimp only [I] at he
  push_cast at he
  simp only [add_mul,mul_assoc,ite_mul,one_mul,zero_mul] at he
  exact he

/-- Adding the four sublattice sums counts the origin residue class
three extra times. All five sums here are absolutely convergent. -/
theorem summed_incidence (hs : 1 < s) :
    seriesA s + (3:ℝ)^(-s)*unweighted s + 2*seriesB s =
      (1+3*((3:ℝ)^(-s))^2)*unweighted s := by
  have hv := restrict_summable hs (fun y => 3 ∣ y.1)
  have hh := restrict_summable hs (fun y => 3 ∣ y.2)
  have hd := restrict_summable hs (fun y => 3 ∣ y.1-y.2)
  have ha := restrict_summable hs (fun y => 3 ∣ y.1+y.2)
  have hi := restrict_summable hs (fun y => 3 ∣ y.1 ∧ 3 ∣ y.2)
  have he := tsum_congr (L := SummationFilter.unconditional _) (mass_incidence s)
  rw [((hv.add hh).add hd).tsum_add ha,(hv.add hh).tsum_add hd,hv.tsum_add hh,
    (mass_summable hs).tsum_add (hi.mul_left 3),tsum_mul_left,vertical_value,
    horizontal_value,diagonal_value,antidiagonal_value,intersection_value,
    ← unweighted] at he
  linear_combination he

private theorem character (hz : IsPrimitiveRoot z 3) (m : ℤ) :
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

/-- The horizontal sublattice is selected by conjugate weights. -/
theorem weighted_horizontal (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    complexSeries z s = ((3*seriesA s - unweighted s)/2 : ℝ) := by
  let f := restrict s (fun y => 3 ∣ y.2)
  have hf : Summable f := restrict_summable hs _
  have ht := weighted_summable hz hs
  have hn : Summable (fun x => weighted z s (-x)) := ht.comp_injective neg_injective
  have hmain (x : ℤ × ℤ) :
      weighted z s x + weighted z s (-x) = ((3*f x - mass s x:ℝ):ℂ) := by
    have he : mass s (-x) = mass s x := by simp [mass]
    rw [weighted,weighted,he,← add_mul]
    change (z^x.2 + z^(-x.2))*_ = _
    rw [character hz]
    unfold f restrict
    split <;> push_cast <;> ring
  have he := tsum_congr (L := SummationFilter.unconditional _) hmain
  have hn' : (∑' x, weighted z s (-x)) = (∑' x, weighted z s x) :=
    (Equiv.neg (ℤ × ℤ)).tsum_eq (weighted z s)
  rw [ht.tsum_add hn,hn',← Complex.ofReal_tsum,(hf.mul_left 3).tsum_sub (mass_summable hs),
    tsum_mul_left,show (∑' x, f x) = seriesA s from horizontal_value s,
    ← unweighted,← complexSeries] at he
  push_cast at he ⊢
  linear_combination he/2

/-- An elementary decomposition of S(s), separating the term with
the unweighted sum from a difference of forms of discriminant -108. -/
theorem theta_split (hz : IsPrimitiveRoot z 3) (hs : 1 < s) :
    complexSeries z s = (seriesA s - seriesB s +
      ((3:ℝ)^(1-2*s) - (3:ℝ)^(-s))/2 * unweighted s : ℝ) := by
  have hh : (3:ℝ)^(1-2*s) = 3*((3:ℝ)^(-s))^2 := by
    rw [show 1-2*s = 1+(-s + -s) by ring,Real.rpow_add (by norm_num : (0:ℝ)<3),
      Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_one,sq]
  rw [weighted_horizontal hz hs,hh,separate (summed_incidence hs)]

end
end Gauss.Forms
