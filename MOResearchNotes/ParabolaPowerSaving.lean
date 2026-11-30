import MOResearchNotes.ParabolaRatios
import MOResearchNotes.ParabolaDivisors

/-! # A power-saving bound for repeated parabola crossings

The cutoff L leaves at most 4n⁴/L translated exceptions. The good gaps use
at most 10L⁵ ratios and integers of size at most 24L⁶n². The elementary
signed-divisor bound suffices once n dominates L²⁴.
-/
namespace MOResearchNotes.ParabolaPowerSaving
open MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaSieve
open MOResearchNotes.ParabolaDivisors
open Filter Asymptotics
open scoped Topology

private def cutoffConstant : ℕ := (8*64^8)*24*1000

private lemma choice_le (L : ℕ) (hL : 0 < L) :
    (4*L^3+1)*(L^2+1) ≤ 10*L^5 := by
  have ha : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
  have hb : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  calc _ ≤ (5*L^3)*(2*L^2) := Nat.mul_le_mul (by omega) (by omega)
       _ = _ := by ring

private lemma height_le (L : ℕ) (hL : 0 < L) :
    4*(2*L^3)*(L^2+2*L^3) ≤ 24*L^6 := by
  have h : L^2 ≤ L^3 := Nat.pow_le_pow_right hL (by omega)
  calc _ ≤ 4*(2*L^3)*(3*L^3) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring

private lemma divisor_cutoff (L n : ℕ) (hL : 0 < L) (hn : cutoffConstant*L^24 ≤ n) :
    (8*64^8)*(4*(2*L^3)*(L^2+2*L^3))*(10*L^6)^3 ≤ n := by
  calc _ ≤ (8*64^8)*(24*L^6)*(10*L^6)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (height_le L hL))
       _ = cutoffConstant*L^24 := by unfold cutoffConstant; ring
       _ ≤ n := hn

private lemma combine (D n L : ℕ) (hL : 0 < L)
    (bound : D ≤ n*(badGaps n L).card +
      ((4*L^3+1)*(L^2+1))*n^3*(n/(10*L^6))) :
    D*L ≤ 5*n^4 := by
  let Q := 10*L^6
  have HC : ((4*L^3+1)*(L^2+1))*L ≤ Q :=
    (Nat.mul_le_mul_right L (choice_le L hL)).trans_eq (by dsimp [Q];ring)
  have HI : ((4*L^3+1)*(L^2+1))*L*(n/Q) ≤ n := by
    calc _ ≤ Q*(n/Q) := Nat.mul_le_mul_right _ HC
         _ ≤ n := by simpa [mul_comm] using Nat.div_mul_le_self n Q
  calc D*L ≤ (n*(badGaps n L).card+((4*L^3+1)*(L^2+1))*n^3*(n/Q))*L :=
          Nat.mul_le_mul_right L bound
       _ = n*((badGaps n L).card*L) + (((4*L^3+1)*(L^2+1))*L*(n/Q))*n^3 := by ring
       _ ≤ n*(4*n^3) + n*n^3 := Nat.add_le_add (Nat.mul_le_mul_left n (badGaps_bound n L hL))
          (Nat.mul_le_mul_right _ HI)
       _ = _ := by ring

/-- Choose a cutoff at the twenty-fourth root of n, absorbing the divisor
bound's absolute constant. -/
private lemma choose_cutoff (n : ℕ) (hn : cutoffConstant ≤ n) :
    ∃ L : ℕ, 0<L ∧ cutoffConstant*L^24 ≤ n ∧ n ≤ (2*cutoffConstant*L)^24 := by
  have hC : 1 ≤ cutoffConstant := by decide
  let P (l : ℕ) := cutoffConstant*l^24 ≤ n
  let L := Nat.findGreatest P (n+1)
  have hp : P 1 := by simpa [P] using hn
  have hL : 1 ≤ L := Nat.le_findGreatest (by omega) hp
  have hlow : cutoffConstant*L^24 ≤ n := Nat.findGreatest_spec (by omega : 1≤n+1) hp
  have lepow := Nat.le_self_pow (by decide : 24 ≠ 0) L
  have hLowL : L ≤ n := lepow.trans ((Nat.le_mul_of_pos_left _ hC).trans hlow)
  have high : n < cutoffConstant*(L+1)^24 := by
    exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (k := L+1)
      (Nat.lt_succ_self L) (by omega : L+1 ≤ n+1))
  refine ⟨L,hL,hlow,high.le.trans ?_⟩
  calc cutoffConstant*(L+1)^24 ≤ cutoffConstant^24*(2*L)^24 :=
          Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left (by omega) 24)
       _ = (2*cutoffConstant*L)^24 := by rw [←mul_pow]; ring

private lemma real_bound {D n L : ℕ} (hn : 0 < n)
    (ds : D*L ≤ 5*n^4) (scale : n ≤ (2*cutoffConstant*L)^24) :
    (D:ℝ) ≤ (10*cutoffConstant:ℝ)*(n:ℝ)^(95/24:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have root : (n:ℝ)^(1/24:ℝ) ≤ (2*cutoffConstant*L:ℝ) := by
    rw [one_div]
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ)<24)).mpr
    rw [show (24:ℝ) = (24:ℕ) by norm_num,Real.rpow_natCast]
    exact_mod_cast scale
  have dreal : (D:ℝ)*L ≤ 5*(n:ℝ)^4 := by exact_mod_cast ds
  have rootpos : (0:ℝ) < (n:ℝ)^(1/24:ℝ) := Real.rpow_pos_of_pos hn' _
  apply (le_of_mul_le_mul_right ?_ rootpos)
  calc (D:ℝ)*(n:ℝ)^(1/24:ℝ) ≤ D*(2*cutoffConstant*L:ℝ) :=
          mul_le_mul_of_nonneg_left root (by positivity)
       _ = (2*cutoffConstant:ℝ)*((D:ℝ)*L) := by ring
       _ ≤ (2*cutoffConstant:ℝ)*(5*(n:ℝ)^4) :=
          mul_le_mul_of_nonneg_left dreal (by positivity)
       _ = (10*cutoffConstant:ℝ)*(n:ℝ)^(95/24:ℝ)*(n:ℝ)^(1/24:ℝ) := by
          rw [mul_assoc (10*cutoffConstant:ℝ),←Real.rpow_add hn']
          norm_num
          ring


/-- For every positive integer L beyond its explicit threshold n ≥ C L²⁴,
the loss is at most 5n⁴/L. -/
theorem finite_power_saving (n L : ℕ) (hL : 0 < L)
    (hn : ((8*64^8)*24*1000)*L^24 ≤ n) :
    (n.choose 4-(points n).card)*L ≤ 5*n^4 := by
  let Q := 10*L^6
  apply combine _ n L hL
  apply ParabolaRatios.finite_bound n L (n/Q) signedDivisors
    (fun _ _ hm hf => mem_signed hm hf)
  intro m _ hm
  exact divisor_budget _ Q n (by dsimp [Q]; positivity) (divisor_cutoff L n hL hn) m hm

/-- An elementary power saving for the actual intersection count, requiring
no arithmetic estimate for rational points on the Segre cubic. -/
theorem elementary_power_saving :
    (fun n : ℕ => (n.choose 4:ℝ)-(points n).card) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(95/24:ℝ)) := by
  apply IsBigO.of_bound (10*cutoffConstant)
  filter_upwards [eventually_ge_atTop cutoffConstant] with n hn
  obtain ⟨L,hL,hgood,hscale⟩ := choose_cutoff n hn
  have hn' : 0<n := lt_of_lt_of_le (by decide : 0<cutoffConstant) hn
  have ds := finite_power_saving n L hL hgood
  have real := real_bound hn' ds hscale
  rw [Nat.cast_sub (count_le n)] at real
  have pos : 0 ≤ (n.choose 4:ℝ) - (points n).card :=
    sub_nonneg.mpr (by exact_mod_cast count_le n)
  simpa only [Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (Real.rpow_nonneg
    (Nat.cast_nonneg n) (95/24:ℝ))] using real

end MOResearchNotes.ParabolaPowerSaving
