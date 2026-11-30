import MOResearchNotes.ParabolaRatios
import MOResearchNotes.ParabolaDivisors

/-! # The asymptotic number of distinct diagonal intersections

The elementary proof is independent of the estimate on the Segre cubic.
First fix a denominator cutoff L. The discarded triples have density O(1/L).
The divisor bound makes the contribution of the remaining triples arbitrarily
small as n grows. Finally let L grow. -/
namespace MOResearchNotes.ParabolaAsymptotic
open MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaSieve
open MOResearchNotes.ParabolaRatios MOResearchNotes.ParabolaDivisors
open Filter Asymptotics
open scoped Asymptotics

theorem eventual_bound (L : ℕ) (hL : 0<L) :
    ∀ᶠ n : ℕ in atTop, (n.choose 4-(points n).card)*L ≤ 5*n^4 := by
  let Q := L * choices L
  have hc : 0<choices L := by unfold choices; positivity
  have hQ : 0<Q := Nat.mul_pos hL hc
  filter_upwards [eventually_ge_atTop ((8*64^8)*height L*Q^3)] with n hn
  have count := finite_bound n L (n/Q) signedDivisors (fun _ _ h h' => mem_signed h h')
    (fun m _ hm => divisor_budget (height L) Q n hQ hn m hm)
  have bad := badGaps_bound n L hL
  have good : n/Q*Q ≤ n := Nat.div_mul_le_self _ _
  calc (n.choose 4-(points n).card)*L ≤
          (n*(badGaps n L).card + choices L*n^3*(n/Q))*L := Nat.mul_le_mul_right _ count
       _ = n*((badGaps n L).card*L) + n^3*(n/Q*Q) := by dsimp [Q]; ring
       _ ≤ n*(4*n^3) + n^3*n := Nat.add_le_add (Nat.mul_le_mul_left _ bad) (Nat.mul_le_mul_left _ good)
       _ = 5*n^4 := by ring

theorem little_o_loss :
    (fun n : ℕ => (n.choose 4 : ℝ) - (points n).card) =o[atTop] (fun n : ℕ => (n:ℝ)^4) := by
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨L,hLt⟩ := exists_nat_gt (5/c)
  have hL : 0<L := by exact_mod_cast (lt_trans (by positivity : 0 < 5/c) hLt)
  have hLc : (5:ℝ) ≤ c*L := by
    have := (div_lt_iff₀ hc).mp hLt
    linarith
  filter_upwards [eventual_bound L hL] with n hn
  have hnon := count_le n
  have h : ((n.choose 4:ℝ)-(points n).card)*L ≤ 5*(n:ℝ)^4 := by
    rw [← Nat.cast_sub hnon]
    exact_mod_cast hn
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnon) : 0 ≤ (n.choose 4:ℝ)-(points n).card),
      abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hL : (0:ℝ)<L)
  calc ((n.choose 4:ℝ)-(points n).card)*L ≤ 5*(n:ℝ)^4 := h
       _ ≤ (c*L)*(n:ℝ)^4 := mul_le_mul_of_nonneg_right hLc (by positivity)
       _ = c*(n:ℝ)^4*L := by ring

/-- The subquestion on consecutive points of the integer parabola, with no
analytic counting hypothesis. -/
theorem intersection_asymptotic :
    (fun n : ℕ => ((points n).card:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)^4/24) := by
  have hf := (little_o_loss.const_mul_right (c:=(24:ℝ)⁻¹) (by norm_num)).congr_right
    (show ∀ n : ℕ, _ = (n:ℝ)^4/24 by intro n;ring)
  have hc : (fun n : ℕ => (n.choose 4:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)^4/24) := by
    simpa only [show (4:ℕ).factorial=24 by decide,Nat.cast_ofNat] using isEquivalent_choose 4
  have h := hc.sub_isLittleO hf
  convert h using 1
  ext n; simp

end MOResearchNotes.ParabolaAsymptotic
