import BrownianGeometry.RegressionChain
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open MeasureTheory Set Real Topology Filter Metric Complex
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

/-! # The change of winding across one step

In coordinates in which the step goes to the right, the argument has
its cut on the far side of the starting point. The integer jump across
this cut records the contribution of the edge to a horizontal ray. -/

namespace Edge
variable {a b : ℂ}

def areaPair (a b : ℂ) := b.im * a.re - b.re * a.im

def defect (a b : ℂ) := arg (b / a) - (arg b - arg a)

private lemma coord_nonzero (h : a.im ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h rfl

private lemma defect_int (ha : a.im ≠ 0) (hb : b.im ≠ 0) :
    ∃ k : ℤ, defect a b = 2 * π * k := by
  apply Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
  rw [arg_div_coe_angle (coord_nonzero hb) (coord_nonzero ha), Real.Angle.coe_sub]

private lemma defect_bounded (ha : a.im ≠ 0) (hb : b.im ≠ 0)
    (lo : -(2*π) < defect a b) (hi : defect a b < 2*π) : defect a b = 0 := by
  obtain ⟨k,hk⟩ := defect_int ha hb
  have pos : 0 < 2 * π := by positivity
  have hl : (-1 : ℝ) < k := (mul_lt_mul_iff_right₀ pos).mp (by linarith)
  have hu : (k : ℝ) < 1 := (mul_lt_mul_iff_right₀ pos).mp (by linarith)
  have he : k = 0 := by
    have hl' : -1 < k := by exact_mod_cast hl
    have hu' : k < 1 := by exact_mod_cast hu
    omega
  simp [hk, he]

lemma defect_same (ha : a.im ≠ 0) (hb : b.im ≠ 0) (same : 0 < a.im ↔ 0 < b.im) :
    defect a b = 0 := by
  have l := neg_pi_lt_arg (b / a)
  have u := arg_le_pi (b / a)
  by_cases hp : 0 < a.im
  · have aa := arg_nonneg_iff.mpr hp.le
    have ab := arg_nonneg_iff.mpr (same.mp hp).le
    apply defect_bounded ha hb <;> unfold defect <;>
      linarith [arg_lt_pi_iff.mpr (Or.inr ha), arg_lt_pi_iff.mpr (Or.inr hb)]
  · have aa := arg_neg_iff.mpr (lt_of_le_of_ne (le_of_not_gt hp) ha)
    have ab := arg_neg_iff.mpr (lt_of_le_of_ne (le_of_not_gt (mt same.mpr hp)) hb)
    apply defect_bounded ha hb <;> unfold defect <;>
      linarith [neg_pi_lt_arg a, neg_pi_lt_arg b]

lemma defect_up (ha : 0 < a.im) (hb : b.im < 0) :
    defect a b = if 0 ≤ areaPair a b then 2 * π else 0 := by
  have l := neg_pi_lt_arg (b / a)
  have u := arg_le_pi (b / a)
  have aa := arg_nonneg_iff.mpr ha.le
  have ab := arg_neg_iff.mpr hb
  have hdiv : 0 ≤ arg (b / a) ↔ 0 ≤ areaPair a b := by
    rw [arg_nonneg_iff, div_im, ← sub_div, le_div_iff₀
      (normSq_pos.mpr (coord_nonzero ha.ne')),zero_mul]
    rfl
  split_ifs with h
  · have hδ := hdiv.mpr h
    obtain ⟨k,hk⟩ := defect_int ha.ne' hb.ne
    have pos : 0 < 2 * π := by positivity
    have hl : (0 : ℝ) < k := (mul_lt_mul_iff_right₀ pos).mp (by unfold defect at hk; linarith)
    have hu : (k : ℝ) < 2 := (mul_lt_mul_iff_right₀ pos).mp (by
      unfold defect at hk
      linarith [arg_le_pi a, neg_pi_lt_arg b, Real.pi_pos])
    have he : k = 1 := by
      have hl' : 0 < k := by exact_mod_cast hl
      have hu' : k < 2 := by exact_mod_cast hu
      omega
    simp [hk, he]
  · have hδ := lt_of_not_ge (mt hdiv.mp h)
    apply defect_bounded ha.ne' hb.ne <;> unfold defect <;>
      linarith [arg_le_pi a, neg_pi_lt_arg b, Real.pi_pos]

lemma defect_down (ha : a.im < 0) (hb : 0 < b.im) (hn : areaPair a b ≠ 0) :
    defect a b = if areaPair a b ≤ 0 then -(2 * π) else 0 := by
  have hi : (b / a).im ≠ 0 := by
    rw [div_im, ← sub_div]
    exact div_ne_zero hn (normSq_pos.mpr (coord_nonzero ha.ne)).ne'
  have he : defect a b = -defect b a := by
    unfold defect
    rw [← inv_div b a, arg_inv, if_neg (arg_lt_pi_iff.mpr (.inr hi)).ne]
    ring
  have e : areaPair b a = -areaPair a b := by unfold areaPair; ring
  simp only [he, defect_up hb ha, e, neg_nonneg]
  split <;> simp


lemma defect_diff {c d : ℂ} {k m n B r : ℝ} (hk : k ≠ 0) (hB : 0 < B) (hr : 0 < r)
    (ha : a.im = m * k) (hb : b.im = (m-B) * k) (hc : c.im = a.im) (hd : d.im = b.im)
    (hs : areaPair a b = (r - n) * (B * k)) (he : areaPair c d = -n * (B * k))
    (hma : a.im ≠ 0) (hmb : b.im ≠ 0) (hn : areaPair a b ≠ 0) (hn' : areaPair c d ≠ 0) :
    defect a b - defect c d =
      if m ∈ Icc 0 B ∧ n ∈ Icc 0 r then 2 * π * (k / |k|) else 0 := by
  have hm0 : m ≠ 0 := left_ne_zero_of_mul (ha ▸ hma : m * k ≠ 0)
  have hmB : m - B ≠ 0 := left_ne_zero_of_mul (hb ▸ hmb : (m - B) * k ≠ 0)
  have hn0 : n ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul (he ▸ hn' : -n * (B * k) ≠ 0))
  have hnr : r - n ≠ 0 := left_ne_zero_of_mul (hs ▸ hn : (r - n) * (B * k) ≠ 0)
  by_cases hm : m ∈ Icc 0 B
  · have pm := lt_of_le_of_ne hm.1 hm0.symm
    have nm := lt_of_le_of_ne (sub_nonpos.mpr hm.2) hmB
    rcases lt_or_gt_of_ne hk with neg | pos
    · have negB := mul_neg_of_pos_of_neg hB neg
      have na : a.im < 0 := ha.trans_lt (mul_neg_of_pos_of_neg pm neg)
      have pb : 0 < b.im := hb.symm ▸ mul_pos_of_neg_of_neg nm neg
      rw [defect_down na pb hn, defect_down (hc.trans_lt na) (show 0 < d.im by rwa [hd]) hn',
        hs, he, abs_of_neg neg, div_neg_eq_neg_div, div_self hk]
      simp only [mul_nonpos_iff, negB.le, not_le.mpr negB, and_false, or_false, and_true,
        hm, true_and, mem_Icc]
      split_ifs <;> first | linarith | (exfalso; grind)
    · have posB := mul_pos hB pos
      have pa : 0 < a.im := by rw [ha]; exact mul_pos pm pos
      have nb : b.im < 0 := hb.trans_lt (mul_neg_of_neg_of_pos nm pos)
      rw [defect_up pa nb, defect_up (show 0 < c.im by rwa [hc]) (hd.trans_lt nb),
        hs, he, abs_of_pos pos, div_self hk]
      simp only [mul_nonneg_iff, posB.le, not_le.mpr posB, and_false, or_false, and_true,
        hm, true_and, mem_Icc]
      split_ifs <;> first | linarith | (exfalso; grind)
  · have same : 0 < a.im ↔ 0 < b.im := by
      rw [ha, hb, mul_pos_iff, mul_pos_iff]
      simp only [mem_Icc] at hm
      grind
    rw [defect_same hma hmb same, defect_same (show c.im ≠ 0 by rwa [hc])
      (show d.im ≠ 0 by rwa [hd]) (by rwa [hc, hd])]
    simp [hm]

end Edge

end
end BrownianGeometry
