import Gauss.Optimal
import Gauss.Correction
import Gauss.Envelope

/-!
The three leading errors have constant spread on the unit circle.
A single phase gives a quantitative lower bound for all affine weights.
-/

open Real Gauss.Correction Gauss.Optimal
noncomputable section
namespace Gauss.Harmonic

def e1 (c s : ℝ) := H c s + 3*(3*c-√3*s)
def e2 (c s : ℝ) := H c s + 3*(2*√3*s)
def e3 (c s : ℝ) := H c s + 3*(-3*c-√3*s)

theorem first {c s : ℝ} (h : c^2+s^2 = 1) : e1 c s = J c s := by
  simpa only [R, h, mul_one, e1] using cubic_remainder c s

theorem mean (c s : ℝ) : (e1 c s + e2 c s + e3 c s)/3 = H c s := by
  unfold e1 e2 e3
  ring

theorem constant_spread {c s : ℝ} (h : c^2+s^2 = 1) :
    spread (e1 c s) (e2 c s) (e3 c s) = 486 := by
  have hr : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold spread e1 e2 e3
  linear_combination 486*h + 162*s^2*hr

theorem phase_bound {c s p q r : ℝ} (h : c^2+s^2 = 1) (hw : p+q+r = 1) :
    H c s ^ 2 + 27*spread p q r ≤ worst p q r (e1 c s) (e2 c s) (e3 c s) 0 ^ 2 := by
  have ht := quantitative hw (e1 c s) (e2 c s) (e3 c s) 0
  rw [mean, sub_zero, constant_spread h] at ht
  linarith only [ht]

/-- At a phase attaining the positive maximum of H, unequal weights
increase the squared worst error by at least 27 times their spread. -/
theorem sharp_phase :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧ H c s = 2*√3 ∧ ∀ p q r : ℝ, p+q+r = 1 →
      12 + 27*spread p q r ≤ worst p q r (e1 c s) (e2 c s) (e3 c s) 0 ^ 2 := by
  have ht : (2*√3)^2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨c,s,h,he⟩ := (H_range 1 (2*√3)).mpr (by rw [ht]; norm_num)
  refine ⟨c,s,h,he,?_⟩
  intro p q r hw
  have hb := phase_bound (c := c) (s := s) h hw
  rw [he,ht] at hb
  exact hb

end Gauss.Harmonic
