import Gauss.Bridge
import Gauss.Bearings
import Gauss.FortyOne
/-! Additional concrete comparisons. The integer identity does not assert
that a particular historical table was correctly deciphered. -/
namespace Gauss.Comparisons
open Gauss.Descent Gauss.Bridge

set_option maxRecDepth 10000 in
theorem factored :
    mul 41 FortyOne.U (row 41 ⟨5,-1,0⟩ 42) =
      scale (3^10) (mul 41 (row 41 ⟨7,1,0⟩ 12) (row 41 ⟨2,1,0⟩ 21)) := by
  decide +kernel

/-- The signed difference of the errors squared has the sign of
(a-b)(a+b-2α). Cubing a+b compares it with 2α exactly. -/
def wins (a b : ℚ) : Prop := (a-b)*((a+b)^3-16) < 0

instance (a b : ℚ) : Decidable (wins a b) := by unfold wins; infer_instance

def estimates (j : ℕ) : ℚ × ℚ × ℚ :=
  let x := row 2 ⟨1,1,1⟩ j
  let A : ℚ := x.c
  let B : ℚ := x.b
  let C : ℚ := x.a
  let G := (B/A + C/B + 2*A/C)/3
  let l := 1/(18*A*B*C)
  (G-1/(9*B*C^2),G*(1-l),G/(1+l))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem comparison :
    ((List.range 13).map (fun i => estimates (i+1))).all
      (fun p => decide (wins p.2.1 p.1)) = true ∧
    wins (estimates 14).1 (estimates 14).2.1 ∧
    wins (estimates 14).1 (estimates 14).2.2 := by decide +kernel

theorem wins_iff (a b : ℚ) {α : ℝ} (hα : α^3 = 2) :
    wins a b ↔ |(a : ℝ)-α| < |(b : ℝ)-α| := by
  have hc : wins a b ↔ ((a:ℝ)-b)*(((a:ℝ)+b)^3-16) < 0 := by
    unfold wins
    norm_cast
  have he : (2*α)^3 = 16 := by rw [mul_pow,hα]; norm_num
  have ho : Odd 3 := by decide
  rw [hc, ← he, ← sq_lt_sq,
    ← sub_neg (a := ((a:ℝ)-α)^2) (b := ((b:ℝ)-α)^2),show ((a:ℝ)-α)^2-((b:ℝ)-α)^2 = (a-b)*(a+b-2*α) by ring]
  simp only [mul_neg_iff, sub_pos, sub_neg, ho.pow_lt_pow]

open Gauss.Bearings
theorem repeated_factor :
    norm 41 (state 3) = 2 ∧
    mul 41 (state 3) (state 12) = state 15 ∧
    mul 41 (state 3) (state 17) = state 20 ∧
    mul 41 (state 12) margin = scale (-6) (state 17) ∧
    mul 41 (state 5) ⟨-8,-1,1⟩ = scale 12 (state 6) := by
  decide +kernel

end Gauss.Comparisons
