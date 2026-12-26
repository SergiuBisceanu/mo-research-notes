import Mathlib
/-! An elementary comparison of the two forms of discriminant -108.
Separate from the analytic passage via Dirichlet series. -/
namespace Gauss.Forms

def Q (m r : ℤ) := m^2+3*r^2
def B (x y : ℤ) := 4*x^2+2*x*y+7*y^2
def I (n : ℤ) : ℤ := if 3 ∣ n then 1 else 0

theorem incidence (m r : ℤ) :
    I m + I r + I (m-r) + I (m+r) = 1+3*(if 3 ∣ m ∧ 3 ∣ r then 1 else 0) := by
  unfold I
  have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have k : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases h with h|h|h <;> rcases k with k|k|k <;> split_ifs <;> omega

theorem shapes (x y : ℤ) :
    Q (3*x) y = 3*Q y x ∧ Q (3*x) (3*y) = 9*Q x y ∧
    Q (x-2*y) (x+y) = B x y ∧ Q (x-2*y) (-(x+y)) = B x y := by
  simp only [Q,B]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def diagonal : (ℤ × ℤ) ≃ {p : ℤ × ℤ // 3 ∣ p.2-p.1} where
  toFun p := ⟨(p.1-2*p.2,p.1+p.2), by dsimp; omega⟩
  invFun u := (u.val.2-(u.val.2-u.val.1)/3,(u.val.2-u.val.1)/3)
  left_inv := by
    rintro ⟨a,b⟩
    ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    apply Subtype.ext
    dsimp at *
    ext <;> dsimp <;> omega

theorem separate {a b z w : ℝ} (h : a+w*z+2*b = (1+3*w^2)*z) :
    (3*a-z)/2 = a-b + (3*w^2-w)/2*z := by linear_combination h/2

end Gauss.Forms
