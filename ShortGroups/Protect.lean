import ShortGroups.Arithmetic
/-! An expression is evaluated on arbitrary register contents during
specialization. Cap each shift, even off the intended input domain. -/
namespace ShortGroups.Arithmetic
open OAI.SourceBurnside.Structured.Device
abbrev Expr := Formula (Fin 7)

namespace Expr

def limit : Expr := .add (.mul (.constant 10000) (.read 2)) (.read 1)

def bound (v : Fin 7 → ℕ) := 10000 * v 2 + v 1

noncomputable def protect : Expr → Expr
  | .read i => .read i
  | .constant a => .constant a
  | .add a b => .add (protect a) (protect b)
  | .sub a b => .sub (protect a) (protect b)
  | .mul a b => .mul (protect a) (protect b)
  | .div a b => .div (protect a) (protect b)
  | .mod a b => .mod (protect a) (protect b)
  | .le a b => .le (protect a) (protect b)
  | .powTwo a => .branch (.le (protect a) limit) (.powTwo (protect a)) (.constant 0)
  | .bitLength a => .bitLength (protect a)
  | .branch c a b => .branch (protect c) (protect a) (protect b)

theorem safe (e : Expr) (v : Fin 7 → ℕ) (n : ℕ) (h : bound v ≤ n) :
    (protect e).Exponents n v := by
  induction e with
  | read | constant => trivial
  | add _ _ u w | sub _ _ u w | mul _ _ u w | div _ _ u w | mod _ _ u w | le _ _ u w =>
    exact ⟨u,w⟩
  | bitLength _ u => exact u
  | branch c a b hc ha hb =>
    rw [protect,Formula.Exponents]
    exact ⟨hc,by split <;> assumption⟩
  | powTwo a ih =>
    rw [protect,Formula.Exponents]
    refine ⟨⟨ih,⟨⟨trivial,trivial⟩,trivial⟩⟩,?_⟩
    by_cases e : (protect a).eval v ≤ limit.eval v
    · simp only [Formula.eval,if_pos e,Nat.one_ne_zero,if_false]
      exact ⟨ih,Nat.le_trans e h⟩
    · simp only [Formula.eval,if_neg e,if_true]
      trivial

theorem same (e : Expr) (v : Fin 7 → ℕ) (h : e.Exponents (bound v) v) :
    (protect e).eval v = e.eval v := by
  induction e with
  | read | constant => rfl
  | add _ _ u w | sub _ _ u w | mul _ _ u w | div _ _ u w | mod _ _ u w | le _ _ u w =>
    simp only [protect,Formula.eval,u h.1,w h.2]
  | bitLength _ u => simp only [protect,Formula.eval,u h]
  | branch c a b hc ha hb =>
    simp only [protect,Formula.eval,hc h.1]
    have hu := h.2
    by_cases e : c.eval v = 0
    · rw [if_pos e] at hu
      rw [if_pos e,if_pos e,hb hu]
    · rw [if_neg e] at hu
      rw [if_neg e,if_neg e,ha hu]
  | powTwo a ih =>
    have hv : a.eval v ≤ limit.eval v := h.2
    simp only [protect,Formula.eval,ih h.1,if_pos hv,Nat.one_ne_zero,if_false]

noncomputable def checked (e : Expr) : Expr := .le (.constant 1) (protect e)
theorem always (e : Expr) (v : Fin 7 → ℕ) : (checked e).eval v ≤ 1 := by
  rw [checked, Formula.eval]
  split <;> decide
theorem enough (e : Expr) (v : Fin 7 → ℕ) (n : ℕ) (h : bound v ≤ n) :
    (checked e).Exponents n v := ⟨trivial,safe _ _ _ h⟩

theorem correct (e : Expr) (v : Fin 7 → ℕ) (h : e.Exponents (bound v) v) :
    (checked e).eval v = 1 ↔ 1 ≤ e.eval v := by simp [checked,Formula.eval,same e v h]; omega

end Expr
end ShortGroups.Arithmetic
