import Mathlib

/-!
The integral norm-one equation in the pure cubic order of discriminant -108.

The proof is on triples. The real embedding locates a fundamental interval,
and a polynomial identity bounds the three integral coefficients there.
No linear independence or unit theorem is needed.
-/

namespace Gauss.Units

abbrev Triple := ℤ × ℤ × ℤ

def norm (p : Triple) : ℤ :=
  p.1 ^ 3 + 2 * p.2.1 ^ 3 + 4 * p.2.2 ^ 3 - 6 * p.1 * p.2.1 * p.2.2

noncomputable def value (α : ℝ) (p : Triple) : ℝ :=
  p.1 + p.2.1 * α + p.2.2 * α ^ 2

noncomputable def eps (α : ℝ) : ℝ := 1 + α + α ^ 2

/-- Multiplication by 1 + α + α². Its inverse is multiplication by α - 1. -/
def step : Equiv.Perm Triple where
  toFun p := (p.1 + 2 * p.2.1 + 2 * p.2.2, p.1 + p.2.1 + 2 * p.2.2, p.1 + p.2.1 + p.2.2)
  invFun p := (2 * p.2.2 - p.1, p.1 - p.2.1, p.2.1 - p.2.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring

def unitPower (k : ℤ) : Triple := (step ^ k) (1, 0, 0)

theorem norm_step (p : Triple) : norm (step p) = norm p := by
  simp only [norm, step, Equiv.coe_fn_mk]
  ring

theorem norm_step_pow (p : Triple) (k : ℤ) : norm ((step ^ k) p) = norm p := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, norm_step, ih]
  | pred i ih =>
    rw [← norm_step, ← Equiv.Perm.mul_apply]
    nth_rw 1 [← zpow_one step]
    rw [← zpow_add,
      show 1 + (- (i : ℤ) - 1) = - (i : ℤ) by omega, ih]

variable {α : ℝ}

theorem cube_bounds (ha : α ^ 3 = 2) : 1 < α ∧ α < 127 / 100 := by
  have ho : Odd 3 := by decide
  constructor <;> apply ho.pow_lt_pow.mp <;> rw [ha] <;> norm_num

theorem eps_bounds (ha : α ^ 3 = 2) : 1 < eps α ∧ eps α < 4 := by
  obtain ⟨hl, hu⟩ := cube_bounds ha
  unfold eps
  constructor <;> nlinarith

theorem inverse (ha : α ^ 3 = 2) : eps α * (α - 1) = 1 := by
  unfold eps
  linarith

theorem value_step (ha : α ^ 3 = 2) (p : Triple) : value α (step p) = eps α * value α p := by
  simp only [value, step, eps, Equiv.coe_fn_mk]
  push_cast
  linear_combination -(p.2.1 + (1 + α) * p.2.2) * ha

theorem value_step_pow (ha : α ^ 3 = 2) (p : Triple) (k : ℤ) :
    value α ((step ^ k) p) = eps α ^ k * value α p := by
  have hne : eps α ≠ 0 := (zero_lt_one.trans (eps_bounds ha).1).ne'
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, Equiv.Perm.one_apply, one_mul]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, value_step ha, ih,
      zpow_add₀ hne, zpow_one, mul_assoc]
  | pred i ih =>
    apply mul_left_cancel₀ hne
    rw [← value_step ha, ← Equiv.Perm.mul_apply]
    nth_rw 1 [← zpow_one step]
    rw [← zpow_add,
      ← mul_assoc, mul_comm (eps α), ← zpow_add_one₀ hne,
      show - (i : ℤ) - 1 + 1 = - (i : ℤ) by omega,
      show 1 + (- (i : ℤ) - 1) = - (i : ℤ) by omega, ih]

theorem value_unitPower (ha : α ^ 3 = 2) (k : ℤ) :
    value α (unitPower k) = eps α ^ k := by
  rw [unitPower, value_step_pow ha]
  simp [value]

noncomputable def quad (u v w : ℝ) : ℝ := u^2 + v^2 + w^2 - u*v - v*w - w*u

theorem norm_factor (ha : α ^ 3 = 2) (p : Triple) :
    value α p * quad p.1 (p.2.1 * α) (p.2.2 * α^2) = norm p := by
  unfold value quad norm
  push_cast
  linear_combination ((p.2.1 : ℝ)^3 + (α ^ 3 + 2) * (p.2.2 : ℝ)^3 -
    3 * p.1 * p.2.1 * (p.2.2 : ℝ)) * ha

theorem quad_nonneg (u v w : ℝ) : 0 ≤ quad u v w := by
  unfold quad
  linarith [sq_nonneg (u-v), sq_nonneg (v-w), sq_nonneg (w-u)]

theorem value_pos (ha : α ^ 3 = 2) (p : Triple) (hp : norm p = 1) : 0 < value α p := by
  have h := norm_factor ha p
  rw [hp, Int.cast_one] at h
  by_contra! hle
  have hn := mul_nonpos_of_nonpos_of_nonneg hle (quad_nonneg p.1 (p.2.1 * α) (p.2.2 * α^2))
  linarith

private theorem coefficient {m : ℤ} {s v w : ℝ} (hs : 1 ≤ s)
    (hl : 1 ≤ m * s + v + w) (hu : m * s + v + w < 4)
    (hq : quad (m * s) v w ≤ 1) : 0 ≤ m ∧ m ≤ 1 := by
  have hsq : (3 * (m * s) - (m * s + v + w)) ^ 2 ≤ 4 := by
    unfold quad at hq
    linarith [sq_nonneg (v-w)]
  have lt : m * s < 2 := by nlinarith
  have gt : -1 < m * s := by nlinarith
  constructor
  · by_contra! h
    have hm : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith
  · by_contra! h
    have hm : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    nlinarith

/-- The fundamental interval contains exactly one solution to the norm equation. -/
theorem reduced (ha : α ^ 3 = 2) (p : Triple) (hp : norm p = 1)
    (hl : 1 ≤ value α p) (hu : value α p < eps α) : p = (1, 0, 0) := by
  obtain ⟨a, b, c⟩ := p
  have hf := norm_factor ha (a, b, c)
  rw [hp, Int.cast_one] at hf
  have hq : quad a (b * α) (c * α^2) ≤ 1 := by
    exact (le_mul_of_one_le_left (quad_nonneg _ _ _) hl).trans hf.le
  have h4 := hu.trans (eps_bounds ha).2
  have hα := (cube_bounds ha).1.le
  simp only [value] at hl h4
  have ha' := coefficient (m := a) (s := 1) (v := b * α) (w := c * α^2)
    le_rfl (by simpa using hl) (by simpa using h4) (by simpa using hq)
  have hb' := coefficient (m := b) (s := α) (v := c * α^2) (w := a)
    hα (by linarith) (by linarith) (by unfold quad at *; linarith)
  have hc' := coefficient (m := c) (s := α^2) (v := a) (w := b * α)
    (by nlinarith) (by linarith) (by linarith) (by unfold quad at *; linarith)
  obtain ⟨_, _⟩ := ha'
  obtain ⟨_, _⟩ := hb'
  obtain ⟨_, _⟩ := hc'
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [norm] at hp <;> first | rfl | norm_num [value, eps] at hu

/-- All integral solutions of a³ + 2b³ + 4c³ − 6abc = 1, with unique exponent. -/
theorem classification (p : Triple) : norm p = 1 ↔ ∃! k : ℤ, p = unitPower k := by
  let α : ℝ := (2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹
  have ha : α ^ 3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have he := (eps_bounds ha).1
  have hpos : 0 < eps α := zero_lt_one.trans he
  constructor
  · intro hp
    obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow (value_pos ha p hp) he
    have hk : 0 < eps α ^ k := zpow_pos hpos k
    rw [zpow_add_one₀ hpos.ne', mul_comm] at hhi
    have hr : (step ^ (-k)) p = (1, 0, 0) := by
      apply reduced ha _ (by rw [norm_step_pow, hp])
      · rw [value_step_pow ha, zpow_neg, inv_mul_eq_div]
        exact (one_le_div hk).mpr hlo
      · rw [value_step_pow ha, zpow_neg, inv_mul_eq_div]
        exact (div_lt_iff₀ hk).mpr hhi
    have hpk : p = unitPower k := by
      rw [unitPower, ← hr, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
        zpow_zero, Equiv.Perm.one_apply]
    refine ⟨k, hpk, ?_⟩
    intro j hj
    apply (zpow_right_strictMono₀ he).injective
    exact (value_unitPower ha j).symm.trans
      ((congrArg (value α) (hj.symm.trans hpk)).trans (value_unitPower ha k))
  · rintro ⟨k, rfl, _⟩
    rw [unitPower, norm_step_pow]
    norm_num [norm]

end Gauss.Units
