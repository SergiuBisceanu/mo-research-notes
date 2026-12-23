import ShortGroups.Circuits

/-!
Cost of one common period for the entire input budget. The free group
presentation costs at most 20000 (1+r+k)^4, each gate costs at most 100
letters, and each required zero costs at most 20. The estimate below
only concerns these explicit numerical charges.
-/

namespace ShortGroups.Span.Presentation

open Selector

variable {k n : ℕ}

def charge (r k : ℕ) : ℕ :=
  20000 * (1+r+k)^4 + 100 * gates r k + 20 * outputs r k

def coefficient (r : ℕ) : ℕ :=
  20000 * (2+r)^4 + 220 * ordinary r 1 + 220 * r

def scale (r : ℕ) : ℕ := 4 * (256 * coefficient r + 2800 * r)

private theorem fifth_power (hk : 4 ≤ k) : k^5 ≤ 256 * 2^k := by
  by_cases h : k < 7
  · have : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h₇ := Nat.le_of_not_gt h
  clear hk h
  induction k, h₇ using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh := Nat.pow_le_pow_left (show 7*(k+1) ≤ 8*k by omega) 5
    rw [mul_pow, mul_pow, show 7^5 = 16807 by decide, show 8^5 = 32768 by decide] at hh
    rw [pow_succ 2 k]
    omega

private theorem ordinary_bound (r : ℕ) (hk : 4 ≤ k) :
    ordinary r k ≤ ordinary r 1 * k^2 := by
  let d := r+r*r
  have hk₂ : k ≤ k^2 := Nat.le_pow (by decide)
  have hc := Nat.le_mul_of_pos_right (d*d+d) (show 0 < k^2 by omega)
  have hr := Nat.mul_le_mul_left r hk₂
  change d*d+d+k+k*k+r*k ≤ (d*d+d+1+1*1+r*1)*k^2
  rw [show (d*d+d+1+1*1+r*1)*k^2 = (d*d+d)*k^2+k^2+k^2+r*k^2 by ring,
    ← sq k]
  omega

private theorem polynomial_bound (r : ℕ) (hk : 4 ≤ k) :
    k * charge r k ≤ coefficient r * k^5 + 100*r*(k * budget (k-low k) (low k)) := by
  have hr := Nat.le_mul_of_pos_right r (show 0 < k by omega)
  have hsize := Nat.pow_le_pow_left (show 1+r+k ≤ (2+r)*k by rw [add_mul]; omega) 4
  have ho := Nat.mul_le_mul (ordinary_bound r hk) (show 100*(k+4)+20 ≤ 220*k by omega)
  have hm := Nat.mul_le_mul_left r (show 100*(k+2)+20 ≤ 220*k by omega)
  have h₄ := Nat.pow_le_pow_right (n := k) (by omega) (by decide : 4 ≤ 5)
  have h₂ := Nat.pow_le_pow_right (n := k) (by omega) (by decide : 2 ≤ 5)
  let d := budget (k-low k) (low k)
  calc
    _ = k * (20000*(1+r+k)^4 + ordinary r k*(100*(k+4)+20) + r*(100*(k+2)+20))
        + 100*r*(k*d) := by unfold charge gates outputs d; ring
    _ ≤ k * (20000*((2+r)*k)^4 + (ordinary r 1*k^2)*(220*k) + r*(220*k))
        + 100*r*(k*d) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left k
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hsize) ho) hm)) _
    _ = (20000*(2+r)^4*k^5 + 220*ordinary r 1*k^4 + 220*r*k^2) + 100*r*(k*d) := by ring
    _ ≤ (20000*(2+r)^4*k^5 + 220*ordinary r 1*k^5 + 220*r*k^5) + 100*r*(k*d) :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₄) _)
        (Nat.mul_le_mul_left _ h₂)) _
    _ = _ := by unfold coefficient d; ring

theorem charge_bound (r : ℕ) (hk : 4 ≤ k) :
    k * charge r k ≤ (256 * coefficient r + 2800*r) * 2^k := by
  apply (polynomial_bound r hk).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ (fifth_power hk))
    (Nat.mul_le_mul_left _ (budget_bound hk))).trans
  exact le_of_eq (by ring)

/-- Choose once, at the largest program length under consideration. -/
def exponent (n : ℕ) := Nat.clog 2 (n * Nat.log 2 n + 2)

theorem fits {b : ℕ} (hb : b ≤ n * Nat.log 2 n) : b + 2 ≤ 2 ^ exponent n :=
  (Nat.add_le_add_right hb 2).trans (Nat.le_pow_clog (by decide) _)

theorem exponent_large (hn : 16 ≤ n) : 4 ≤ exponent n ∧ Nat.log 2 n ≤ exponent n := by
  have hl : 4 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have he : n ≤ n * Nat.log 2 n + 2 :=
    (Nat.le_mul_of_pos_right n (by omega : 0 < Nat.log 2 n)).trans (by omega)
  have hm := (Nat.log_mono_right (b := 2) he).trans (Nat.log_le_clog _ _)
  exact ⟨hl.trans hm, hm⟩

theorem period_bound (hn : 16 ≤ n) : 2^exponent n ≤ 4 * (n * Nat.log 2 n) := by
  have hk := (exponent_large hn).1
  have hm := Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
    (show 1 < n * Nat.log 2 n + 2 by omega)
  change 2 ^ (exponent n - 1) < _ at hm
  have hl := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n)
  have hb := Nat.le_mul_of_pos_right n hl
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ exponent n), pow_succ]
  omega

/-- The budget is linear in n with no dependence on the particular input
among programs of length at most n log₂ n. -/
theorem linear_charge (r : ℕ) (hn : 16 ≤ n) : charge r (exponent n) ≤ scale r * n := by
  obtain ⟨hk,hl⟩ := exponent_large hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < exponent n by omega)
  have hp := (period_bound hn).trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hl))
  exact (charge_bound r hk).trans ((Nat.mul_le_mul_left _ hp).trans
    (le_of_eq (by unfold scale; ring)))

end ShortGroups.Span.Presentation
