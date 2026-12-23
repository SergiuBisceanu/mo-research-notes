import ShortGroups.Selector
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-! Binary phases in a noncommutative algebra of characteristic two.
The bit relations for a single letter imply the shift relation for every
phase, including the wrap from the last phase back to zero. -/

noncomputable section

namespace ShortGroups.Phases
open Selector

variable {k : ℕ} {R : Type*} [Semiring R]

/-- Binary expansion identifies the cyclic addresses with the bit assignments. -/
def digits (s : ZMod (2 ^ k)) : Bits k := fun i => s.val.testBit i.val

theorem digits_bijective (k : ℕ) : Function.Bijective (digits (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [ZMod.card, Fintype.card_pi_const, Fintype.card_bool]⟩
  intro s t h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt s).trans_le hpow),
      Nat.testBit_lt_two_pow ((ZMod.val_lt t).trans_le hpow)]

/-- The incoming carry for the i-th bit, with the low bit numbered zero. -/
noncomputable def carry (s i : ℕ) : Bool :=
  match i with
  | 0 => true
  | i + 1 => s.testBit i && carry s i

private theorem carry_tail (s i : ℕ) :
    carry s (i+1) = (s.testBit 0 && carry (s/2) i) := by
  induction i with
  | zero => simp [carry]
  | succ i ih =>
    rw [carry, ih, Nat.testBit_succ, show carry (s/2) (i+1) = ((s/2).testBit i && carry (s/2) i) from rfl]
    simp only [Bool.and_left_comm]

private theorem next_bit (s i : ℕ) :
    (s+1).testBit i = (s.testBit i ^^ carry s i) := by
  induction i generalizing s with
  | zero =>
    rw [carry, Nat.testBit_zero, Nat.testBit_zero]
    by_cases h : s % 2 = 1
    · simp [h, show (s + 1) % 2 ≠ 1 by omega]
    · simp [h, show (s + 1) % 2 = 1 by omega]
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ, carry_tail, Nat.testBit_zero]
    by_cases h : s % 2 = 1
    · rw [show (s+1) / 2 = s / 2 + 1 by omega, ih]
      simp [h]
    · rw [show (s+1) / 2 = s / 2 by omega]
      simp [h]

theorem digits_next (s : ZMod (2^k)) (i : Fin k) :
    digits (s+1) i = (digits s i ^^ carry s.val i.val) := by
  have he : s + 1 = ((s.val + 1 : ℕ) : ZMod (2^k)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [he, digits, ZMod.val_natCast, Nat.testBit_mod_two_pow, next_bit]
  simp [i.isLt, digits]

private theorem sum_atoms (x : Fin k → Bool → R) (hx : ∀ i, x i true + x i false = 1) :
    ∑ w, atom x w = 1 := by
  induction k with
  | zero => simp [atom, Bits]
  | succ k ih =>
    rw [← (Fin.consEquiv (n := k) (fun _ => Bool)).sum_comp (atom x),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hc (v : Bool) (w : Bits k) :
        atom x (Fin.consEquiv (n := k) (fun _ => Bool) (v, w)) =
          x 0 v * atom (Fin.tail x) w := by
      change atom x (Fin.cons v w) = _
      rw [atom, Fin.cons_zero, Fin.tail_cons]
    simp_rw [hc, ← Finset.mul_sum, ih (Fin.tail x) (fun i => hx i.succ), mul_one]
    exact hx 0

private theorem commute_atom (x : Fin k → Bool → R) (w : Bits k) (u : R)
    (hu : ∀ i v, Commute u (x i v)) : Commute u (atom x w) := by
  induction k with
  | zero => exact Commute.one_right u
  | succ k ih =>
    rw [atom]
    exact (hu 0 _).mul_right (ih (Fin.tail x) (Fin.tail w) (fun i => hu i.succ))

private theorem eval_atom (x : Fin k → Bool → R) (w : Bits k)
    (hc : ∀ i j u v, Commute (x i u) (x j v))
    (hi : ∀ i u v, x i u * x i v = if u = v then x i u else 0)
    (i : Fin k) (v : Bool) :
    atom x w * x i v = if w i = v then atom x w else 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [atom]
    cases i using Fin.cases with
    | zero =>
      rw [mul_assoc, ← (commute_atom (Fin.tail x) (Fin.tail w) (x 0 v)
        (fun j u => hc 0 j.succ v u)).eq, ← mul_assoc, hi]
      split <;> simp
    | succ i =>
      rw [mul_assoc, show x i.succ v = Fin.tail x i v from rfl,
        ih (Fin.tail x) (Fin.tail w) (fun r s => hc r.succ s.succ)
          (fun r => hi r.succ) i]
      change _ * (if w i.succ = v then _ else _) = _
      split <;> simp

/-- The projections for one bit. -/
def choice (x : R) (v : Bool) : R := if v then x else 1 + x

/-- Only indices strictly below k are used. -/
def phase (z : ℕ → R) (s : ZMod (2^k)) : R :=
  atom (fun i : Fin k => choice (z i.val)) (digits s)

/-- Product of the low i bits, including the empty product for i = 0. -/
def lower (z : ℕ → R) (i : ℕ) : R := ((List.range i).map z).prod

variable [CharP R 2] (z : ℕ → R)

/-- Relations for the k commuting idempotents. -/
structure Projections (k : ℕ) (z : ℕ → R) : Prop where
  commute : ∀ i < k, ∀ j < k, Commute (z i) (z j)
  idem : ∀ i < k, z i * z i = z i

theorem sum_phases (k : ℕ) : ∑ s : ZMod (2^k), phase z s = 1 := by
  have h := (Equiv.ofBijective _ (digits_bijective k)).sum_comp
    (atom (fun i : Fin k => choice (z i.val)))
  refine h.trans (sum_atoms _ ?_)
  intro i
  change z i.val + (1 + z i.val) = 1
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

variable {z} (hz : Projections k z)
include hz

theorem phase_choice (s : ZMod (2^k)) (i : Fin k) (v : Bool) :
    phase z s * choice (z i.val) v = if digits s i = v then phase z s else 0 := by
  apply eval_atom (fun j : Fin k => choice (z j.val)) (digits s)
  · intro j l u w
    have hc := hz.commute j.val j.isLt l.val l.isLt
    cases u <;> cases w <;> simp only [choice, Bool.false_eq_true, if_false, if_true]
    · exact (Commute.one_left _).add_left ((Commute.one_right _).add_right hc)
    · exact (Commute.one_left _).add_left hc
    · exact (Commute.one_right _).add_right hc
    · exact hc
  · intro j u w
    cases u <;> cases w <;>
      simp [choice, mul_add, add_mul, hz.idem j j.isLt, CharTwo.add_self_eq_zero]

theorem orthogonal (s t : ZMod (2^k)) :
    phase z s * phase z t = if s = t then phase z s else 0 := by
  simpa only [(digits_bijective k).injective.eq_iff] using
    read_atom (phase z s) _ (digits s) (digits t) (phase_choice hz s)

theorem eval_lower (s : ZMod (2^k)) (i : ℕ) (hi : i ≤ k) :
    phase z s * lower z i = if carry s.val i then phase z s else 0 := by
  induction i with
  | zero => simp [lower, carry]
  | succ i ih =>
    have hh := phase_choice hz s ⟨i, hi⟩ true
    simp only [choice, if_true, digits] at hh
    rw [show lower z (i+1) = lower z i * z i by simp [lower, List.range_succ],
      ← mul_assoc, ih (by omega), carry]
    cases hc : carry s.val i <;> simp [hh]

variable {a : R} (ha : ∀ i < k, a * z i = (z i + lower z i) * a)
include ha

/-- After one letter, the carry into bit i comes from the lower i bits. -/
theorem next_choice (s : ZMod (2^k)) (i : Fin k) (v : Bool) :
    phase z s * a * choice (z i.val) v =
      if digits (s+1) i = v then phase z s * a else 0 := by
  have hb : phase z s * a * z i.val =
      if digits (s+1) i then phase z s * a else 0 := by
    have hh := phase_choice hz s i true
    simp only [choice, if_true] at hh
    rw [mul_assoc, ha i i.isLt, ← mul_assoc, mul_add, hh,
      eval_lower hz s i.val i.isLt.le, digits_next]
    cases digits s i <;> cases carry s.val i.val <;> simp [CharTwo.add_self_eq_zero]
  cases v
  · rw [choice, if_neg (by decide), mul_add, mul_one, hb]
    cases digits (s+1) i <;> simp [CharTwo.add_self_eq_zero]
  · exact hb

theorem sandwich (s t : ZMod (2^k)) :
    phase z s * a * phase z t = if s+1 = t then phase z s * a else 0 := by
  simpa only [(digits_bijective k).injective.eq_iff] using
    read_atom (phase z s * a) _ (digits (s+1)) (digits t) (next_choice hz ha s)

theorem shift (s : ZMod (2^k)) : phase z s * a = a * phase z (s+1) := by
  calc
    _ = ∑ t : ZMod (2^k), phase z t * a * phase z (s+1) := by
      rw [Finset.sum_eq_single s]
      · rw [sandwich hz ha s (s+1), if_pos rfl]
      · intro t _ ht
        rw [sandwich hz ha t (s+1), if_neg (fun h => ht (add_right_cancel h))]
      · simp
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, sum_phases, one_mul]

end ShortGroups.Phases
