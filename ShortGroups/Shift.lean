import ShortGroups.Triangular
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.ZMod.Basic

/-!
The unilateral shift embeds the units of any associative algebra in a
Steinberg group. We compute conjugation directly on roots through a spare
index. This avoids any assumption on the kernel of the map to matrices.
The signed Weyl words work over arbitrary rings and agree with the
unsigned ones of the paper in characteristic two.
-/

namespace ShortGroups.Steinberg.Shift

open MulAut (conj)

variable {R : Type*} [Ring R]

section Blocks

-- Three active coordinates, with coordinate 3 kept free.
private def ix (i : Fin 3) : Fin 5 := ⟨i.val, by omega⟩
private theorem fresh (i : Fin 3) : ix i ≠ 3 := by
  intro h
  have hh : i.val = 3 := congrArg Fin.val h
  omega

def x (i j : Fin 3) (ij : i ≠ j) (u : R) : St 5 R :=
  (roots 5 R).x ⟨ix i, ix j, fun h => ij (Fin.ext (congrArg (@Fin.val 5) h))⟩ u

def col (i : Fin 3) (u : R) : St 5 R :=
  (roots 5 R).x ⟨ix i,3,fresh i⟩ u

private def row (i : Fin 3) (u : R) : St 5 R :=
  (roots 5 R).x ⟨3,ix i,(fresh i).symm⟩ u

private theorem fixed {G : Type*} [Group G] {a b : G} :
    conj a b = b ↔ Commute a b := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  rfl

private theorem conjugate_mul {G : Type*} [Group G] (a b c : G) :
    conj (a*b) c = conj a (conj b c) := by
  rw [map_mul, MulAut.mul_apply]

variable (i j : Fin 3) (ij : i ≠ j)

private theorem col_add (i : Fin 3) (a b : R) : col i (a+b) = col i a * col i b :=
  (roots 5 R).add _ a b

private theorem row_add (i : Fin 3) (a b : R) : row i (a+b) = row i a * row i b :=
  (roots 5 R).add _ a b

private theorem col_zero (i : Fin 3) : col i (0 : R) = 1 :=
  (roots 5 R).at_zero _

private theorem row_zero (i : Fin 3) : row i (0 : R) = 1 :=
  (roots 5 R).at_zero _

private theorem col_comm (i j : Fin 3) (a b : R) :
    col i a * col j b = col j b * col i a :=
  (roots 5 R).commute _ _ (fresh j).symm (fresh i) a b

private theorem row_comm (i j : Fin 3) (a b : R) :
    row i a * row j b = row j b * row i a :=
  (roots 5 R).commute _ _ (fresh i) (fresh j).symm a b

private theorem col_fix (k : Fin 3) (jk : j ≠ k) (u a : R) :
    conj (x i j ij u) (col k a) = col k a :=
  fixed.mpr ((roots 5 R).commute _ _ (fun h => jk (Fin.ext (congrArg (@Fin.val 5) h))) (fresh i) u a)

private theorem row_fix (k : Fin 3) (ik : i ≠ k) (u a : R) :
    conj (x i j ij u) (row k a) = row k a :=
  fixed.mpr ((roots 5 R).commute _ _ (fresh j) (fun h => ik (Fin.ext (congrArg (@Fin.val 5) h))) u a)

private theorem col_move (u a : R) :
    conj (x i j ij u) (col j a) = col i (u*a) * col j a := by
  have h : x i j ij u * col j a = col i (u*a) * (col j a * x i j ij u) :=
    (roots 5 R).prod _ _ _ _ _ _ u a
  rw [MulAut.conj_apply, h, mul_assoc, mul_inv_cancel_right]

private theorem row_move (u a : R) :
    conj (x i j ij u) (row i a) = row j (-(a*u)) * row i a := by
  have h : row i a * x i j ij u = row j (a*u) * (x i j ij u * row i a) :=
    (roots 5 R).prod _ _ _ _ _ _ a u
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mul_assoc, h, ← mul_assoc,
    ← row_add, neg_add_cancel, row_zero, one_mul]

private theorem col_step (u a b : R) :
    conj (x i j ij u) (col i a * col j b) = col i (a+u*b) * col j b := by
  rw [map_mul, col_fix i j ij i ij.symm, col_move, col_add, mul_assoc]

private theorem row_step (u a b : R) :
    conj (x i j ij u) (row i a * row j b) = row i a * row j (b-a*u) := by
  rw [map_mul, row_move, row_fix i j ij j ij, row_comm j i, mul_assoc,
    ← row_add, add_comm, sub_eq_add_neg]

private def w (u v : R) : St 5 R := x i j ij u * x j i ij.symm (-v) * x i j ij u

/-- A two-row move for a one-sided inverse. -/
def W (u v : R) : St 5 R := w i j ij u v * w i j ij (-1) (-1)

theorem neg_two [Algebra (ZMod 2) R] (a : R) : -a = a := by
  have two : (1:R)+1=0 := by
    have e := congrArg (algebraMap (ZMod 2) R) (show (1:ZMod 2)+1=0 by decide)
    rwa [map_add, map_one, map_zero] at e
  apply neg_eq_of_add_eq_zero_left
  simpa only [add_mul, one_mul, zero_mul] using congrArg (· * a) two

/-- In characteristic two these are exactly the two triples of the paper. -/
theorem W_two [Algebra (ZMod 2) R] (u v : R) :
    W i j ij u v = (x i j ij u * x j i ij.symm v * x i j ij u) *
      (x i j ij 1 * x j i ij.symm 1 * x i j ij 1) := by
  simp only [W, w, neg_two]

private theorem w_col {u v : R} (h : u*v = 1) (a b : R) :
    conj (w i j ij u v) (col i a * col j b) =
      col i (u*b) * col j ((1-v*u)*b-v*a) := by
  rw [w, conjugate_mul, conjugate_mul, col_step i j ij, col_comm i j, col_step j i ij.symm,
    col_comm j i, col_step i j ij]
  have c : a+u*b+u*(b + -v * (a+u*b)) = u*b := by
    rw [mul_add u b, ← mul_assoc u (-v), mul_neg, h, neg_mul, one_mul]
    abel
  have d : b + -v * (a+u*b) = (1-v*u)*b-v*a := by
    rw [sub_mul, one_mul, neg_mul, mul_add, mul_assoc]
    abel
  rw [c,d]

private theorem w_row {u v : R} (h : u*v = 1) (a b : R) :
    conj (w i j ij u v) (row i a * row j b) =
      row i (b*v) * row j (b*(1-v*u)-a*u) := by
  rw [w, conjugate_mul, conjugate_mul, row_step i j ij, row_comm i j, row_step j i ij.symm,
    row_comm j i, row_step i j ij]
  have c : a - (b-a*u) * -v = b*v := by
    rw [mul_neg, sub_mul, mul_assoc a, h, mul_one]
    abel
  rw [c, mul_sub b, mul_one, mul_assoc b, sub_right_comm]


private theorem W_col {u v : R} (h : u*v = 1) (a b : R) :
    conj (W i j ij u v) (col i a * col j b) =
      col i (u*a) * col j ((1-v*u)*a+v*b) := by
  rw [W, conjugate_mul, w_col i j ij (show (-1:R) * -1 = 1 by simp), w_col i j ij h]
  simp

private theorem W_row {u v : R} (h : u*v = 1) (a b : R) :
    conj (W i j ij u v) (row i a * row j b) =
      row i (a*v) * row j (a*(1-v*u)+b*u) := by
  rw [W, conjugate_mul, w_row i j ij (show (-1:R) * -1 = 1 by simp), w_row i j ij h]
  simp

private theorem W_sides {y : St 5 R}
    (h : ∀ a, Commute y (x i j ij a)) (k : ∀ a, Commute y (x j i ij.symm a)) (u v : R) :
    Commute y (W i j ij u v) :=
  (((h u).mul_right (k (-v))).mul_right (h u)).mul_right
    (((h (-1)).mul_right (k _)).mul_right (h (-1)))

private theorem W_other_col (k : Fin 3) (ik : i ≠ k) (jk : j ≠ k) (u v a : R) :
    conj (W i j ij u v) (col k a) = col k a :=
  fixed.mpr (W_sides i j ij (fun b => (fixed.mp (col_fix i j ij k jk b a)).symm)
    (fun b => (fixed.mp (col_fix j i ij.symm k ik b a)).symm) u v).symm

private theorem W_other_row (k : Fin 3) (ik : i ≠ k) (jk : j ≠ k) (u v a : R) :
    conj (W i j ij u v) (row k a) = row k a :=
  fixed.mpr (W_sides i j ij (fun b => (fixed.mp (row_fix i j ij k ik b a)).symm)
    (fun b => (fixed.mp (row_fix j i ij.symm k jk b a)).symm) u v).symm

private theorem centralize {y : St 5 R}
    (c : ∀ a, conj y (col i a) = col i a) (r : ∀ b, conj y (row j b) = row j b)
    (a : R) : Commute y (x i j ij a) := by
  have h : ⁅col i a,row j 1⁆ = x i j ij (a*1) := (roots 5 R).bracket _ _ _ _ _ _ _ _
  rw [mul_one] at h
  rw [← h, commutatorElement_def]
  exact (((fixed.mp (c a)).mul_right (fixed.mp (r 1))).mul_right
    (fixed.mp (c a)).inv_right).mul_right (fixed.mp (r 1)).inv_right

private theorem centralize_W {y : St 5 R}
    (ci : ∀ a, conj y (col i a) = col i a) (ri : ∀ a, conj y (row i a) = row i a)
    (cj : ∀ a, conj y (col j a) = col j a) (rj : ∀ a, conj y (row j a) = row j a)
    (u v : R) : Commute y (W i j ij u v) :=
  W_sides i j ij (centralize i j ij ci rj) (centralize j i ij.symm cj ri) u v

end Blocks

/-- Move a copy from coordinate 0 to coordinate 1. -/
def Z (s t : R) : St 5 R := W 0 1 (by decide) t s

/-- Put a unit and its inverse in coordinates 0 and 2. -/
def D (g : Rˣ) : St 5 R := W 0 2 (by decide) g ↑g⁻¹

/-- The extra diagonal entry cancels in this commutator. -/
def K (s t : R) (g : Rˣ) : St 5 R := ⁅Z s t, D g⁆

section Calculation

private theorem D_c0 (g : Rˣ) (a : R) : conj (D g) (col 0 a) = col 0 (g*a) := by
  simpa only [D, col_zero, mul_one, Units.inv_mul, sub_self, zero_mul, mul_zero, add_zero]
    using W_col 0 2 (by decide) g.mul_inv a 0

private theorem D_r0 (g : Rˣ) (a : R) : conj (D g) (row 0 a) = row 0 (a*↑g⁻¹) := by
  simpa only [D, row_zero, mul_one, Units.inv_mul, sub_self, zero_mul, mul_zero, add_zero]
    using W_row 0 2 (by decide) g.mul_inv a 0

private theorem D_c1 (g : Rˣ) (a : R) : conj (D g) (col 1 a) = col 1 a :=
  W_other_col 0 2 (by decide) 1 (by decide) (by decide) _ _ _

private theorem D_r1 (g : Rˣ) (a : R) : conj (D g) (row 1 a) = row 1 a :=
  W_other_row 0 2 (by decide) 1 (by decide) (by decide) _ _ _

private theorem D_c2 (g : Rˣ) (a : R) : conj (D g) (col 2 a) = col 2 (↑g⁻¹*a) := by
  simpa only [D, col_zero, one_mul, zero_mul, mul_zero, zero_add]
    using W_col 0 2 (by decide) g.mul_inv 0 a

private theorem D_r2 (g : Rˣ) (a : R) : conj (D g) (row 2 a) = row 2 (a*g) := by
  simpa only [D, row_zero, one_mul, zero_mul, mul_zero, zero_add]
    using W_row 0 2 (by decide) g.mul_inv 0 a

private theorem Z_c2 (s t a : R) : conj (Z s t) (col 2 a) = col 2 a :=
  W_other_col 0 1 (by decide) 2 (by decide) (by decide) _ _ _

private theorem Z_r2 (s t a : R) : conj (Z s t) (row 2 a) = row 2 a :=
  W_other_row 0 1 (by decide) 2 (by decide) (by decide) _ _ _

variable {s t : R} (ts : t*s = 1)

include ts

private theorem Z_c0 (a : R) :
    conj (Z s t) (col 0 a) = col 0 (t*a) * col 1 ((1-s*t)*a) := by
  simpa only [Z, col_zero, mul_one, mul_zero, add_zero]
    using W_col 0 1 (by decide) ts a 0

private theorem Z_r0 (a : R) :
    conj (Z s t) (row 0 a) = row 0 (a*s) * row 1 (a*(1-s*t)) := by
  simpa only [Z, row_zero, mul_one, zero_mul, add_zero]
    using W_row 0 1 (by decide) ts a 0

private theorem Z_c0_tail (a : R) : conj (Z s t) (col 0 (s*a)) = col 0 a := by
  rw [Z_c0 ts, ← mul_assoc t, ts, ← mul_assoc (1-s*t), sub_mul, mul_assoc s,
    ts, mul_one, one_mul, one_mul, sub_self, zero_mul, col_zero, mul_one]

private theorem Z_r0_tail (a : R) : conj (Z s t) (row 0 (a*t)) = row 0 a := by
  rw [Z_r0 ts, mul_assoc a t s, ts, mul_assoc a t, mul_sub, ← mul_assoc t,
    ts, one_mul, mul_one, mul_one, sub_self, mul_zero, row_zero, mul_one]

end Calculation


section Commutators

private theorem commutator_action {G : Type*} [Group G] {a b x y z : G}
    (h : conj b (conj a x) = y) (k : conj a (conj b x) = z) :
    conj ⁅a,b⁆ y = z := by
  rw [← h, ← conjugate_mul, ← conjugate_mul, commutatorElement_def,
    mul_assoc _ b⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel_right]
  exact (conjugate_mul _ _ _).trans k

private theorem difference_action {G : Type*} [Group G] {a b c x : G}
    (h : conj a (conj b x) = conj c x) : conj (c⁻¹ * (a*b)) x = x := by
  rw [conjugate_mul, conjugate_mul, h, ← conjugate_mul, inv_mul_cancel, map_one]
  rfl

/-- The diagonal discrepancy acts only in coordinate 2. -/
theorem D_discrepancy (s t : R) (g h : Rˣ) :
    Commute ((D (g*h))⁻¹ * (D g * D h)) (Z s t) := by
  apply centralize_W
  · intro a
    apply difference_action
    rw [D_c0, D_c0, D_c0, Units.val_mul, mul_assoc]
  · intro a
    apply difference_action
    rw [D_r0, D_r0, D_r0, mul_inv_rev, Units.val_mul, mul_assoc]
  · intro a
    apply difference_action
    rw [D_c1, D_c1, D_c1]
  · intro a
    apply difference_action
    rw [D_r1, D_r1, D_r1]

variable {s t : R} (ts : t*s = 1) (g : Rˣ)
  (gs : Commute (g : R) s) (gt : Commute (g : R) t)

include ts gs gt

/-- The new action is confined to coordinate 1, so commutes with
every diagonal word on 0 and 2, even for noncommuting units. -/
theorem K_commute_D (h : Rˣ) : Commute (K s t g) (D h) := by
  apply centralize_W
  · intro a
    apply commutator_action (x := col 0 (s*(↑g⁻¹*a)))
    · rw [Z_c0_tail ts, D_c0, Units.mul_inv_cancel_left]
    · rw [D_c0, ← mul_assoc, gs.eq, mul_assoc, Units.mul_inv_cancel_left, Z_c0_tail ts]
  · intro a
    apply commutator_action (x := row 0 (a*g*t))
    · rw [Z_r0_tail ts, D_r0, Units.mul_inv_cancel_right]
    · rw [D_r0, mul_assoc a (g:R), gt.eq, ← mul_assoc a t,
        Units.mul_inv_cancel_right, Z_r0_tail ts]
  · intro a
    apply commutator_action (x := col 2 (g*a))
    · rw [Z_c2, D_c2, Units.inv_mul_cancel_left]
    · rw [D_c2, Z_c2, Units.inv_mul_cancel_left]
  · intro a
    apply commutator_action (x := row 2 (a*↑g⁻¹))
    · rw [Z_r2, D_r2, Units.inv_mul_cancel_right]
    · rw [D_r2, Z_r2, Units.inv_mul_cancel_right]

/-- On the moved copy we read off the original unit. -/
theorem K_corner (a : R) :
    conj (K s t g) (col 1 ((1-s*t)*a)) = col 1 ((g:R)*((1-s*t)*a)) := by
  let e := 1-s*t
  have te : t*e=0 := by unfold e; rw [mul_sub, ← mul_assoc, ts, mul_one, one_mul, sub_self]
  have ee : e*e=e := by change (1-s*t)*e=e; rw [one_sub_mul, mul_assoc, te, mul_zero, sub_zero]
  have ge : Commute (g:R) e := (Commute.one_right _).sub_right (gs.mul_right gt)
  have cut (b : R) : conj (Z s t) (col 0 (e*b)) = col 1 (e*b) := by
    rw [Z_c0 ts, ← mul_assoc t, te, zero_mul, col_zero, one_mul]
    change col 1 (e*(e*b)) = _
    rw [← mul_assoc, ee]
  apply commutator_action (x := col 0 (e*a))
  · rw [cut, D_c1]
  · change _ = col 1 ((g:R)*(e*a))
    rw [D_c0, ← mul_assoc, ge.eq, mul_assoc, cut]

/-- Full middle-column formula. The unchanged tail contributes s*t. -/
theorem K_col (a : R) : conj (K s t g) (col 1 a) =
    col 1 ((s*t + (g:R)*(1-s*t))*a) := by
  have tail : conj (Z s t) (col 1 (t*a)) = col 1 (s*t*a) := by
    simpa only [Z, col_zero, one_mul, mul_zero, zero_add, mul_assoc]
      using W_col 0 1 (by decide) ts 0 (t*a)
  have keep : conj (K s t g) (col 1 (s*t*a)) = col 1 (s*t*a) := by
    apply commutator_action (x := col 1 (t*a))
    · rw [tail, D_c1]
    · rw [D_c1, tail]
  have split : col 1 a = col 1 (s*t*a) * col 1 ((1-s*t)*a) := by
    rw [← col_add, one_sub_mul, add_sub_cancel]
  rw [split, map_mul, keep, K_corner ts g gs gt, ← col_add, add_mul, mul_assoc (g:R)]

omit ts gs gt in
private theorem commutator_product {G : Type*} [Group G] {a b c d : G}
    (h : Commute (d⁻¹ * (b*c)) a) (k : Commute ⁅a,c⁆ b) :
    ⁅a,d⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  have e : ⁅a,b*c⁆ = ⁅a,d⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    have eq : b*c = d*(d⁻¹*(b*c)) := (mul_inv_cancel_left d _).symm
    conv_lhs => rw [eq, mul_inv_rev, ← mul_assoc, ← mul_assoc a d, mul_assoc (a*d), h.inv_right.eq]
    rw [← mul_assoc, mul_inv_cancel_right]
  rw [← e]
  calc
    _ = ⁅a,b⁆ * (b*⁅a,c⁆*b⁻¹) := by
      simp only [commutatorElement_def, mul_inv_rev, ← mul_assoc, inv_mul_cancel_right]
    _ = _ := by rw [k.symm.mul_inv_cancel]

omit gs gt in
/-- Multiplicativity is an equality in the abstract Steinberg group. -/
theorem K_mul (h : Rˣ) (hs : Commute (h:R) s) (ht : Commute (h:R) t) :
    K s t (g*h) = K s t g * K s t h :=
  commutator_product (D_discrepancy s t g h) (K_commute_D ts h hs ht g)

end Commutators


section ShiftAlgebra

open scoped TensorProduct

variable (k : Type*) [CommRing k]

/-- The sole relation on the two letters in the shift algebra. -/
def relation (a b : FreeAlgebra k Bool) : Prop :=
  a = FreeAlgebra.ι k false * FreeAlgebra.ι k true ∧ b = 1

/-- The unital associative algebra on s,t subject to ts=1. -/
abbrev J := RingQuot (relation k)

def s : J k := RingQuot.mkAlgHom k (relation k) (FreeAlgebra.ι k true)
def t : J k := RingQuot.mkAlgHom k (relation k) (FreeAlgebra.ι k false)

theorem ts : t k * s k = 1 := by
  rw [t, s, ← map_mul, ← map_one (RingQuot.mkAlgHom k (relation k))]
  exact RingQuot.mkAlgHom_rel k ⟨rfl,rfl⟩

private def rightShift : Module.End k (ℕ → k) where
  toFun f n := Nat.casesOn n 0 (fun i => f i)
  map_add' f g := by
    funext n
    cases n <;> simp
  map_smul' a f := by
    funext n
    cases n <;> simp

private def letters : Bool → Module.End k (ℕ → k)
  | true => rightShift k
  | false => LinearMap.funLeft k k Nat.succ

private theorem respects {a b : FreeAlgebra k Bool} (h : relation k a b) :
    FreeAlgebra.lift k (letters k) a = FreeAlgebra.lift k (letters k) b := by
  obtain ⟨rfl,rfl⟩ := h
  rw [map_mul, map_one, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  rfl

private def act : J k →ₐ[k] Module.End k (ℕ → k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (letters k), fun _ _ h => respects k h⟩

/-- Evaluate at the first square after applying an operator to the constant row 1. -/
private def first : J k →ₗ[k] k where
  toFun a := act k a (fun _ => 1) 0
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

private theorem first_corner : first k (1-s k*t k) = 1 := by
  change act k (1-s k*t k) (fun _ => 1) 0 = 1
  rw [map_sub, map_mul, map_one, s, act, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  change (1:k) - 0 = 1
  exact sub_zero _

variable (E : Type*) [Ring E] [Algebra k E]

abbrev Extension := E ⊗[k] J k

def coeff : E →ₐ[k] Extension k E := Algebra.TensorProduct.includeLeft
def shift : J k →ₐ[k] Extension k E := Algebra.TensorProduct.includeRight

theorem commute (a : E) (b : J k) : Commute (coeff k E a) (shift k E b) := by
  change (a ⊗ₜ[k] (1 : J k)) * ((1:E) ⊗ₜ[k] b) = ((1:E) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : J k))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem shift_inv : shift k E (t k) * shift k E (s k) = 1 := by
  rw [← map_mul, ts, map_one]

private def readFirst : Extension k E →ₗ[k] E :=
  (TensorProduct.rid k E).toLinearMap.comp (TensorProduct.map LinearMap.id (first k))

theorem corner_injective : Function.Injective (fun a =>
    coeff k E a * (1 - shift k E (s k) * shift k E (t k))) := by
  have retr (a : E) :
      readFirst k E (coeff k E a * (1 - shift k E (s k) * shift k E (t k))) = a := by
    rw [← map_mul, ← map_one (shift k E), ← map_sub]
    change readFirst k E ((a ⊗ₜ[k] (1:J k)) * ((1:E) ⊗ₜ[k] (1-s k*t k))) = a
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simp only [readFirst, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, first_corner, one_smul]
  exact Function.LeftInverse.injective (g := readFirst k E) retr

theorem coeff_injective : Function.Injective (coeff k E) := by
  intro a b h
  apply corner_injective k E
  dsimp only
  rw [h]

end ShiftAlgebra


section Embedding

variable (k : Type*) [CommRing k] (E : Type*) [Ring E] [Algebra k E]

/-- The copy of the group of units in the coefficient ring. -/
def unit (g : Eˣ) : (Extension k E)ˣ :=
  Units.map (coeff k E).toMonoidHom g

/-- S(E) of the shift construction. -/
abbrev S := St 5 (Extension k E)

private def word (g : Eˣ) : S k E :=
  K (shift k E (s k)) (shift k E (t k)) (unit k E g)

private theorem word_mul (g h : Eˣ) : word k E (g*h) = word k E g * word k E h := by
  unfold word unit
  rw [map_mul]
  exact K_mul (shift_inv k E) _ _ (commute k E h (s k)) (commute k E h (t k))

/-- The natural homomorphism sends g to the commutator [Z,D_g]. -/
def embed : Eˣ →* S k E where
  toFun := word k E
  map_mul' := word_mul k E
  map_one' := by
    have e := word_mul k E 1 1
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem embed_apply (g : Eˣ) :
    embed k E g = K (shift k E (s k)) (shift k E (t k)) (unit k E g) := rfl

theorem embed_injective : Function.Injective (embed k E) := by
  let e := 1-shift k E (s k)*shift k E (t k)
  have read (g : Eˣ) : conj (embed k E g) (col 1 e) = col 1 (coeff k E g * e) := by
    have h := K_corner (shift_inv k E) (unit k E g)
      (commute k E g (s k)) (commute k E g (t k)) 1
    rw [mul_one] at h
    exact h
  intro g h eq
  have hh := read g
  rw [eq, read] at hh
  apply Units.ext
  exact corner_injective k E (root_injective ⟨ix 1,3,fresh 1⟩ hh.symm)

end Embedding

section Naturality

variable {B : Type*} [Ring B]

/-- Apply a ring homomorphism in every root. -/
def onSt (f : R →+* B) : St 5 R →* St 5 B := ((roots 5 B).pull f).lift

theorem onSt_root (f : R →+* B) (p : Root 5) (a : R) :
    onSt f ((roots 5 R).x p a) = (roots 5 B).x p (f a) :=
  Family.lift_x _ _ _

theorem onSt_W (f : R →+* B) (i j : Fin 3) (ij : i ≠ j) (u v : R) :
    onSt f (W i j ij u v) = W i j ij (f u) (f v) := by
  simp only [W, w, x, map_mul, onSt_root, map_neg, map_one]

theorem onSt_K (f : R →+* B) (s t : R) (g : Rˣ) :
    onSt f (K s t g) = K (f s) (f t) (Units.map f.toMonoidHom g) := by
  rw [K, K, map_commutatorElement, D, D, Z, Z, onSt_W, onSt_W]
  rfl

variable {k E F : Type*} [CommRing k] [Ring E] [Ring F] [Algebra k E] [Algebra k F]

/-- Apply f in the first factor and keep both shifts fixed. -/
def extend (f : E →ₐ[k] F) : Extension k E →ₐ[k] Extension k F :=
  Algebra.TensorProduct.map f (AlgHom.id k (J k))

theorem extend_shift (f : E →ₐ[k] F) (b : J k) :
    extend f (shift k E b) = shift k F b := by
  rw [extend, shift, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem extend_coeff (f : E →ₐ[k] F) (a : E) :
    extend f (coeff k E a) = coeff k F (f a) := by
  rw [extend, coeff, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.map_tmul]
  rfl

/-- The induced group map S(E) → S(F). -/
def induced (f : E →ₐ[k] F) : S k E →* S k F := onSt (extend f).toRingHom

theorem induced_root (f : E →ₐ[k] F) (p : Root 5) (a : Extension k E) :
    induced f ((roots 5 (Extension k E)).x p a) =
      (roots 5 (Extension k F)).x p (extend f a) := onSt_root _ _ _

/-- Naturality for every unital algebra map, without injectivity or surjectivity. -/
theorem natural (f : E →ₐ[k] F) (g : Eˣ) :
    induced f (embed k E g) = embed k F (Units.map f.toMonoidHom g) := by
  rw [induced, embed_apply, embed_apply, onSt_K]
  have eg : Units.map (extend f).toRingHom.toMonoidHom (unit k E g) =
      unit k F (Units.map f.toMonoidHom g) := Units.ext (extend_coeff f g)
  rw [eg, AlgHom.toRingHom_eq_coe]
  change K (extend f (shift k E (s k))) (extend f (shift k E (t k))) _ = _
  rw [extend_shift, extend_shift]

end Naturality

end ShortGroups.Steinberg.Shift
