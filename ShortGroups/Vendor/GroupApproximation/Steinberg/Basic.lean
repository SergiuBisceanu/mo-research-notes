/- Adapted for Lean and mathlib 4.24 from SauersML/group-approximation
   (8e2f9299d4cb989ef73d9c5829b2a20864b80dc0), Apache-2.0.
   See the accompanying README and LICENSE for changes and attribution. -/
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.SetTheory.Cardinal.Free

/-!
# Steinberg groups and the canonical elementary projection

This file introduces the actual Steinberg presentation over an associative
unital ring.  It is intentionally limited to the algebraic presentation and
the canonical surjection onto the elementary matrix group.  The classical
Kervaire--Steinberg theorem that this projection is a universal central
extension in rank at least five is a deeper, separate input.
-/

namespace GroupApproximation


/-- A Steinberg generator `xᵢⱼ(a)`, including the off-diagonal condition. -/
structure SteinbergGenerator (I R : Type*) where
  row : I
  column : I
  row_ne_column : row ≠ column
  coefficient : R

noncomputable instance SteinbergGenerator.instCountable
    (I R : Type*) [Countable I] [Countable R] :
    Countable (SteinbergGenerator I R) := by
  apply (show Function.Injective
      (fun g : SteinbergGenerator I R ↦ (g.row, g.column, g.coefficient)) from ?_).countable
  intro x y h
  cases x
  cases y
  simp_all

namespace SteinbergGroup

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

private def generator (i j : I) (hij : i ≠ j) (a : R) :
    SteinbergGenerator I R :=
  ⟨i, j, hij, a⟩

/-- The three families of Steinberg relators. -/
inductive IsRelation : FreeGroup (SteinbergGenerator I R) → Prop
  | add (i j : I) (hij : i ≠ j) (a b : R) :
      IsRelation
        (FreeGroup.of (generator i j hij a) *
          FreeGroup.of (generator i j hij b) *
          (FreeGroup.of (generator i j hij (a + b)))⁻¹)
  | commute (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
      (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
      IsRelation
        ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator k l hkl b)⁆
  | adjacent (i j k : I) (hij : i ≠ j) (hjk : j ≠ k)
      (hik : i ≠ k) (a b : R) :
      IsRelation
        (⁅FreeGroup.of (generator i j hij a),
            FreeGroup.of (generator j k hjk b)⁆ *
          (FreeGroup.of (generator i k hik (a * b)))⁻¹)

/-- The relator set defining the Steinberg group. -/
def relations : Set (FreeGroup (SteinbergGenerator I R)) :=
  {w | IsRelation w}

/-- The word expressing additivity in a Steinberg root subgroup. -/
def addRelationWord (i j : I) (hij : i ≠ j) (a b : R) :
    FreeGroup (SteinbergGenerator I R) :=
  FreeGroup.of (generator i j hij a) *
    FreeGroup.of (generator i j hij b) *
    (FreeGroup.of (generator i j hij (a + b)))⁻¹

end SteinbergGroup

/-- The Steinberg group `St_I(R)`. -/
abbrev SteinbergGroup (I R : Type*) [Fintype I] [DecidableEq I] [Ring R] :=
  PresentedGroup (SteinbergGroup.relations (I := I) (R := R))

noncomputable instance SteinbergGroup.instCountable
    (I R : Type*) [Fintype I] [DecidableEq I] [Ring R] [Countable R] :
    Countable (SteinbergGroup I R) :=
  (PresentedGroup.mk_surjective
    (SteinbergGroup.relations (I := I) (R := R))).countable

namespace SteinbergGroup

variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R]

/-- The canonical generator `xᵢⱼ(a)` in the Steinberg group. -/
def x (i j : I) (hij : i ≠ j) (a : R) : SteinbergGroup (I := I) (R := R) :=
  PresentedGroup.of (generator i j hij a)

/-- Additivity of each Steinberg root subgroup. -/
theorem x_mul (i j : I) (hij : i ≠ j) (a b : R) :
    x i j hij a * x i j hij b = x i j hij (a + b) := by
  apply eq_of_mul_inv_eq_one
  have hrel :
      FreeGroup.of (generator i j hij a) *
          FreeGroup.of (generator i j hij b) *
          (FreeGroup.of (generator i j hij (a + b)))⁻¹ ∈
        relations (I := I) (R := R) :=
    IsRelation.add i j hij a b
  simpa only [x, PresentedGroup.of, map_mul, map_inv] using
    (PresentedGroup.one_of_mem hrel)

@[simp] theorem x_zero (i j : I) (hij : i ≠ j) :
    x (R := R) i j hij 0 = 1 := by
  have h := x_mul (R := R) i j hij 0 0
  rw [zero_add] at h
  apply mul_left_cancel (a := x (R := R) i j hij 0)
  simpa only [mul_one] using h

@[simp] theorem x_neg (i j : I) (hij : i ≠ j) (a : R) :
    x i j hij (-a) = (x i j hij a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [x_mul]
  simp

/-- Non-addable Steinberg roots commute. -/
theorem x_commute_of_ne
    (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (x i j hij a) (x k l hkl b) := by
  rw [commute_iff_eq]
  apply commutatorElement_eq_one_iff_mul_comm.mp
  have hrel :
      ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator k l hkl b)⁆ ∈
        relations (I := I) (R := R) :=
    IsRelation.commute i j k l hij hkl hjk hli a b
  simpa only [x, PresentedGroup.of, map_commutatorElement] using
    (PresentedGroup.one_of_mem hrel)

/-- The adjacent-root Steinberg commutator relation. -/
theorem x_commutator (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅x i j hij a, x j k hjk b⁆ = x i k hik (a * b) := by
  apply eq_of_mul_inv_eq_one
  have hrel :
      ⁅FreeGroup.of (generator i j hij a),
          FreeGroup.of (generator j k hjk b)⁆ *
          (FreeGroup.of (generator i k hik (a * b)))⁻¹ ∈
        relations (I := I) (R := R) :=
    IsRelation.adjacent i j k hij hjk hik a b
  simpa only [x, PresentedGroup.of, map_mul, map_inv,
      map_commutatorElement] using
    (PresentedGroup.one_of_mem hrel)

end SteinbergGroup
end GroupApproximation
