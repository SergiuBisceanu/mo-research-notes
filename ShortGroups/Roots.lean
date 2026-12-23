import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.SetTheory.Cardinal.Finite

/-!
The Steinberg relations over an associative ring, with multiplication in its given order.
We identify the extra group relators needed to impose a set of ring relations, and
use transvections on column vectors to bound the group order from below.
-/

namespace ShortGroups.Steinberg

variable {n : ℕ} {R G : Type*} [Ring R] [Group G]

structure Root (n : ℕ) where
  row : Fin n
  col : Fin n
  ne : row ≠ col

/-- Writing the product relation as an equality avoids a commutator convention. -/
structure Family (n : ℕ) (R G : Type*) [Ring R] [Group G] where
  x : Root n → R → G
  add : ∀ p a b, x p (a + b) = x p a * x p b
  commute : ∀ p q, p.col ≠ q.row → p.row ≠ q.col →
    ∀ a b, x p a * x q b = x q b * x p a
  prod : ∀ i j k (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R),
    x ⟨i,j,ij⟩ a * x ⟨j,k,jk⟩ b =
      x ⟨i,k,ik⟩ (a * b) * (x ⟨j,k,jk⟩ b * x ⟨i,j,ij⟩ a)

namespace Family

variable (f : Family n R G)

theorem at_zero (p : Root n) : f.x p 0 = 1 := by
  apply mul_left_cancel (a := f.x p 0)
  rw [← f.add, zero_add, mul_one]

theorem spare (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, i ≠ k ∧ k ≠ j := by
  by_cases a : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0, by omega⟩, fun h => a.1 (congrArg Fin.val h),
      fun h => a.2 (congrArg Fin.val h.symm)⟩
  by_cases b : i.val ≠ 1 ∧ j.val ≠ 1
  · exact ⟨⟨1, by omega⟩, fun h => b.1 (congrArg Fin.val h),
      fun h => b.2 (congrArg Fin.val h.symm)⟩
  have c : i.val ≠ 2 ∧ j.val ≠ 2 := by omega
  exact ⟨⟨2, by omega⟩, fun h => c.1 (congrArg Fin.val h),
      fun h => c.2 (congrArg Fin.val h.symm)⟩

/-- The parameters killed in every root form a two-sided ideal. -/
theorem kill_span (hn : 3 ≤ n) {S : Set R} (kill : ∀ r ∈ S, ∀ p, f.x p r = 1)
    {r : R} (hr : r ∈ TwoSidedIdeal.span S) : ∀ p, f.x p r = 1 := by
  induction hr using TwoSidedIdeal.span_induction with
  | mem x hx => exact kill x hx
  | zero => exact f.at_zero
  | add x y _ _ hx hy => intro p; rw [f.add, hx p, hy p, mul_one]
  | neg x _ hx =>
    intro p
    have e := f.add p (-x) x
    rwa [neg_add_cancel, f.at_zero, hx p, mul_one, eq_comm] at e
  | left_absorb a x _ hx =>
    rintro ⟨i,j,ij⟩
    obtain ⟨k, ik, kj⟩ := spare hn i j
    have e := f.prod i k j ik kj ij a x
    rw [hx, mul_one, one_mul] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  | right_absorb b x _ hx =>
    rintro ⟨i,j,ij⟩
    obtain ⟨k, ik, kj⟩ := spare hn i j
    have e := f.prod i k j ik kj ij x b
    rw [hx, one_mul, mul_one] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)

/-- Any target satisfying the extra root relations gives roots over the ring quotient. -/
def descend (hn : 3 ≤ n) {S : Set R} (kill : ∀ r ∈ S, ∀ p, f.x p r = 1) :
    Family n (TwoSidedIdeal.span S).ringCon.Quotient G where
  x p := Quotient.lift (f.x p) (by
    intro a b hab
    have h := f.kill_span hn kill (((TwoSidedIdeal.span S).rel_iff a b).mp hab) p
    calc
      _ = f.x p (a - b + b) := by rw [sub_add_cancel]
      _ = _ := by rw [f.add, h, one_mul])
  add p a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact f.add p a b
  commute p q h₁ h₂ a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact f.commute p q h₁ h₂ a b
  prod i j k ij jk ik a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    exact f.prod i j k ij jk ik a b

def map {H : Type*} [Group H] (φ : G →* H) : Family n R H where
  x p a := φ (f.x p a)
  add p a b := by rw [f.add, map_mul]
  commute p q h₁ h₂ a b := by rw [← map_mul, f.commute p q h₁ h₂, map_mul]
  prod i j k ij jk ik a b := by rw [← map_mul, f.prod i j k ij jk ik, map_mul, map_mul]

def pull {B : Type*} [Ring B] (φ : B →+* R) : Family n B G where
  x p a := f.x p (φ a)
  add p a b := by rw [map_add, f.add]
  commute p q h₁ h₂ a b := f.commute p q h₁ h₂ _ _
  prod i j k ij jk ik a b := by rw [map_mul, f.prod i j k ij jk ik]

end Family

def gen (p : Root n) (a : R) : FreeGroup (Root n × R) := FreeGroup.of (p, a)

inductive Relation (n : ℕ) (R : Type*) [Ring R] : FreeGroup (Root n × R) → Prop
  | add (p : Root n) (a b : R) :
      Relation n R (gen p (a + b) * (gen p a * gen p b)⁻¹)
  | commute (p q : Root n) (h₁ : p.col ≠ q.row) (h₂ : p.row ≠ q.col) (a b : R) :
      Relation n R ((gen p a * gen q b) * (gen q b * gen p a)⁻¹)
  | prod (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R) :
      Relation n R ((gen ⟨i,j,ij⟩ a * gen ⟨j,k,jk⟩ b) *
        (gen ⟨i,k,ik⟩ (a * b) * (gen ⟨j,k,jk⟩ b * gen ⟨i,j,ij⟩ a))⁻¹)

/-- The ordinary Steinberg presentation, including one root symbol per ring element. -/
abbrev St (n : ℕ) (R : Type*) [Ring R] := PresentedGroup {w | Relation n R w}

def roots (n : ℕ) (R : Type*) [Ring R] : Family n R (St n R) where
  x p a := PresentedGroup.of (p, a)
  add p a b := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := {w | Relation n R w}) (Relation.add p a b)
    rw [map_mul] at e
    exact e
  commute p q h₁ h₂ a b := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := {w | Relation n R w}) (Relation.commute p q h₁ h₂ a b)
    rw [map_mul, map_mul] at e
    exact e
  prod i j k ij jk ik a b := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := {w | Relation n R w}) (Relation.prod i j k ij jk ik a b)
    rw [map_mul, map_mul, map_mul] at e
    exact e

def Family.lift (f : Family n R G) : St n R →* G :=
  PresentedGroup.toGroup (f := fun z => f.x z.1 z.2) (by
    intro w hw
    change Relation n R w at hw
    cases hw with
    | add p a b => simp only [map_mul, map_inv, gen, FreeGroup.lift_apply_of, mul_inv_cancel, f.add]
    | commute p q h₁ h₂ a b => simp only [map_mul, map_inv, gen, FreeGroup.lift_apply_of, mul_inv_cancel, f.commute p q h₁ h₂]
    | prod i j k ij jk ik a b => simp only [map_mul, map_inv, gen, FreeGroup.lift_apply_of, mul_inv_cancel, f.prod i j k ij jk ik])

theorem Family.lift_x (f : Family n R G) (p : Root n) (a : R) :
    f.lift ((roots n R).x p a) = f.x p a :=
  PresentedGroup.toGroup.of _

theorem hom_ext {φ ψ : St n R →* G}
    (h : ∀ p a, φ ((roots n R).x p a) = ψ ((roots n R).x p a)) : φ = ψ :=
  PresentedGroup.ext fun z => h z.1 z.2

section Quotient

variable (n) (S : Set R)

/-- Add one family of root relations for every chosen generator of the ideal. -/
def extra : Set (St n R) := {g | ∃ a ∈ S, ∃ p, g = (roots n R).x p a}

local notation "I" => TwoSidedIdeal.span S
local notation "B" => RingCon.Quotient (TwoSidedIdeal.ringCon (TwoSidedIdeal.span S))
local notation "N" => Subgroup.normalClosure (extra n S)

def reduce : St n R →* St n B := ((roots n B).pull (I).ringCon.mk').lift

theorem reduce_x (p : Root n) (a : R) :
    reduce n S ((roots n R).x p a) = (roots n B).x p ((I).ringCon.mk' a) :=
  Family.lift_x _ _ _

theorem reduce_surjective : Function.Surjective (reduce n S) := by
  intro g
  refine PresentedGroup.generated_by _ (reduce n S).range ?_ g
  rintro ⟨p, ⟨a⟩⟩
  exact ⟨(roots n R).x p a, reduce_x n S p a⟩

theorem reduce_kernel (hn : 3 ≤ n) : (reduce n S).ker = N := by
  let π := QuotientGroup.mk' N
  have kill : ∀ a ∈ S, ∀ p, ((roots n R).map π).x p a = 1 := by
    intro a ha p
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨a, ha, p, rfl⟩)
  let d := ((roots n R).map π).descend hn kill
  have triangle : d.lift.comp (reduce n S) = π := by
    apply hom_ext
    intro p a
    rw [MonoidHom.comp_apply, reduce_x, Family.lift_x]
    rfl
  apply le_antisymm
  · intro g hg
    apply (QuotientGroup.eq_one_iff _).mp
    change π g = 1
    rw [← triangle, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨a, ha, p, rfl⟩
    have e : (I).ringCon.mk' a = 0 := ((I).ringCon.eq).mpr (TwoSidedIdeal.subset_span ha)
    exact MonoidHom.mem_ker.mpr ((reduce_x n S p a).trans
      (by rw [e, Family.at_zero]))

/-- Imposing the chosen extra group relations presents exactly the Steinberg
group over the ring quotient. No relation enumerating every ideal element is needed. -/
noncomputable def quotientEquiv (hn : 3 ≤ n) : (St n R ⧸ N) ≃* St n B :=
  (QuotientGroup.quotientMulEquivOfEq (reduce_kernel n S hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (reduce_surjective n S))

end Quotient

section Transvections

/-- Add a left multiple of coordinate j to coordinate i. -/
def shear (p : Root n) (a : R) : Equiv.Perm (Fin n → R) where
  toFun v i := if i = p.row then v i + a * v p.col else v i
  invFun v i := if i = p.row then v i - a * v p.col else v i
  left_inv v := by
    funext i
    by_cases h : i = p.row <;> simp [h, p.ne.symm]
  right_inv v := by
    funext i
    by_cases h : i = p.row <;> simp [h, p.ne.symm]

theorem shear_apply (p : Root n) (a : R) (v : Fin n → R) (i : Fin n) :
    shear p a v i = if i = p.row then v i + a * v p.col else v i := rfl

def action (n : ℕ) (R : Type*) [Ring R] : Family n R (Equiv.Perm (Fin n → R)) where
  x := shear
  add p a b := by
    apply Equiv.Perm.ext
    intro v
    funext i
    by_cases h : i = p.row
    · simp [Equiv.Perm.mul_apply, shear_apply, h, p.ne.symm, add_mul]
      abel
    · simp [Equiv.Perm.mul_apply, shear_apply, h]
  commute p q h₁ h₂ a b := by
    apply Equiv.Perm.ext
    intro v
    funext i
    by_cases hi : i = p.row <;> by_cases hj : i = q.row <;>
      simp only [Equiv.Perm.mul_apply, shear_apply, if_pos, hi, hj, h₁, h₂.symm] <;>
      simp_all
    abel
  prod i j k ij jk ik a b := by
    apply Equiv.Perm.ext
    intro v
    funext l
    by_cases h : l = i
    · simp [Equiv.Perm.mul_apply, shear_apply, h, ij, ik.symm, jk.symm,
        mul_add, mul_assoc, add_assoc]
    · simp [Equiv.Perm.mul_apply, shear_apply, h, ik.symm]

/-- Each root parametrizes a copy of the additive group of the coefficient ring. -/
theorem root_injective (p : Root n) : Function.Injective ((roots n R).x p) := by
  intro a b hab
  have e := congrArg (action n R).lift hab
  rw [Family.lift_x, Family.lift_x] at e
  have hv := congrArg (fun σ : Equiv.Perm (Fin n → R) => σ (fun _ => 1) p.row) e
  change shear p a (fun _ => 1) p.row = shear p b (fun _ => 1) p.row at hv
  simpa [shear_apply] using hv

theorem finite_ring_of_finite_group (hn : 2 ≤ n) [Finite (St n R)] : Finite R :=
  Finite.of_injective _ (root_injective (n := n) (R := R)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩)

theorem order_bound (hn : 2 ≤ n) [Finite (St n R)] : Nat.card R ≤ Nat.card (St n R) :=
  Nat.card_le_card_of_injective _ (root_injective (n := n) (R := R)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩)

end Transvections

end ShortGroups.Steinberg
