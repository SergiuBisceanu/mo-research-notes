import Mathlib.Algebra.Group.Pointwise.Set.Finite
import ShortGroups.Gates
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
Root subgroups and triangular subgroups for arbitrary images of the Steinberg group.
An integer weight on coordinates determines which roots increase the weight.
-/

namespace ShortGroups.Steinberg

open Subgroup
open scoped Pointwise

variable {n : ℕ} {R G H : Type*} [Ring R] [Group G] [Group H]

/-- Every composable pair gives a genuine root in the specified set. -/
def Chain (S T U : Set (Root n)) : Prop :=
  ∀ i j k (ij : i ≠ j) (jk : j ≠ k), (⟨i,j,ij⟩ : Root n) ∈ S →
    (⟨j,k,jk⟩ : Root n) ∈ T → ∃ ik : i ≠ k, (⟨i,k,ik⟩ : Root n) ∈ U

def rising (w : Fin n → ℕ) : Set (Root n) := {p | w p.row < w p.col}

theorem rising_chain (w : Fin n → ℕ) : Chain (rising w) (rising w) (rising w) := by
  intro i j k _ _ hi hk
  have h : w i < w k := Nat.lt_trans hi hk
  exact ⟨fun e => h.ne (congrArg w e), h⟩

namespace Family

variable (f : Family n R G)

def groupOn (S : Set (Root n)) : Subgroup G :=
  closure {g | ∃ p ∈ S, ∃ a : R, f.x p a = g}

theorem root_mem {S : Set (Root n)} {p} (hp : p ∈ S) (a : R) : f.x p a ∈ f.groupOn S :=
  subset_closure ⟨p,hp,a,rfl⟩

theorem on_le {S : Set (Root n)} {K : Subgroup G}
    (h : ∀ p ∈ S, ∀ a, f.x p a ∈ K) : f.groupOn S ≤ K := by
  apply (closure_le _).mpr
  rintro g ⟨p,hp,a,rfl⟩
  exact h p hp a

theorem on_mono {S T : Set (Root n)} (h : S ⊆ T) : f.groupOn S ≤ f.groupOn T :=
  f.on_le fun _ hp a => f.root_mem (h hp) a

theorem on_union (S T : Set (Root n)) :
    f.groupOn (S ∪ T) = f.groupOn S ⊔ f.groupOn T := by
  refine le_antisymm (f.on_le ?_) (sup_le (f.on_mono Set.subset_union_left)
    (f.on_mono Set.subset_union_right))
  rintro p (hp|hp) a
  · exact (le_sup_left : f.groupOn S ≤ f.groupOn S ⊔ f.groupOn T) (f.root_mem hp a)
  · exact (le_sup_right : f.groupOn T ≤ f.groupOn S ⊔ f.groupOn T) (f.root_mem hp a)

theorem inv_x (p : Root n) (a : R) : (f.x p a)⁻¹ = f.x p (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← f.add, add_neg_cancel, f.at_zero])

theorem bracket (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R) :
    ⁅f.x ⟨i,j,ij⟩ a, f.x ⟨j,k,jk⟩ b⁆ = f.x ⟨i,k,ik⟩ (a*b) := by
  rw [commutatorElement_def, f.prod i j k ij jk ik,
      mul_assoc _ (_ * _) _, mul_inv_cancel_right, mul_inv_cancel_right]

theorem join {K : Subgroup G} {i j k : Fin n} {ij : i ≠ j} {jk : j ≠ k} (ik : i ≠ k)
    (a : R) (h : f.x ⟨i,j,ij⟩ a ∈ K) (h' : f.x ⟨j,k,jk⟩ 1 ∈ K) :
    f.x ⟨i,k,ik⟩ a ∈ K := by
  rw [← mul_one a, ← f.bracket i j k ij jk ik, commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem h h') (K.inv_mem h)) (K.inv_mem h')

variable {S T : Set (Root n)}

theorem bracket_mem (st : Chain S T T) (ts : Chain T S T) {p q : Root n}
    (hp : p ∈ S) (hq : q ∈ T) (a b : R) : ⁅f.x p a, f.x q b⁆ ∈ f.groupOn T := by
  obtain ⟨i,j,ij⟩ := p
  obtain ⟨l,k,lk⟩ := q
  by_cases hj : j = l
  · subst l
    obtain ⟨ik, h⟩ := st _ _ _ _ _ hp hq
    rw [f.bracket _ _ _ ij lk ik]
    exact f.root_mem h _
  by_cases hi : i = k
  · subst k
    obtain ⟨lj,h⟩ := ts _ _ _ _ _ hq hp
    rw [← commutatorElement_inv, f.bracket _ _ _ lk ij lj]
    exact (f.groupOn T).inv_mem (f.root_mem h _)
  rw [commutatorElement_def, f.commute _ _ hj hi, mul_inv_cancel_right, mul_inv_cancel]
  exact one_mem _

theorem normalizes (st : Chain S T T) (ts : Chain T S T) :
    f.groupOn S ≤ (f.groupOn T).normalizer := by
  apply f.on_le
  intro p hp a
  have step (b : R) : f.groupOn T ≤ (f.groupOn T).comap (MulAut.conj (f.x p b)).toMonoidHom := by
    apply f.on_le
    intro q hq c
    have h := (f.groupOn T).mul_mem (f.bracket_mem st ts hp hq b c) (f.root_mem hq c)
    rw [commutatorElement_def, mul_assoc _ (f.x q c)⁻¹, inv_mul_cancel, mul_one] at h
    exact h
  rw [mem_normalizer_iff]
  intro y
  refine ⟨fun h => step a h, fun h => ?_⟩
  have hy : (f.x p (-a)) * (f.x p a * y * (f.x p a)⁻¹) * (f.x p (-a))⁻¹ ∈ f.groupOn T :=
    step (-a) h
  simpa only [← f.inv_x, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right,
    inv_mul_cancel_right] using hy

theorem normalizes_rising {w : Fin n → ℕ} (h : ∀ p ∈ S, w p.row = w p.col) :
    f.groupOn S ≤ (f.groupOn (rising w)).normalizer := by
  apply f.normalizes
  · intro i j k ij _ h₁ h₂
    have e : w i = w j := h _ h₁
    have lt : w i < w k := e ▸ (show w j < w k from h₂)
    exact ⟨fun he => lt.ne (congrArg w he), lt⟩
  · intro i j k _ jk h₁ h₂
    have e : w j = w k := h _ h₂
    have lt : w i < w k := e ▸ (show w i < w j from h₁)
    exact ⟨fun he => lt.ne (congrArg w he), lt⟩

variable [Finite R]

theorem single_finite (p : Root n) : ((f.groupOn {p}) : Set G).Finite := by
  let K : Subgroup G :=
    { carrier := Set.range (f.x p)
      one_mem' := ⟨0,f.at_zero p⟩
      mul_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,f.add p _ _⟩
      inv_mem' := by
        rintro _ ⟨a,rfl⟩
        exact ⟨-a,(f.inv_x _ _).symm⟩ }
  have le : f.groupOn {p} ≤ K := f.on_le (by
    rintro q (rfl : q = p) a
    exact ⟨a,rfl⟩)
  exact (Set.finite_range (f.x p)).subset le

/-- Remove a root whose increase of weight is least. It normalizes the remaining
subgroup, since every new commutator strictly increases that difference. -/
theorem triangular_finite (w : Fin n → ℕ) (s : Finset (Root n))
    (hw : (s : Set (Root n)) ⊆ rising w) (hc : Chain (n := n) s s s) :
    ((f.groupOn s) : Set G).Finite := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let gap (p : Root n) := w p.col - w p.row
      obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image s gap h
      let t := s.erase p
      have sub : (t : Set (Root n)) ⊆ s := Finset.erase_subset _ _
      have cut : Chain (n := n) s s t := by
        intro i j k ij jk h₁ h₂
        obtain ⟨ik,hik⟩ := hc i j k ij jk h₁ h₂
        refine ⟨ik, Finset.mem_erase.mpr ⟨?_,hik⟩⟩
        intro e
        have small := hmin ⟨i,j,ij⟩ h₁
        rw [← e] at small
        change w k - w i ≤ w j - w i at small
        have e₁ : w i < w j := hw h₁
        have e₂ : w j < w k := hw h₂
        omega
      have norm : f.groupOn {p} ≤ (f.groupOn t).normalizer := by
        have one : ({p} : Set (Root n)) ⊆ s := Set.singleton_subset_iff.mpr hp
        exact f.normalizes (fun i j k ij jk a b => cut i j k ij jk (one a) (sub b))
          (fun i j k ij jk a b => cut i j k ij jk (sub a) (one b))
      have ht := ih t (Finset.erase_ssubset hp) (sub.trans hw)
        (fun i j k ij jk a b => cut i j k ij jk (sub a) (sub b))
      have split : (s : Set (Root n)) = {p} ∪ (t : Set (Root n)) := by
        rw [Set.singleton_union, ← Finset.coe_insert]; unfold t; rw [Finset.insert_erase hp]
      rw [split, f.on_union, coe_mul_of_left_le_normalizer_right _ _ norm]
      exact (f.single_finite p).mul ht
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty]
      simp [groupOn]

theorem rising_finite (w : Fin n → ℕ) : ((f.groupOn (rising w)) : Set G).Finite := by
  classical
  let s := (Set.toFinite (rising w)).toFinset
  have he : (s : Set (Root n)) = rising w := Set.Finite.coe_toFinset _
  rw [← he]
  exact f.triangular_finite w s (by rw [he]) (by rw [he]; exact rising_chain w)

end Family
end ShortGroups.Steinberg
