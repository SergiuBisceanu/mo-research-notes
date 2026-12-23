import ShortGroups.Vendor.GroupApproximation.PropertyT.A2System
import ShortGroups.Vendor.Steinberg.KernelRelations
import Mathlib.Algebra.CharP.Two

/-!
Partition the indices into three nonempty blocks. The corresponding
six rectangular groups have the A₂ commutator relations. A single
commutator through a thin middle block need not fill a whole rectangle,
but each individual entry is such a commutator, which suffices.
-/

namespace ShortGroups.Kazhdan.Blocks
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open GroupApproximation

variable {n : ℕ} {R : Type} [Ring R]
variable (f : Fin n → Fin 3)

def fiber (i : Fin 3) := Finset.univ.filter (fun u => f u = i)

@[simp] theorem mem_fiber (u : Fin n) (i : Fin 3) : u ∈ fiber f i ↔ f u = i := by
  simp [fiber]

theorem disjoint {i j : Fin 3} (ij : i ≠ j) : Disjoint (fiber f i) (fiber f j) := by
  apply Finset.disjoint_left.mpr
  intro u hi hj
  exact ij (((mem_fiber f u i).mp hi).symm.trans ((mem_fiber f u j).mp hj))

def block (i j : Fin 3) (ij : i ≠ j) : Subgroup (Steinberg n R) :=
  Strip (fiber f i) (fiber f j) (disjoint f ij)

theorem block_mem (p : Root n) (a : R) {i j : Fin 3} (ij : i ≠ j)
    (hi : f p.row = i) (hj : f p.col = j) : x p a ∈ block f i j ij := by
  exact Subgroup.subset_closure ⟨(⟨p.row,(mem_fiber _ _ _).mpr hi⟩,
    ⟨p.col,(mem_fiber _ _ _).mpr hj⟩),a,rfl⟩

theorem span (hf : Function.Surjective f) (i j k : Fin 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    block (R := R) f i k ik ≤ ⁅block (R := R) f i j ij,block (R := R) f j k jk⁆ := by
  obtain ⟨v,hv⟩ := hf j
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨⟨u,hu⟩,⟨w,hw⟩⟩,a,rfl⟩
  rw [mem_fiber] at hu hw
  have uv : u ≠ v := fun h => ij (hu.symm.trans ((congrArg f h).trans hv))
  have vw : v ≠ w := fun h => jk (hv.symm.trans ((congrArg f h).trans hw))
  have uw : u ≠ w := fun h => ik (hu.symm.trans ((congrArg f h).trans hw))
  change x ⟨u,w,uw⟩ a ∈ _
  have E := x_mul u v w uv vw uw a (1 : R)
  rw [mul_one] at E
  rw [←E]
  exact Subgroup.commutator_mem_commutator
    (block_mem f ⟨u,v,uv⟩ a ij hu hv) (block_mem f ⟨v,w,vw⟩ 1 jk hv hw)

theorem generate (hf : Function.Surjective f) :
    Subgroup.closure {g : Steinberg n R | ∃ (i j : Fin 3) (ij : i ≠ j),
      g ∈ block f i j ij} = ⊤ := by
  let H := Subgroup.closure {g : Steinberg n R | ∃ (i j : Fin 3) (ij : i ≠ j),
      g ∈ block f i j ij}
  have cross (p : Root n) (a : R) (ne : f p.row ≠ f p.col) : x p a ∈ H :=
    Subgroup.subset_closure ⟨_,_,ne,block_mem f p a ne rfl rfl⟩
  apply top_unique
  rw [← closure_range_x]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨p,a⟩,rfl⟩
  change x p a ∈ H
  rcases eq_or_ne (f p.row) (f p.col) with h | h
  · obtain ⟨k,hk⟩ := exists_ne (f p.row)
    obtain ⟨v,rfl⟩ := hf k
    have hh := h ▸ hk
    have iv : p.row ≠ v := fun e => hk.symm (congrArg f e)
    have vj : v ≠ p.col := fun e => hh (congrArg f e)
    have E := x_mul p.row v p.col iv vj p.ne a (1 : R)
    rw [mul_one] at E
    rw [←E]
    have A := cross ⟨p.row,v,iv⟩ a hk.symm
    have B := cross ⟨v,p.col,vj⟩ 1 hh
    exact H.mul_mem (H.mul_mem (H.mul_mem A B) (H.inv_mem A)) (H.inv_mem B)
  · exact cross p a h

theorem close_commute {G : Type} [Group G] {U : Set G} {y : G}
    (h : ∀ x ∈ U, Commute x y) (x) (hx : x ∈ Subgroup.closure U) : Commute x y := by
  induction hx using Subgroup.closure_induction with
  | one => exact Commute.one_left _
  | mul _ _ _ _ a b => exact a.mul_left b
  | inv _ _ a => exact a.inv_left
  | mem u hu => exact h u hu

theorem commute (i j k l : Fin 3) (ij : i ≠ j) (kl : k ≠ l) (jk : j ≠ k) (li : l ≠ i)
    (a : Steinberg n R) (ha : a ∈ block f i j ij) (b : Steinberg n R)
    (hb : b ∈ block f k l kl) : Commute a b := by
  refine close_commute ?_ a ha
  rintro _ ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,c,rfl⟩
  apply Commute.symm
  refine close_commute ?_ b hb
  rintro _ ⟨⟨⟨w,hw⟩,⟨z,hz⟩⟩,d,rfl⟩
  rw [mem_fiber] at hu hv hw hz
  exact x_commute _ _ (fun h => li (hz.symm.trans ((congrArg f h).trans hu)))
    (fun h => jk.symm (hw.symm.trans ((congrArg f h).trans hv))) _ _

theorem close_bracket {G : Type} [Group G] {U : Set G} {Z : Subgroup G} {y : G}
    (c : ∀ a ∈ Subgroup.closure U, ∀ b ∈ Z, Commute a b)
    (h : ∀ a ∈ U, bracket a y ∈ Z) (a) (ha : a ∈ Subgroup.closure U) :
    bracket a y ∈ Z := by
  induction ha using Subgroup.closure_induction with
  | one => simp [bracket]
  | mem u hu => exact h u hu
  | mul u v hu _ a b =>
    rw [CommutatorCalculus.mul_left,CommutatorCalculus.conj_of_commute (c u hu _ b)]
    exact Z.mul_mem b a
  | inv u hu a =>
    have e := (c u hu _ a).inv_left.inv_right
    rw [show bracket u⁻¹ y = u⁻¹ * (bracket u y)⁻¹ * u by simp [bracket,mul_assoc]]
    simpa using (show u⁻¹ * (bracket u y)⁻¹ * u⁻¹⁻¹ ∈ Z by
      rw [CommutatorCalculus.conj_of_commute e]
      exact Z.inv_mem a)

theorem flip_mem {G : Type} [Group G] {Z : Subgroup G} {a b : G}
    (h : bracket a b ∈ Z) : bracket b a ∈ Z := by
  change ⁅b,a⁆ ∈ Z
  rw [←commutatorElement_inv]
  exact Z.inv_mem h

theorem bracket_mem (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a : Steinberg n R) (ha : a ∈ block f i j ij) (b : Steinberg n R)
    (hb : b ∈ block f j k jk) : ⁅a,b⁆ ∈ block f i k ik := by
  refine close_bracket (commute f i j i k ij ik ij.symm ik.symm) ?_ a ha
  rintro _ ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,c,rfl⟩
  apply flip_mem
  refine close_bracket (commute f j k i k jk ik ik.symm jk.symm) ?_ b hb
  rintro _ ⟨⟨⟨w,hw⟩,⟨z,hz⟩⟩,d,rfl⟩
  apply flip_mem
  rw [mem_fiber] at hu hv hw hz
  have uv : u ≠ v := fun h => ij (hu.symm.trans ((congrArg f h).trans hv))
  have wz : w ≠ z := fun h => jk (hw.symm.trans ((congrArg f h).trans hz))
  have uz : u ≠ z := fun h => ik (hu.symm.trans ((congrArg f h).trans hz))
  change bracket (x ⟨u,v,uv⟩ c) (x ⟨w,z,wz⟩ d) ∈ _
  rcases eq_or_ne v w with rfl | vw
  · rw [x_mul u v z uv wz uz]
    exact block_mem f _ _ _ hu hz
  · rw [(bracket_eq_one_iff _ _).mpr (x_commute _ _ vw uz _ _)]
    exact Subgroup.one_mem _

def grading (hf : Function.Surjective f) : A2System (Steinberg n R) where
  root := block f
  generate := generate f hf
  commute := commute f
  commutator_mem := bracket_mem f
  commutator_span := span f hf

theorem exponent [Algebra (ZMod 2) R] (i j : Fin 3) (ij : i ≠ j)
    (g : Steinberg n R) (hg : g ∈ block f i j ij) : g ^ 2 = 1 := by
  obtain ⟨A,rfl⟩ := strip_le_range _ _ _ hg
  rw [sq,←map_mul]
  have e : A*A = 1 := by
    funext p
    apply Multiplicative.toAdd.injective
    change (A p).toAdd + (A p).toAdd = 0
    have z := congrArg (algebraMap (ZMod 2) R) (CharTwo.add_self_eq_zero (1 : ZMod 2))
    simp only [map_add,map_one,map_zero] at z
    rw [← one_mul (A p).toAdd,←add_mul,z,zero_mul]
  rw [e,map_one]


end
end ShortGroups.Kazhdan.Blocks
