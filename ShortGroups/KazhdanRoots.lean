import ShortGroups.Vendor.GroupApproximation.Steinberg.Basic
import ShortGroups.Vendor.Steinberg.BlockEmbeddings
import ShortGroups.FiniteAlgebras

/-!
Pass from the rank-three presentation to our presentation. Blocks of
size four then give rank twelve. Every root joining different blocks
is the image of a matrix unit. For a root within one block, commute
two roots through an index in a different block.
-/

namespace ShortGroups.Kazhdan
noncomputable section

open GroupApproximation
open OAI.SourceBurnside OAI.SourceBurnside.Kernel

variable {R : Type} [Ring R] {n N : ℕ}

def root (x : SteinbergGenerator (Fin n) R) : Steinberg n R :=
  Steinberg.x ⟨x.row,x.column,x.row_ne_column⟩ x.coefficient

theorem laws (w : FreeGroup (SteinbergGenerator (Fin n) R))
    (h : w ∈ SteinbergGroup.relations) : FreeGroup.lift root w = 1 := by
  change SteinbergGroup.IsRelation w at h
  cases h with
  | add i j hij a b =>
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    apply mul_inv_eq_one.mpr
    exact (Steinberg.x_add ⟨i,j,hij⟩ a b).symm
  | commute i j k l hij hkl hjk hli a b =>
    simp only [map_commutatorElement,FreeGroup.lift_apply_of]
    exact (Steinberg.x_commute ⟨i,j,hij⟩ ⟨k,l,hkl⟩ hjk hli.symm a b).commutator_eq
  | adjacent i j k hij hjk hik a b =>
    simp only [map_mul,map_inv,map_commutatorElement,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (Steinberg.x_mul i j k hij hjk hik a b)

def project : SteinbergGroup (Fin n) R →* Steinberg n R :=
  PresentedGroup.toGroup laws

theorem project_surj : Function.Surjective (project (n := n) (R := R)) := by
  intro g
  refine PresentedGroup.generated_by _ project.range ?_ g
  rintro ⟨p,a⟩
  exact ⟨SteinbergGroup.x p.row p.col p.ne a, PresentedGroup.toGroup.of _⟩

theorem map_surj {S : Type} [Ring S] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Steinberg.map (n := n) f) := by
  intro g
  refine PresentedGroup.generated_by _ (Steinberg.map f).range ?_ g
  rintro ⟨p,a⟩
  obtain ⟨b,rfl⟩ := hf a
  exact ⟨Steinberg.x p b,Steinberg.map_x f p b⟩

theorem block_surj (hn : 3 ≤ n) :
    Function.Surjective (blockMap (n := n) (N := N) (R := R)) := by
  intro g
  refine PresentedGroup.generated_by _ blockMap.range ?_ g
  rintro ⟨⟨u,v,huv⟩,a⟩
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨k,hik,hkj⟩ := ShortGroups.Steinberg.Family.spare hn i j
  let p : Root n := ⟨i,k,hik⟩
  let q : Root n := ⟨k,j,hkj⟩
  refine ⟨bracket (Steinberg.x p (Matrix.single s s a))
    (Steinberg.x q (Matrix.single s t (1 : R))),?_⟩
  rw [map_bracket,blockMap_x,blockMap_x,blockRoot_single,blockRoot_single]
  exact (Steinberg.x_mul _ _ _ (blockIndex_ne hik s s) (blockIndex_ne hkj s t) huv a 1).trans
    (congrArg (Steinberg.x ⟨_,_,huv⟩) (mul_one a))

local notation "𝕜" => ZMod 2
variable [Algebra 𝕜 R] {X : Type}

abbrev Mat (N : ℕ) (R : Type) := Matrix (Fin N) (Fin N) R
abbrev Names (N : ℕ) (X : Type) := Fin N × Fin N × Option X

def entries (N : ℕ) (x : X → R) : Names N X → Mat N R :=
  fun (i,j,a) => Matrix.single i j ((a.map x).getD 1)

theorem entries_surj (N : ℕ) (x : X → R) (hx : Function.Surjective (FreeAlgebra.lift 𝕜 x)) :
    Function.Surjective (FreeAlgebra.lift 𝕜 (entries N x)) := by
  let f := FreeAlgebra.lift 𝕜 (entries N x)
  have gen (i j : Fin N) (a : Option X) : entries N x (i,j,a) ∈ f.range :=
    ⟨FreeAlgebra.ι 𝕜 (i,j,a),FreeAlgebra.lift_ι_apply _ _⟩
  intro A
  change A ∈ f.range
  induction A using Matrix.induction_on' with
  | h_zero => exact f.range.zero_mem
  | h_add A B hA hB => exact f.range.add_mem hA hB
  | h_std_basis i j a =>
    obtain ⟨w,rfl⟩ := hx a
    induction w using FreeAlgebra.induction generalizing i j with
    | grade0 c =>
      rw [AlgHom.commutes]
      rcases (show ∀ z : 𝕜, z = 0 ∨ z = 1 by decide) c with rfl | rfl
      · rw [map_zero,Matrix.single_zero]
        exact f.range.zero_mem
      · rw [map_one]
        exact gen i j none
    | grade1 k =>
      rw [FreeAlgebra.lift_ι_apply]
      exact gen i j (some k)
    | mul a b ha hb =>
      rw [map_mul,←Matrix.single_mul_single_same (j := i)]
      exact f.range.mul_mem (ha i i) (hb i j)
    | add a b ha hb =>
      rw [map_add,Matrix.single_add]
      exact f.range.add_mem (ha i j) (hb i j)


end
end ShortGroups.Kazhdan
