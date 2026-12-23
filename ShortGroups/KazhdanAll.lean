import ShortGroups.Kazhdan
import ShortGroups.KazhdanBlocks
import Mathlib.Algebra.BigOperators.Pi

/-!
For ranks not divisible by three, the three blocks may have unequal
sizes. Each individual entry belongs to a rank-three group, so the
same control estimate applies there. A rectangular block has at most
n² entries and their displacements add by the triangle inequality.
-/

namespace ShortGroups.Kazhdan
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open GroupApproximation GroupApproximation.SteinbergFreePropertyT
open Blocks

universe v

local notation "𝕜" => ZMod 2
variable {n : ℕ} {R X : Type} [Ring R] [Algebra 𝕜 R]

theorem triple (hn : 3 ≤ n) (p : Root n) :
    ∃ f : Fin 3 ↪ Fin n, f 0 = p.row ∧ f 1 = p.col := by
  obtain ⟨j,hj,hk⟩ := outside hn p
  let f : Fin 3 → Fin n := ![p.row,p.col,j]
  have h : Function.Injective f := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [f,hj,hk,hj.symm,hk.symm,p.ne,p.ne.symm]
  exact ⟨⟨f,h⟩,rfl,rfl⟩

def onTriple (r : X → R) (i : Fin 3 ↪ Fin n) :
    SteinbergGroup (Fin 3) (FreeAlgebra 𝕜 X) →* Steinberg n R :=
  (coordinateMap i i.injective).comp
    ((OAI.SourceBurnside.Steinberg.map (FreeAlgebra.lift 𝕜 r).toRingHom).comp project)

theorem transfer (r : X → R) (hr : Function.Surjective (FreeAlgebra.lift 𝕜 r))
    (hn : 3 ≤ n) (p : Root n) (a : R) :
    ∃ i : Fin 3 ↪ Fin n, ∃ g ∈ (SteinbergGroup.a2System (R := FreeAlgebra 𝕜 X)).rootSet,
      onTriple r i g = x p a := by
  obtain ⟨i,hi,hj⟩ := triple hn p
  obtain ⟨b,rfl⟩ := hr a
  let q : Root 3 := ⟨0,1,by decide⟩
  let g := SteinbergGroup.x q.row q.col q.ne b
  refine ⟨i,g,⟨q.row,q.col,q.ne,b,rfl⟩,?_⟩
  have E : project g = x q b := PresentedGroup.toGroup.of _
  have P : q.map i i.injective = p := by
    cases p
    simp [q,OAI.SourceBurnside.Root.map,hi,hj]
  rw [onTriple,MonoidHom.comp_apply,MonoidHom.comp_apply,E,map_x,coordinateMap_x,P]
  rfl

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem triangle {G : Type} [Group G] (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (z : E) (g h : G) :
    ‖ρ (g*h) z - z‖ ≤ ‖ρ g z - z‖ + ‖ρ h z - z‖ := by
  rw [map_mul]
  change ‖ρ g (ρ h z) - z‖ ≤ _
  rw [show ρ g (ρ h z) - z = (ρ g z - z) + ρ g (ρ h z - z) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (le_of_eq (by rw [LinearIsometryEquiv.norm_map]))

omit [Algebra 𝕜 R] in
theorem rectangle (ρ : Steinberg n R →* (E ≃ₗᵢ[ℝ] E)) (z : E) (B : ℝ) (hB : 0 < B)
    (bound : ∀ (p : Root n) (a : R), ‖ρ (x p a) z - z‖ < B)
    {A C : Finset (Fin n)} {d : Disjoint A C} {g : Steinberg n R}
    (hg : g ∈ Strip A C d) :
    ‖ρ g z - z‖ < ((n : ℝ)^2 + 1) * B := by
  classical
  obtain ⟨v,rfl⟩ := strip_le_range _ _ _ hg
  have step (S : Finset (RectIndex A C)) :
      ‖ρ (rectRoot A C d (∏ i ∈ S, Pi.mulSingle i (v i))) z - z‖ ≤ S.card * B := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,map_mul,Finset.card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      apply (triangle ρ z _ _).trans
      refine add_le_add ?_ ih
      rw [show v i = Multiplicative.ofAdd (v i).toAdd from rfl,rectRoot_single]
      exact (bound _ _).le
  have count : Fintype.card (RectIndex A C) ≤ n^2 := by
    unfold RectIndex
    rw [Fintype.card_prod,sq]
    exact Nat.mul_le_mul (by simpa using Fintype.card_subtype_le (fun i => i ∈ A))
      (by simpa using Fintype.card_subtype_le (fun i => i ∈ C))
  have base := step Finset.univ
  rw [Finset.univ_prod_mulSingle,Finset.card_univ] at base
  apply lt_of_le_of_lt base
  apply mul_lt_mul_of_pos_right _ hB
  have count' : (Fintype.card (RectIndex A C) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast count
  linarith

variable [Fintype X]

open Classical in
def tests (n : ℕ) (r : X → R) : Finset (Steinberg n R) :=
  Finset.univ.biUnion fun i : Fin 3 ↪ Fin n =>
    (SteinbergGroup.finiteControlSet X).image (onTriple r i)

theorem control (hn : 3 ≤ n) (r : X → R) (hr : Function.Surjective (FreeAlgebra.lift 𝕜 r))
    (f : Fin n → Fin 3) (hf : Function.Surjective f) :
    ControlsSubsetDisplacement.{0,v} (Steinberg n R) (tests n r)
      (grading f hf).rootSet (((n : ℝ)^2 + 1) * (12 * Fintype.card X + 13)) := by
  classical
  intro F _ _ _ ρ z hz δ hδ hnear g hg
  have bound (p : Root n) (a : R) :
      ‖ρ (x p a) z - z‖ < (12 * Fintype.card X + 13 : ℝ) * δ := by
    obtain ⟨i,u,hu,eq⟩ := transfer r hr hn p a
    rw [←eq]
    apply finiteControlSet_controls_rootSet X F (ρ.comp (onTriple r i)) z hz δ hδ _ u hu
    intro w hw
    exact hnear _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩)
  obtain ⟨i,j,hij,H⟩ := hg
  rw [mul_assoc]
  exact rectangle ρ z _ (by positivity) bound H

theorem finite_generators (hn : 3 ≤ n) (r : X → R)
    (hr : Function.Surjective (FreeAlgebra.lift 𝕜 r)) :
    HasKazhdanPropertyT.{0,v} (Steinberg n R) := by
  let f := Function.invFun (Fin.castLE hn)
  have hf : Function.Surjective f := Function.invFun_surjective (Fin.castLE_injective hn)
  have pair : ∃ ε : ℝ, IsKazhdanSubset.{0,v} (Steinberg n R) (grading f hf).rootSet ε := by
    apply A2MagicHilbert.exists_rootSet_isKazhdan (grading f hf) 2 (by decide)
    exact exponent f
  obtain ⟨ε,hε⟩ := pair
  exact ⟨_,_,hε.to_pair_of_controls (show 0 < ((n : ℝ)^2 + 1) * (12 * Fintype.card X + 13)
    by positivity) (control hn r hr f hf)⟩

theorem all_ranks (hn : 3 ≤ n) (h : FP R) :
    HasKazhdanPropertyT.{0,v} (Steinberg n R) := by
  obtain ⟨_,_,x,_,_,hp⟩ := h.unpack
  exact finite_generators hn x hp.source

theorem rank_five (h : FP R) : HasKazhdanPropertyT.{0,v} (Steinberg 5 R) :=
  all_ranks (by decide) h


end
end ShortGroups.Kazhdan
