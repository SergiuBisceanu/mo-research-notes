import ShortGroups.KazhdanIndex
import ShortGroups.KazhdanRoots
import ShortGroups.Vendor.GroupApproximation.Steinberg.FreePropertyT

/-!
For property (T) write the twelve indices as three blocks of four.
An elementary block is a product of commuting elementary matrices.
The Steinberg relations already give the required map before passing
to matrices, so the kernel of the matrix representation is retained.
-/

namespace ShortGroups.Kazhdan

open GroupApproximation
open Steinberg
universe v

local notation "𝕜" => ZMod 2
variable {R : Type} [Ring R] [Algebra 𝕜 R]

theorem rank_three {X : Type} [Fintype X] (x : X → R)
    (hx : Function.Surjective (FreeAlgebra.lift 𝕜 x)) :
    HasKazhdanPropertyT.{0,v} (St 3 R) := by
  apply HasKazhdanPropertyT.of_surjective _
    (map_surj (n := 3) (FreeAlgebra.lift 𝕜 x).toRingHom hx)
  apply HasKazhdanPropertyT.of_surjective _ project_surj
  exact SteinbergFreePropertyT.freeSteinberg_hasKazhdanPropertyT X

theorem blocks (m : ℕ) {X : Type} [Fintype X] (x : X → R)
    (hx : Function.Surjective (FreeAlgebra.lift 𝕜 x)) :
    HasKazhdanPropertyT.{0,v} (St (3*m) R) :=
  HasKazhdanPropertyT.of_surjective _ (block_surj (n := 3) (N := m) le_rfl)
    (rank_three (entries m x) (entries_surj m x hx))

theorem rank_twelve (h : FP R) : HasKazhdanPropertyT.{0,v} (St 12 R) := by
  obtain ⟨X,_,x,_,_,hp⟩ := h.unpack
  exact blocks 4 x hp.source

theorem congruence (h : FP R) {F : Type} [Group F] [Finite F] (π : St 12 R →* F) :
    HasKazhdanPropertyT.{0,v} π.ker := by
  letI := Subgroup.finiteIndex_ker π
  exact finite_index (rank_twelve h)


end ShortGroups.Kazhdan
