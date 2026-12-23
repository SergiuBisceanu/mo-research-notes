import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two

/-! The cancellation in a freely permutable interval of colours.
The matrices are allowed to repeat, and their products need not commute. -/
namespace ShortGroups.Palette

open MultilinearMap

/-- In characteristic two the symmetrized product is an alternating map.
This form isolates the dimension argument from the particular matrix algebra. -/
theorem cancel {A : Type*} [Ring A] [Algebra (ZMod 2) A] [Module.Finite (ZMod 2) A]
    {r : ℕ} (X : Fin r → A) (large : Module.finrank (ZMod 2) A < r) :
    ∑ σ : Equiv.Perm (Fin r), (List.ofFn fun i => X (σ i)).prod = 0 := by
  let f := MultilinearMap.mkPiAlgebraFin (ZMod 2) r A
  have dep : ¬ LinearIndependent (ZMod 2) X := by
    intro hi
    have le := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at le
    exact large.not_ge le
  have h := (alternatization f).map_linearDependent X dep
  rw [alternatization_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro σ _
  unfold f
  rw [domDomCongr_apply,mkPiAlgebraFin_apply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq|eq <;>
    simp [eq, Units.smul_def, ZModModule.neg_eq_self]

/-- Every permutation of a fixed run represents the same class. Its total
matrix weight vanishes as soon as the run is longer than d squared. -/
theorem matrix_cancel {d r : ℕ} (X : Fin r → Matrix (Fin d) (Fin d) (ZMod 2))
    (large : d^2 < r) :
    ∑ σ : Equiv.Perm (Fin r), (List.ofFn fun i => X (σ i)).prod = 0 := by
  apply cancel X
  simpa [Module.finrank_matrix,pow_two] using large

end ShortGroups.Palette
