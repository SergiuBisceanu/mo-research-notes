import Mathlib.Analysis.InnerProductSpace.Basic

/- This elementary definition, used by the port, entered mathlib after 4.24. -/
namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fixedSubmodule (T : E →ₗ[ℝ] E) : Submodule ℝ E where
  carrier := {x | T x = x}
  zero_mem' := map_zero T
  add_mem' {x y} hx hy := (map_add T x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r x hx := (map_smul T r x).trans (congrArg (r • ·) hx)

theorem mem_fixedSubmodule_iff {T : E →ₗ[ℝ] E} {x : E} :
    x ∈ T.fixedSubmodule ↔ T x = x := Iff.rfl
end LinearMap
