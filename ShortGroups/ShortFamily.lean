import ShortGroups.Roots
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Algebra.ZMod

/-!
The small set of Steinberg relations used for a free associative algebra over
the two-element field. Only monomials of degree at most two occur.
-/

namespace ShortGroups.Steinberg

abbrev ShortWord (A : Type) := {w : List A // w.length ≤ 2}

noncomputable def monomial {A : Type} (w : ShortWord A) :=
  (w.val.map (FreeAlgebra.ι (ZMod 2))).prod

/-- Short relations in rank five or higher. -/
structure ShortFamily (A G : Type) [Group G] (extra : ℕ := 0) where
  x : Root (extra + 5) → ShortWord A → G
  square : ∀ p u, x p u * x p u = 1
  commute : ∀ p q, p.col ≠ q.row → p.row ≠ q.col →
    ∀ u v, x p u * x q v = x q v * x p u
  prod : ∀ i j k (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (u v : ShortWord A)
    (h : u.val.length + v.val.length ≤ 2),
    x ⟨i,j,ij⟩ u * x ⟨j,k,jk⟩ v =
      x ⟨i,k,ik⟩ ⟨u.val ++ v.val, by simpa using h⟩ * (x ⟨j,k,jk⟩ v * x ⟨i,j,ij⟩ u)

end ShortGroups.Steinberg
