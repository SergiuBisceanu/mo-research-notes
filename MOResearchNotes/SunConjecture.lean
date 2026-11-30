import MOResearchNotes.BorderedLegendreDeterminant
import MOResearchNotes.SunSpectrum
import MOResearchNotes.SunNonvanishing
import MOResearchNotes.Jacobsthal

/-! # The uniform square in Sun's bordered determinant

The positive square root is chosen once at a primitive root; the verified
column permutation carries it to every quadratic nonresidue. -/
namespace MOResearchNotes.SunConjecture
open MOResearchNotes.BorderedLegendreDeterminant MOResearchNotes.LegendreCoefficients
open Polynomial
open scoped Classical

abbrev K (k : ℕ) := CyclotomicField (2*(k+1)) ℚ

def JacobsthalEvaluation (p : ℕ) [Fact p.Prime] (y : ℤ) : Prop :=
  ∀ g : ZMod p, IsPrimitiveRoot g (p-1) →
    |∑ u : ZMod p, quadraticChar (ZMod p) (u*(u^2+g))| = 4*y

theorem uniform_square (p k : ℕ) [Fact p.Prime] (hp : p=4*(k+1)+1) (y : ℤ)
    (hjac : JacobsthalEvaluation p y) :
    ∃ t : ℤ, 0<t ∧ ((k:ℤ)+1) ∣ t ∧
      ∀ d : ℤ, legendreSym p d = -1 → |borderedDet p d| = 2^(2*(k+1))*y*t^2 := by
  letI := IsCyclotomicExtension.isGalois {2*(k+1)} ℚ (K k)
  obtain ⟨g,hg⟩ := exists_generator hp
  have hp' : p-1=4*(k+1) := by omega
  have hg' : IsPrimitiveRoot g (p-1) := hp' ▸ hg
  have hχ := primitive_character hp hg
  have hc : legendreCoeff p (2*(k+1)) g = coefficient (k:=k) g := by
    funext j
    simp [legendreCoeff,coefficient,squareAt,pow_mul]
  have hval : legendreSym p (g.val:ℤ) = -1 := by simpa [legendreSym] using hχ
  have eval := hjac g hg'
  rw [jacobsthal_mode p k hp hg' hχ,abs_mul] at eval
  norm_num at eval
  have root := IsCyclotomicExtension.zeta_spec (2*(k+1)) ℚ (K k)
  have nz : borderedDet p (g.val:ℤ) ≠ 0 := MOResearchNotes.SunNonvanishing.determinant_nonzero hp (g.val:ℤ) (by simpa using generator_nonzero hg)
  obtain ⟨t,ht,hdv,heq⟩ := square_of_sawin p (g.val:ℤ) y k root
    (legendreCoeff p (2*(k+1)) g) (hc ▸ coefficient_reflection hp hg)
    (hc ▸ coefficient_unit hp hg) (MOResearchNotes.SunSpectrum.sawin hp hg root) (by omega) nz
  refine ⟨t,ht,hdv, fun d hd => ?_⟩
  have eq := absolute_independence hp (g.val:ℤ) d hval hd
  exact eq.trans heq

/-- Sun's conjecture, with the additional divisibility by m. A single
positive integer works simultaneously for every quadratic nonresidue. -/
theorem sun (p m : ℕ) [Fact p.Prime] (hp : p=4*m+1) (x y : ℤ)
    (hy : 0<y) (hrep : x^2+4*y^2=(p:ℤ)) :
    ∃ t : ℤ, 0<t ∧ (m:ℤ) ∣ t ∧
      ∀ d : ℤ, legendreSym p d = -1 → |borderedDet p d| = 2^(2*m)*y*t^2 := by
  cases m with
  | zero =>
    have := (Fact.out : p.Prime).two_le
    omega
  | succ k =>
    exact uniform_square p k hp y (fun _ hg => MOResearchNotes.Jacobsthal.evaluation hp hy.le hrep hg)

end MOResearchNotes.SunConjecture
