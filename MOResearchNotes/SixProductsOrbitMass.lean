import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! Orbit masses for a finite group acting on a finite set. In the index
comparison for six products, the group is a point stabilizer and its finite
set is the coset space of the reflection subgroup. -/

namespace MOResearchNotes.SixProducts

open MulAction
open scoped Classical

/-- The sum of reciprocal stabilizer orders, with one term per orbit. -/
theorem orbit_mass (K T : Type*) [Group K] [Fintype K] [Fintype T] [MulAction K T]
    (rep : Quotient (orbitRel K T) → T) (hrep : Function.LeftInverse Quotient.mk'' rep) :
    ∑ o, (1 : ℚ) / Nat.card (stabilizer K (rep o)) = (Nat.card T : ℚ) / Nat.card K := by
  classical
  have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply (eq_div_iff hK).2
  rw [Finset.sum_mul]
  calc
    _ = ∑ o, (Nat.card (K ⧸ stabilizer K (rep o)) : ℚ) := by
      apply Finset.sum_congr rfl
      intro o _
      let S := stabilizer K (rep o)
      have hS : (Nat.card S : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      have hcard : (Nat.card (K ⧸ S) : ℚ) * Nat.card S = Nat.card K := by
        exact_mod_cast S.index_mul_card
      change 1 / (Nat.card S : ℚ) * Nat.card K = (Nat.card (K ⧸ S) : ℚ)
      rw [← hcard]
      field_simp
    _ = Nat.card T := by
      have h := Fintype.card_congr (selfEquivSigmaOrbitsQuotientStabilizer' K T hrep)
      rw [Fintype.card_sigma] at h
      simp only [Nat.card_eq_fintype_card]
      exact_mod_cast h.symm

/-- A finite subgroup `K` acting by left translation on `G/H` contributes
`[G : H] / |K|` in total, one reciprocal stabilizer order per double coset. -/
theorem coset_orbit_mass {G : Type*} [Group G] (H K : Subgroup G)
    [Fintype K] [Fintype (G ⧸ H)] :
    ∑ o : Quotient (orbitRel K (G ⧸ H)), (1 : ℚ) / Nat.card (stabilizer K o.out) =
      (H.index : ℚ) / Nat.card K := by
  simpa only [Subgroup.index_eq_card] using
    orbit_mass K (G ⧸ H) Quotient.out Quotient.out_eq'

end MOResearchNotes.SixProducts
