import ShortGroups.Tietze

namespace ShortGroups.Paper
noncomputable section
open Steinberg
variable {n m : ℕ}

theorem aux {H : Type} [Group H] {R : Type} [Ring R] {S T : Set R} (s : Finset R)
    (base : HasNames n ((roots 5 R).wire '' S))
    (d : Selector.Built S m T) (kill : (s : Set R) ⊆ T)
    (π : St 5 R →* H) (onto : Function.Surjective π)
    (ker : π.ker = Subgroup.normalClosure (extra 5 (s : Set R))) {b : ℕ} (size : n + m * 100 + s.card * 20 ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧
      Nonempty (H ≃* groupOf p) := by
  classical
  have named := definitions base ((roots 5 R).name_circuit (by decide) d)
  let x : ↥s → Root 5 → St 5 R := fun a => (roots 5 R).wire a.val
  have h (a : ↥s) : x a ∈ (roots 5 R).wire '' T := Set.mem_image_of_mem _ (kill a.property)
  have eq : Set.range (fun j : ↥s × Root 5 => x j.1 j.2) = extra 5 (s : Set R) := by
    ext y
    constructor
    · rintro ⟨⟨a,p⟩,rfl⟩
      exact ⟨a,a.property,p,rfl⟩
    · rintro ⟨a,ha,p,rfl⟩
      exact ⟨(⟨a,ha⟩,p),rfl⟩
  apply finish named x h π onto
  · exact ker.trans (congrArg Subgroup.normalClosure eq.symm)
  · rw [Fintype.card_coe]
    exact size

/-- Start with a presentation of the ambient Steinberg group that names the
input roots. Each arithmetic operation costs at most 100 letters, each output
at most 20. Both charges include the new relators and names. -/
theorem compile {R : Type} [Ring R] {S T : Set R} (s : Finset R)
    (base : HasNames n ((roots 5 R).wire '' S))
    (d : Selector.Built S m T) (kill : (s : Set R) ⊆ T)
    {b : ℕ} (size : n + m * 100 + s.card * 20 ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧
      Nonempty (St 5 (TwoSidedIdeal.span (s : Set R)).ringCon.Quotient ≃* groupOf p) := by
  exact aux s base d kill (reduce 5 (s : Set R)) (reduce_surjective 5 (s : Set R))
    (reduce_kernel 5 (s : Set R) (by decide)) size

end
end ShortGroups.Paper
