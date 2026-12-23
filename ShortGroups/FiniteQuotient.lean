import ShortGroups.Algebra

/-!
Every finite list of relations in a free associative algebra over the
two-element field can be evaluated by a finite arithmetic circuit.
Apply the presentation compiler without specifying a budget in advance.
-/

namespace ShortGroups.Paper

open Steinberg Selector

variable {A : Type}

local notation "R" => FreeAlgebra (ZMod 2) A
local notation "inputs" => (({0,1} : Set R) ∪ Set.range (FreeAlgebra.ι (ZMod 2) (X := A)))

/-- Extend an existing circuit by a formula for one additional element. -/
private theorem append_formula (x : R) {n : ℕ} {T : Set R}
    (d : Built inputs n T) (base : inputs ⊆ T) :
    ∃ m U, Built inputs m U ∧ T ⊆ U ∧ x ∈ U := by
  induction x using FreeAlgebra.induction generalizing n T with
  | grade0 c =>
    refine ⟨n,T,d,Set.Subset.rfl,base (Or.inl ?_)⟩
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp
  | grade1 i =>
    exact ⟨n,T,d,Set.Subset.rfl,base (Or.inr ⟨i,rfl⟩)⟩
  | mul x y hx hy =>
    obtain ⟨m,U,du,tu,xu⟩ := hx d base
    obtain ⟨k,V,dv,uv,yv⟩ := hy du (base.trans tu)
    exact ⟨k+1,_,dv.mul (uv xu) yv,(tu.trans uv).trans (Set.subset_insert _ _),
      Set.mem_insert _ _⟩
  | add x y hx hy =>
    obtain ⟨m,U,du,tu,xu⟩ := hx d base
    obtain ⟨k,V,dv,uv,yv⟩ := hy du (base.trans tu)
    exact ⟨k+1,_,dv.add (uv xu) yv,(tu.trans uv).trans (Set.subset_insert _ _),
      Set.mem_insert _ _⟩

theorem finite_circuit (s : Finset R) :
    ∃ m U, Built inputs m U ∧ inputs ⊆ U ∧ (s : Set R) ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,inputs,Built.start,Set.Subset.rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨n,T,d,base,seen⟩ := ih
    obtain ⟨m,U,du,tu,xu⟩ := append_formula x d base
    exact ⟨m,U,du,base.trans tu,by
      rw [Finset.coe_insert]
      exact Set.insert_subset xu (seen.trans tu)⟩

/-- Finite presentation of the Steinberg group of an arbitrary finitely
presented associative algebra, in the paper's ordinary signed-letter syntax. -/
theorem finite_quotient [Fintype A] (S : Set R) (h : S.Finite) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧
      Nonempty (St 5 (TwoSidedIdeal.span S).ringCon.Quotient ≃* groupOf p) := by
  classical
  obtain ⟨m,U,d,_,hs⟩ := finite_circuit h.toFinset
  have base := free (A := A) (fun f => ⟨f.extend,f.extend_x⟩) short_hom_ext
  have built := Paper.compile h.toFinset base d hs le_rfl
  rw [Set.Finite.coe_toFinset] at built
  exact ⟨_,built⟩

end ShortGroups.Paper
