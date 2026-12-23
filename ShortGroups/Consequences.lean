import ShortGroups.Deadline
import ShortGroups.Search
import ShortGroups.Reduction

/-!
The computation-theoretic consequences, conditional on the specified uniform
local rules and interpreter interfaces. No assumed group construction or
growth bound is used here.
-/

namespace ShortGroups
open Span.Presentation Nat.Partrec
noncomputable section

def Executes (M A : Machine) (tag : List Bool) : Prop :=
  ∀ xs t, A xs = some t → ∃ s, M (tag ++ xs) = some s ∧ t ≤ s

variable {M A : Machine} {tag : List Bool} {n : ℕ}

theorem Executes.bound (h : Executes M A tag) {a b : ℕ} (size : tag.length+a ≤ b) :
    busy A a ≤ busy M b := by
  apply Finset.sup_le
  intro p _
  cases e : A (input p) with
  | none => exact Nat.zero_le _
  | some t =>
    obtain ⟨s,hs,hle⟩ := h _ _ e
    let x := tag ++ input p
    have le : x.length ≤ b := by
      have := p.1.isLt
      simp only [x,List.length_append,input,List.length_ofFn]
      omega
    let q : Tape b := ⟨⟨x.length, Nat.lt_succ_of_le le⟩,x.get⟩
    have eq : input q = x := List.ofFn_get _
    exact hle.trans (le_trans (by rw [eq]; exact le_of_eq (by simp [x,hs]))
      (Finset.le_sup (Finset.mem_univ q)))

namespace Rules

variable {R : Rules M} (I : R.Implements)
include I

theorem bit_bounds {tagS : List Bool} (search : Executes M Search.run tagS) (hn : 16 ≤ n) :
    busy M (n * Nat.log 2 n) ≤ maxOrder (scale (@Fintype.card _ (R.finite 0)) * n) ∧
    maxOrder n ≤ busy M (tagS.length + 12 * n * Nat.log 2 n) :=
  ⟨lower_bound I n hn, Search.simulated tagS search (by omega)⟩

theorem machine_lower (exec : Executes M Deadline.machine tag) :
    ∃ C, ∀ n ≥ 16, busy Deadline.machine (n * Nat.log 2 n) ≤ maxOrder (C*n) := by
  refine ⟨scale (@Fintype.card _ (R.finite 0)) * (tag.length+1),fun n hn => ?_⟩
  let m := (tag.length + 1) * n
  have nm : n ≤ m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have lg : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have h : tag.length ≤ tag.length * n * Nat.log 2 n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans (Nat.le_mul_of_pos_right _ lg)
  have sc : tag.length + n * Nat.log 2 n ≤ m * Nat.log 2 m := by
    refine le_trans ?_ (Nat.mul_le_mul_left m (Nat.log_mono_right nm))
    unfold m
    rw [add_mul,one_mul,add_mul]
    exact Nat.add_le_add_right h _
  rw [Nat.mul_assoc]
  exact (exec.bound sc).trans (lower_bound I m (by omega))

theorem halting_cutoff (exec : Executes M Deadline.machine tag) :
    ∃ budget : Code → ℕ, Computable budget ∧
      ∀ f : ℕ → ℕ, (∀ n, maxOrder n ≤ f n) → ∀ c : Code,
        (c.eval 0).Dom ↔ (Code.evaln (f (budget c)) c 0).isSome := by
  obtain ⟨C,h⟩ := machine_lower I exec
  exact ⟨Deadline.budget C,Deadline.budget_computable C,fun _ => Deadline.cutoff h⟩

theorem noncomputable_order (exec : Executes M Deadline.machine tag) :
    ¬ Computable maxOrder := by
  obtain ⟨_,h⟩ := machine_lower I exec
  exact Deadline.no_computable_majorant h (fun _ => le_rfl)

theorem eventually_larger (exec : Executes M Deadline.machine tag)
    {f : ℕ → ℕ} (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < maxOrder n := by
  obtain ⟨_,h⟩ := machine_lower I exec
  exact Deadline.dominates h hf

end Rules
end
end ShortGroups
