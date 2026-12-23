import ShortGroups.Tower
import Mathlib.Computability.Halting
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Lattice.Fold

/-! The two finite maxima and the reduction to the halting problem.
The syntax includes unused letters and empty words. Bounding the counts by n
retains a representative of every finite group of relator length ≤ n. -/
namespace ShortGroups

abbrev SyntaxAt (n : ℕ) :=
  Σ d : Fin (n+1), Σ r : Fin (n+1), Σ l : Fin r.val → Fin (n+1),
    (i : Fin r.val) → Fin (l i).val → Fin d.val × Bool

variable {n : ℕ}

def cost (p : SyntaxAt n) : ℕ := ∑ i, (p.2.2.1 i).val

def groupOf (p : SyntaxAt n) : Type :=
  PresentedGroup (Set.range (fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))))

instance (p : SyntaxAt n) : Group (groupOf p) := by
  unfold groupOf
  infer_instance

/-- Infinite groups contribute zero by the convention for Nat.card. -/
noncomputable def maxOrder (n : ℕ) : ℕ :=
  Finset.univ.sup (fun p : SyntaxAt n => if cost p ≤ n then Nat.card (groupOf p) else 0)

theorem order_le (p : SyntaxAt n) (hp : cost p ≤ n) : Nat.card (groupOf p) ≤ maxOrder n := by
  unfold maxOrder
  exact le_trans (by simp [hp]) (Finset.le_sup (Finset.mem_univ p))

abbrev Tape (b : ℕ) := Σ l : Fin (b+1), Fin l.val → Bool
abbrev Machine := List Bool → Option ℕ

def input {b : ℕ} (p : Tape b) : List Bool := List.ofFn p.2

def busy (M : Machine) (b : ℕ) : ℕ :=
  Finset.univ.sup (fun p : Tape b => (M (input p)).getD 0)

/-- Decide finiteness and bound order from the two properties of the algebra
and the root injection. The construction of these data is in the paper. -/
structure Realization (M : Machine) (p : List Bool) (n : ℕ) where
  tower : Tower (fun t => M p = some t)
  presentation : SyntaxAt n
  fits : cost presentation ≤ n
  finite : tower.boundedAt 0 → Finite (groupOf presentation)
  inject : ∀ l, tower.live 0 l → Nonempty (Fin l ↪ groupOf presentation)

namespace Realization
variable {M : Machine} {p : List Bool} (D : Realization M p n)

theorem finite_iff : Finite (groupOf D.presentation) ↔ ∃ t, M p = some t := by
  refine Iff.trans ?_ D.tower.bounded_iff
  refine ⟨fun h => ?_, D.finite⟩
  letI := h
  refine ⟨Nat.card (groupOf D.presentation), fun l hl => ?_⟩
  obtain ⟨f⟩ := D.inject l hl
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f f.injective

theorem time_le {t : ℕ} (ht : M p = some t) : t ≤ Nat.card (groupOf D.presentation) := by
  haveI := D.finite_iff.mpr ⟨t,ht⟩
  obtain ⟨r, hr, hle⟩ := D.tower.long_word t (fun s hs =>
    le_of_eq (Option.some.inj (ht.symm.trans hs)))
  obtain ⟨f⟩ := D.inject r hr
  exact hle.trans (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f f.injective)

include D in
theorem time_le_max {t : ℕ} (ht : M p = some t) : t ≤ maxOrder n :=
  (D.time_le ht).trans (order_le _ D.fits)

end Realization

variable {M : Machine} {b : ℕ}

theorem lower (compile : ∀ p : Tape b, Nonempty (Realization M (input p) n)) :
    busy M b ≤ maxOrder n := by
  apply Finset.sup_le
  intro p _
  obtain ⟨D⟩ := compile p
  cases h : M (input p) with
  | none => exact Nat.zero_le _
  | some t => exact D.time_le_max h

theorem upper (describe : ∀ p : SyntaxAt n, cost p ≤ n → Finite (groupOf p) →
    ∃ (q : Tape b) (t : ℕ), M (input q) = some t ∧ Nat.card (groupOf p) ≤ t) :
    maxOrder n ≤ busy M b := by
  apply Finset.sup_le
  intro p _
  split
  next hp =>
    cases finite_or_infinite (groupOf p) with
    | inl h =>
      obtain ⟨q,t,hq,le⟩ := describe p hp h
      unfold busy
      exact le.trans (le_trans (by simp [hq]) (Finset.le_sup (Finset.mem_univ q)))
    | inr h => simp [Nat.card_eq_zero_of_infinite]
  next => exact Nat.zero_le _

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- Any majorant supplies a cutoff, even if the presentation is never examined. -/
theorem cutoff {pack : Code → List Bool} {budget : Code → ℕ}
    (compile : ∀ c, Nonempty (Realization M (pack c) (budget c)))
    (simulate : ∀ c, (c.eval 0).Dom → ∃ t, M (pack c) = some t ∧ (evaln t c 0).isSome)
    {f : ℕ → ℕ} (major : ∀ k, maxOrder k ≤ f k) (c : Code) :
    (c.eval 0).Dom ↔ (evaln (f (budget c)) c 0).isSome := by
  constructor
  · intro h
    obtain ⟨t,ht,success⟩ := simulate c h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨D⟩ := compile c
    exact Option.isSome_iff_exists.mpr ⟨x, evaln_mono ((D.time_le_max ht).trans (major _)) hx⟩
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩

theorem no_computable_majorant {pack : Code → List Bool} {budget : Code → ℕ}
    (hb : Computable budget)
    (compile : ∀ c, Nonempty (Realization M (pack c) (budget c)))
    (simulate : ∀ c, (c.eval 0).Dom → ∃ t, M (pack c) = some t ∧ (evaln t c 0).isSome)
    {f : ℕ → ℕ} (major : ∀ k, maxOrder k ≤ f k) : ¬ Computable f := by
  intro hf
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => (evaln (f (budget c)) c 0).isSome, ?_,
    funext fun c => propext (cutoff compile simulate major c)⟩
  exact Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
    (((hf.comp hb).pair Computable.id).pair (Computable.const 0)))

end ShortGroups
