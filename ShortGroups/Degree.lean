import ShortGroups.Oracle
import ShortGroups.Consequences

/-!
The degree comparison. For each presentation we ask whether there is
a finite cover at all, and whether there is one of size at most m.
A positive answer to just the first question rules out m as an upper
bound. In the converse direction a single value of any majorant supplies
the time limit for the bounded universal evaluator.
-/

namespace ShortGroups
noncomputable section

namespace Search
namespace Raw
open Primrec

def charge (x : Data) := x.2.2.flatten.length

theorem charge_view {n : ℕ} (p : SyntaxAt n) : charge (view p) = cost p := by
  simp only [charge,view,Coding.rows,List.length_flatten,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,List.length_ofFn,cost]

theorem finite_view {n : ℕ} (p : SyntaxAt n) :
    (∃ t, Pass (view p) t) ↔ Finite (groupOf p) := by
  constructor
  · rintro ⟨t,h⟩
    rw [← presented]
    exact (test_bound _ ((pass_iff p t).mp h)).1
  · rw [← presented]
    intro h
    obtain ⟨t,_,e⟩ := finite_test (relators p) 0
    exact ⟨t,(pass_iff p t).mpr e⟩

def entries (a : ℕ) := data a.unpair.1

def item (z : ℕ) := (entries z.unpair.1).getD z.unpair.2 (0,0,[])

def Accept (z s : ℕ) :=
  ((item z).1 = z.unpair.1.unpair.1 ∧ charge (item z) ≤ z.unpair.1.unpair.1) ∧ Pass (item z) s

def Below (z s : ℕ) := Small (item z,z.unpair.1.unpair.2) s

def bad (z : ℕ) := flag (∃ s, Accept z s) - flag (∃ s, Below z s)

theorem entries_pr : Primrec entries := data_pr.comp (fst.comp unpair)

theorem item_pr : Primrec item :=
  (list_getD (0,0,[])).comp (entries_pr.comp (fst.comp unpair)) (snd.comp unpair)

theorem accept_pr : PrimrecRel Accept := by
  have hn : Primrec (fun z : ℕ => z.unpair.1.unpair.1) :=
    fst.comp (unpair.comp (fst.comp unpair))
  have hc : Primrec charge := list_length.comp (list_flatten.comp (snd.comp snd))
  exact ((Primrec.eq.comp (fst.comp (item_pr.comp fst)) (hn.comp fst)).and
    (nat_le.comp (hc.comp (item_pr.comp fst)) (hn.comp fst))).and
      (pass_pr.comp (item_pr.comp fst) snd)

theorem below_pr : PrimrecRel Below :=
  small_pr.comp ((item_pr.comp fst).pair
    (snd.comp (unpair.comp (fst.comp (unpair.comp fst))))) snd

theorem relative_bad : Relative halts bad :=
  Relative.combine nat_sub.to_comp (Relative.question accept_pr) (Relative.question below_pr)

theorem bad_zero (z : ℕ) : bad z = 0 ↔ ((∃ t, Accept z t) → ∃ t, Below z t) := by
  classical
  by_cases a : ∃ t, Accept z t <;> by_cases b : ∃ t, Below z t <;> simp [bad,flag,a,b]

def failures (a : ℕ) := Relative.total bad a (entries a).length

theorem relative_failures : Relative halts failures :=
  relative_bad.bounded_sum (list_length.comp entries_pr).to_comp

theorem failures_zero (n m : ℕ) : failures (Nat.pair n m) = 0 ↔ maxOrder n ≤ m := by
  rw [failures,Relative.total_zero]
  simp only [entries,Nat.unpair_pair,bad_zero,Accept,Below]
  have at_index (i : ℕ) (hi : i < (data n).length) :
      item (Nat.pair (Nat.pair n m) i) = (data n)[i] := by
    simp [item,entries,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  constructor
  · intro h
    apply Finset.sup_le
    intro p _
    split
    next hp =>
      rcases finite_or_infinite (groupOf p) with fin|inf
      · have hv : view p ∈ data n := mem_data.mpr ⟨n,le_rfl,p,rfl⟩
        obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
        have h' := h i hi
        rw [at_index _ hi,e,charge_view] at h'
        obtain ⟨s,hs⟩ := (finite_view p).mpr fin
        exact ((small_iff p).mp (h' ⟨s,⟨rfl,hp⟩,hs⟩)).2
      · simp [Nat.card_eq_zero_of_infinite]
    next => exact Nat.zero_le _
  · intro h i hi
    rw [at_index _ hi]
    obtain ⟨d,_,p,e⟩ := mem_data.mp (List.getElem_mem hi)
    rw [← e,charge_view]
    rintro ⟨s,⟨eq,hp⟩,hs⟩
    change d = n at eq
    subst d
    exact (small_iff p).mpr ⟨(finite_view p).mp ⟨s,hs⟩,(order_le p hp).trans h⟩

end Raw

/-- This direction uses no local simulation or growth hypothesis. -/
theorem upper_degree :
    TuringReducible (fun n => Part.some (maxOrder n)) (fun n => Part.some (halts n)) :=
  Raw.relative_failures.first_zero Raw.failures_zero

end Search

namespace Rules
open Nat.Partrec (Code)
open Search

variable {M : Machine} {R : Rules M} {tag : List Bool}

/-- Any majorant serves as the oracle in the reverse direction. -/
theorem lower_degree (I : R.Implements) (exec : Executes M Deadline.machine tag)
    {f : ℕ → ℕ} (major : ∀ n, maxOrder n ≤ f n) :
    TuringReducible (fun n => Part.some (halts n)) (fun n => Part.some (f n)) := by
  obtain ⟨b,hb,h⟩ := halting_cutoff I exec
  let c := Denumerable.ofNat Code
  let check (t n : ℕ) := (Code.evaln t (c n) 0).isSome.toNat
  have check_pr : Primrec₂ check :=
    (Primrec.dom_bool Bool.toNat).comp (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.fst.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair
        (Primrec.const 0))))
  have cut : Relative f (fun n => f (b (c n))) :=
    Relative.oracle.pre (hb.comp (Primrec.ofNat Code).to_comp)
  have he : (fun n => check (f (b (c n))) n) = halts := by
    funext n
    unfold halts flag
    rw [h f major]
    unfold check c
    cases (Code.evaln (f (b (Denumerable.ofNat Code n))) (Denumerable.ofNat Code n) 0).isSome <;>
      simp
  rw [← he]
  exact Relative.combine check_pr.to_comp cut (Relative.computable Computable.id)

theorem degree (I : R.Implements) (exec : Executes M Deadline.machine tag) :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (halts n)) :=
  ⟨upper_degree,lower_degree I exec (fun _ => le_rfl)⟩

end Rules
end
end ShortGroups
