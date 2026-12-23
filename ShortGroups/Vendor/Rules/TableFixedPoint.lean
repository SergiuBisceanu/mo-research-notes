/- Adapted for Lean 4.24 from openai/math, lean/OAI/GroupTheory/PeriodicGroups/
   Machines/TimedExecution.lean (25d68c071b4859f800ddbe07a3d51f37830104d2).
   Modifications include imports and compatibility edits. Apache-2.0, see ../LICENSE. -/
import Mathlib
import ShortGroups.Vendor.Machines.TimedExecution

set_option maxHeartbeats 3200000
set_option linter.all false
set_option linter.unusedSimpArgs false
noncomputable section
namespace OAI
namespace SourceBurnside.SourceMachine
noncomputable section
section
open TimedTape Addressable LocalSyntax FiniteTable FiniteTable.Codec
open Structured.Device Structured.Device.Formula
variable {h D : ℕ}
lemma local_zero_one (hh : 4≤h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0<10000*(D*h)) (v : LocalBody.Registers→ℕ) (w : Raw h)
    (hcode : v 0=binaryValue a) (hlen : v 1=a.length) (hheight : v 2=h)
    (harity : v 3=1) (hz : v 4=1) (hw : v 5=natCode w) :
    (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v≠0 ↔
      entry (by omega) (sourceSchedule a fit hd) (10000*(D*h)) true [w] []=true := by
  unfold LocalBody.body
  apply PredicateFormula.normalEntry_zero_one (H:=LocalBody.height) (v:=v) hh _ (physical_represents a fit hd v hcode hlen hheight) w hheight
  · simp [LocalBody.size,LocalBody.height,eval,hheight,Nat.mul_assoc]
  · exact harity
  · exact hz
  · exact hw
lemma local_zero_two (hh : 4≤h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0<10000*(D*h)) (v : LocalBody.Registers→ℕ) (w x : Raw h)
    (hheight : v 2=h) (harity : v 3=2) (hz : v 4=1)
    (hw : v 5=natCode w) (hx : v 6=natCode x) :
    (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v≠0 ↔
      entry (by omega) (sourceSchedule a fit hd) (10000*(D*h)) true [w,x] []=true := by
  unfold LocalBody.body
  apply PredicateFormula.normalEntry_zero_two (H:=LocalBody.height) (v:=v) hh _ (sourceSchedule a fit hd) w x hheight
  · simp [LocalBody.bound,LocalBody.height,eval,hheight]
  · exact harity
  · exact hz
  · exact hw
  · exact hx
lemma local_rep_one (hh : 4≤h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0<10000*(D*h)) (v : LocalBody.Registers→ℕ) (w y : Raw h)
    (hcode : v 0=binaryValue a) (hlen : v 1=a.length) (hheight : v 2=h)
    (harity : v 3=1) (hz : v 4=0) (hw : v 5=natCode w) (hy : v 7=natCode y) :
    (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v≠0 ↔
      entry (by omega) (sourceSchedule a fit hd) (10000*(D*h)) false [w] [y]=true := by
  unfold LocalBody.body
  apply PredicateFormula.normalEntry_rep_one (H:=LocalBody.height) (v:=v) hh _ (physical_represents a fit hd v hcode hlen hheight) w y hheight
  · simp [LocalBody.size,LocalBody.height,eval,hheight,Nat.mul_assoc]
  · exact harity
  · exact hz
  · exact hw
  · exact hy
lemma local_rep_two (hh : 4≤h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0<10000*(D*h)) (v : LocalBody.Registers→ℕ) (w x y z : Raw h)
    (hcode : v 0=binaryValue a) (hlen : v 1=a.length) (hheight : v 2=h)
    (harity : v 3=2) (hz : v 4=0) (hw : v 5=natCode w) (hx : v 6=natCode x)
    (hy : v 7=natCode y) (hz' : v 8=natCode z) :
    (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v≠0 ↔
      entry (by omega) (sourceSchedule a fit hd) (10000*(D*h)) false [w,x] [y,z]=true := by
  unfold LocalBody.body
  apply PredicateFormula.normalEntry_rep_two (H:=LocalBody.height) (v:=v) hh _ (physical_represents a fit hd v hcode hlen hheight) w x y z hheight
  · simp [LocalBody.size,LocalBody.height,eval,hheight,Nat.mul_assoc]
  · simp [LocalBody.bound,LocalBody.height,eval,hheight]
  · exact harity
  · exact hz
  · exact hw
  · exact hx
  · exact hy
  · exact hz'
end

section
open Addressable FiniteTable.Codec Structured.Device Structured.Device.Formula
variable {q H l D : ℕ}
lemma candidate_entry (hH : 4≤H) (a : List Bool) (data : DataAddress q→Bool) (Z : Bool)
    (hd : 0<10000*H) (hdq : 10000*H≤q) (hl : 0<l) (hl10 : l≤10)
    (fit : RawFit.Fits β g D H a.length) (hdnext : 0<10000*(D*H)) :
    (body D).eval (RawPreparedInputs.semantic a H l Z (candidateBits data Z hd hdq hl hl10))=1 ↔
      entry (by omega) (sourceSchedule a fit hdnext) (10000*(D*H)) Z
        (List.ofFn (candidateWord data hdq hl10 false))
        (if Z then [] else List.ofFn (candidateWord data hdq hl10 true))=true := by
  rw [sourceBody_eq_one_iff_ne_zero,candidate_body_eq a data Z hd hdq hl hl10 D fit]
  let v : LocalBody.Registers→ℕ := fun i => (RawLocalBody.substitution i).eval
    (RawPreparedInputs.semantic a H l Z (candidateBits data Z hd hdq hl hl10))
  change (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v≠0 ↔ _
  by_cases h1 : l=1
  · subst l
    cases Z
    · have Hc := local_rep_one hH a fit hdnext v
        (candidateWord data hdq hl10 false 0) (candidateWord data hdq hl10 true 0)
        rfl rfl rfl rfl rfl
        (candidate_piece a data false hd hdq hl (by omega) false 0 (by decide) (Or.inl rfl))
        (candidate_piece a data false hd hdq hl (by omega) true 0 (by decide) (Or.inl rfl))
      simpa only [Bool.false_eq_true,ite_false,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one] using Hc
    · have Hc := local_zero_one hH a fit hdnext v
        (candidateWord data hdq hl10 false 0) rfl rfl rfl rfl rfl
        (candidate_piece a data true hd hdq hl (by omega) false 0 (by decide) (Or.inr rfl))
      simpa only [ite_true,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one] using Hc
  · by_cases h2 : l=2
    · subst l
      cases Z
      · have Hc := local_rep_two hH a fit hdnext v
          (candidateWord data hdq hl10 false 0) (candidateWord data hdq hl10 false 1)
          (candidateWord data hdq hl10 true 0) (candidateWord data hdq hl10 true 1)
          rfl rfl rfl rfl rfl
          (candidate_piece a data false hd hdq hl (by omega) false 0 (by decide) (Or.inl rfl))
          (candidate_piece a data false hd hdq hl (by omega) false 1 (by decide) (Or.inl rfl))
          (candidate_piece a data false hd hdq hl (by omega) true 0 (by decide) (Or.inl rfl))
          (candidate_piece a data false hd hdq hl (by omega) true 1 (by decide) (Or.inl rfl))
        simpa only [Bool.false_eq_true,ite_false,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one] using Hc
      · have Hc := local_zero_two hH a fit hdnext v
          (candidateWord data hdq hl10 false 0) (candidateWord data hdq hl10 false 1) rfl rfl rfl
          (candidate_piece a data true hd hdq hl (by omega) false 0 (by decide) (Or.inr rfl))
          (candidate_piece a data true hd hdq hl (by omega) false 1 (by decide) (Or.inr rfl))
        simpa only [ite_true,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one] using Hc
    · have hb : (LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding).eval v=0 := by
        apply PredicateFormula.normalEntry_other
        · exact h1
        · exact h2
      rw [hb]
      simp only [ne_eq,not_true_eq_false,false_iff]
      cases Z
      · simp only [entry_replacement,Bool.false_eq_true,ite_false]
        intro he
        have Hlen := FiniteTable.Codec.replacement_lengths hH _ _ _ _ he
        simp only [List.length_ofFn] at Hlen
        omega
      · simp only [ite_true,entry_zero,true_and]
        intro he
        have Hlen := FiniteTable.Codec.zero_lengths (by omega : 0<H) _ _ _ he
        simp only [List.length_ofFn] at Hlen
        omega
end

open TimedTape Addressable LocalSyntax FiniteTable FiniteTable.Codec

theorem fixed_table_certificate (D : ℕ) (hD : 2≤D) :
    ∃(t : List Bool) (h0 : ℕ) (h0pos : 4≤h0), ∀(h : ℕ) (hh : h0≤h),
      let a := WrappedInput.specialize t t
      ∃(fit : RawFit.Fits β g D h a.length) (fitnext : RawFit.Fits β g D (D*h) a.length),
      ∀(task : Task) (data : DataAddress (2^h)→Bool),
      let hd : 0<10000*(D*h) := by exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
      let hdnext : 0<10000*(D*(D*h)) := by exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
      (∃cert : Fin (2^h)→Bool, ∀i,
        ((layout h a.length D fit).clauseAt localCircuit.circuit localCircuit.output
          (sourceInitial a fit hd task) blankBits acceptBits i).Holds (Layout.assemble data cert)) ↔
      entry (by nlinarith : 0<D*h) (sourceSchedule a fitnext hdnext) (10000*(D*(D*h))) task.zeroTask
        (List.ofFn (candidateWord (l:=task.arity.val+1) data fit.2.2.2.1 (by have := task.arity.isLt;omega) false))
        (if task.zeroTask then [] else List.ofFn
          (candidateWord (l:=task.arity.val+1) data fit.2.2.2.1 (by have := task.arity.isLt;omega) true))=true := by
  obtain ⟨t,u,hu,H⟩ := tableau_selfpoint D hD (body D)
    (RawFixedPoint.body_exponents β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits bitEncoding)
    (sourceBody_boolean D)
  refine ⟨t,max 4 u,by omega,?_⟩
  intro h hh
  have h4 : 4≤h := by omega
  have huh : u≤h := by omega
  have hnext : u≤D*h := by nlinarith
  obtain ⟨fit,ht⟩ := H h huh
  obtain ⟨fitnext,_⟩ := H (D*h) hnext
  refine ⟨fit,fitnext,?_⟩
  intro task data
  dsimp only
  let a := WrappedInput.specialize t t
  have hd : 0<10000*(D*h) := by positivity
  have hdnext : 0<10000*(D*(D*h)) := by positivity
  have hl : 0<task.arity.val+1 := by omega
  have hl10 : task.arity.val+1≤10 := by have := task.arity.isLt;omega
  have Hb := ht (task.arity.val+1) hl hl10 task.zeroTask data
  have He := candidate_entry (by nlinarith : 4≤D*h) a data task.zeroTask hd fit.2.2.2.1 hl hl10 fitnext hdnext
  rw [sourceInitial_input]
  exact Hb.trans He
end
end SourceBurnside.SourceMachine

end OAI
