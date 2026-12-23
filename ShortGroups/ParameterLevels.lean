import ShortGroups.ParameterTimed
import ShortGroups.Vendor.Rules.TemplateHierarchy

/-!
Each query at height h contains at least one letter of height D h and
at most twenty such letters. Its length serves as a clock, so all queries
agree with the original hierarchy before the first stopping time in this
range, and every query succeeds once the entire range lies past it.
-/

namespace ShortGroups.Parameter.Compiled

open OAI.SourceBurnside OAI.SourceBurnside.Structured
open TimedTape SourceMachine Addressable LocalSyntax FiniteTable

noncomputable section

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D) (hD : 2 ≤ D)
  (p : List Bool) {h : ℕ} (hh : B.threshold p ≤ h)

include hD hh in
theorem next_large : B.threshold p ≤ D*h :=
  hh.trans (Nat.le_mul_of_pos_left h (by omega))

include hD hh in
theorem data_pos : 0 < 10000*(D*h) := by
  have := (B.threshold_four p).trans hh
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

def schedule (h : ℕ) (hh : B.threshold p ≤ h) : Schedule (2^h) :=
  sourceSchedule (B.program p) (B.fits p h hh) (B.data_pos hD p hh)

variable (task : Task) (data : DataAddress (2^h) → Bool)

def accepts : Prop :=
  let a := B.program p
  let fit := B.fits p h hh
  let hd := B.data_pos hD p hh
  ∃ cert : Fin (2^h) → Bool, ∀ i,
    ((layout h a.length D fit).clauseAt localCircuit.circuit localCircuit.output
      (sourceInitial a fit hd task) blankBits acceptBits i).Holds (Layout.assemble data cert)

def entry : Prop :=
  let fit := B.fits p h hh
  let hn := B.next_large hD p hh
  let hp : 0 < D*h := by have := (B.threshold_four p).trans hn; omega
  Codec.entry hp (B.schedule hD p (D*h) hn) (10000*(D*(D*h))) task.zeroTask
    (List.ofFn (candidateWord (l := task.arity.val+1) data fit.2.2.2.1
      (by have := task.arity.isLt; omega) false))
    (if task.zeroTask then [] else List.ofFn
      (candidateWord (l := task.arity.val+1) data fit.2.2.2.1
        (by have := task.arity.isLt; omega) true)) = true

private theorem decodes :
    ∃ t, D*h ≤ t ∧ t ≤ 2000000 * (D*h) ∧
      (B.accepts hD p hh task data ↔ M.stopped p t = true ∨ B.entry hD p hh task data) := by
  obtain ⟨fit,H⟩ := B.tableau_selfpoint hD p h hh
  let hn := B.next_large hD p hh
  let fitnext := B.fits p (D*h) hn
  let hd := B.data_pos hD p hh
  let hdnext := B.data_pos hD p hn
  have h4 := (B.threshold_four p).trans hn
  have hl : 0 < task.arity.val+1 := Nat.succ_pos _
  have hl10 : task.arity.val+1 ≤ 10 := by have := task.arity.isLt; omega
  let l := task.arity.val+1
  let raw := candidateBits data task.zeroTask hd fit.2.2.2.1 hl hl10
  let r := RawHeader.request (D*h) l task.zeroTask raw
  refine ⟨r.length,?_,?_,?_⟩
  · have hb : D*h ≤ raw.length := by
      unfold raw
      rw [candidate_length]
      have := Nat.le_mul_of_pos_left (10000*(D*h)) hl
      split <;> omega
    simp only [r,RawHeader.request,List.length_append,List.length_cons]
    omega
  · apply (RawTimeBound.request_length _ _ _ _).trans
    unfold RawTimeBound.size l raw
    have := candidate_length_le data task.zeroTask hd fit.2.2.2.1 hl hl10
    omega
  have Hb := H l hl hl10 task.zeroTask data
  have He := candidate_entry h4 (B.program p) data task.zeroTask hd fit.2.2.2.1 hl hl10 fitnext hdnext
  unfold accepts
  dsimp only
  rw [sourceInitial_input]
  apply Hb.trans
  change (if M.stopped p r.length then 1 else
    (body D).eval (RawPreparedInputs.semantic (B.program p) (D*h) l task.zeroTask raw)) = 1 ↔ _
  cases M.stopped p r.length
  · simp only [Bool.false_eq_true,if_false,false_or]
    exact He
  · simp

theorem ordinary (e : B.entry hD p hh task data) : B.accepts hD p hh task data := by
  obtain ⟨_,_,_,E⟩ := B.decodes hD p hh task data
  exact E.mpr (Or.inr e)

theorem exact_iff (early : M.stopped p (2000000 * (D*h)) = false)
    (task : Task) (data : DataAddress (2^h) → Bool) :
    B.accepts hD p hh task data ↔ B.entry hD p hh task data := by
  obtain ⟨_,_,ht,E⟩ := B.decodes hD p hh task data
  exact E.trans (or_iff_right (fun hs => Bool.false_ne_true (early.symm.trans (M.stopped_mono hs ht))))

theorem all (late : M.stopped p (D*h) = true)
    (task : Task) (data : DataAddress (2^h) → Bool) : B.accepts hD p hh task data := by
  obtain ⟨_,ht,_,E⟩ := B.decodes hD p hh task data
  exact E.mpr (Or.inl (M.stopped_mono late ht))

/-- When the machine runs forever, all levels have the unmodified
transition rule needed for the matrix nilpotence argument. -/
def nonhalt (inf : M.value p = none) : MachineHierarchy D hD where
  code := B.program p
  threshold := B.threshold p
  threshold_four := B.threshold_four p
  fits := B.fits p
  certifies := by
    intro h hh task data
    refine B.exact_iff hD p hh ?_ task data
    apply Bool.eq_false_iff.mpr
    intro hs
    obtain ⟨_,_,e⟩ := (M.byTime ..).mp hs
    simp [inf] at e

end
end ShortGroups.Parameter.Compiled
