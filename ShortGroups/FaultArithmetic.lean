import ShortGroups.FaultTests
import ShortGroups.Motion

/-! Arithmetic form of the syntax, ownership and register tests. -/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Arithmetic Control Ownership
noncomputable section

private def markNum : Mark → ℕ
  | .idle => 0
  | .left => 1
  | .cursor => 2
  | .head => 3
  | .right => 4

private def partNum : Transfer.Part → ℕ
  | .idle => 0
  | .first => 1
  | .second => 2

private theorem mark_inj : Function.Injective markNum := by
  intro a b
  cases a <;> cases b <;> simp [markNum]

private theorem part_inj : Function.Injective partNum := by
  intro a b
  cases a <;> cases b <;> simp [partNum]

private theorem inside_iff (a b : Mark) :
    Inside a b ↔ ((a = .idle ∨ a = .cursor) ∧ b = .idle) ∨
      (a = .left ∧ (b = .left ∨ b = .cursor ∨ b = .head)) ∨
      ((a = .head ∨ a = .right) ∧ b = .right) := by
  cases a <;> simp [Inside]

private theorem travel_iff {g : ℕ} (m : Mutable g) :
    Travel m ↔ 2 ≤ phaseTag m ∧ phaseTag m ≤ 5 := by
  unfold Travel phaseTag
  cases phase m with
  | joint i => cases i <;> simp [number]
  | travel _ l => cases l <;> simp [number]
  | _ => simp [number]

private theorem fault_iff {g : ℕ} (P : Program g) (m : Mutable g) :
    (plan P).fault (phase m) (reg m) ↔
      ((phaseTag m ≤ 1 ∨ phaseTag m = 8) ∧ ¬ reg m = Verifier.blank) ∨
      (phaseTag m = 7 ∧ ¬ P.test (index m) (reg m) = true) := by
  unfold phaseTag index
  cases phase m with
  | joint i => cases i <;> simp [Plan.fault,number]
  | travel _ l => cases l <;> simp [Plan.fault,number]
  | _ => simp [Plan.fault,number,idx,plan]

namespace Access

variable {X : Type} {E : Env X} {h : X → ℕ} {hh : ∀ x, 16 ≤ h x}
    {c f : ∀ x, Block.Cell (h x)} {P : ∀ x, Program (h x)}
    (A : Access E h hh c) (B : Access E h hh f)

include A

private theorem place : E.Num fun x => (sample hh c x).pos.val := by
  refine A.pos.congr ?_
  intro x
  unfold sample
  cases (alphabet (hh x)).label (c x) <;> rfl

private theorem markIs (v : Mark) :
    E.Test fun x => (sample hh c x).mark = v := by
  refine (A.tag.eq (E.const (markNum v))).congr ?_
  intro x
  rw [← mark_inj.eq_iff]
  unfold sample
  cases (alphabet (hh x)).label (c x) <;> rfl

private theorem partCode : E.Num fun x => partNum (part (sample hh c x)) := by
  refine ((A.tag.eq (E.const 0)).ite (E.const 0)
    (A.block.toTest.ite (E.const 2) (E.const 1))).congr ?_
  intro x
  unfold sample
  cases (alphabet (hh x)).label (c x) with
  | idle => rfl
  | left a | head a | cursor a | right a => cases e : a.block <;> simp [partNum,part,base,e,Fields.tag]

private theorem partIs (v : Transfer.Part) :
    E.Test fun x => part (sample hh c x) = v :=
  (A.partCode.eq (E.const (partNum v))).congr fun _ => part_inj.eq_iff

private theorem atCut : E.Test fun x => Cut (sample hh c x) :=
  (A.place.eq (E.const 0)).and (A.partIs .second).not

private theorem travel : E.Test fun x => Travel (sample hh c x) :=
  (((E.const 2).le A.phaseTag).and (A.phaseTag.le (E.const 5))).congr
    fun _ => (travel_iff _).symm

private theorem acceptable (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) :
    E.Test fun x => OneOK (c x).1 (sample hh c x) := by
  have clear := A.atCut.imp (A.markIs .right).not
  have good := (A.markIs .idle).not.imp (A.good width cap fun x => (c x).1)
  have anchor := (A.tag.eq (E.const 3)).imp (A.travel.or (A.last width cap fun x => (c x).1))
  have pad := (A.tag.eq (E.const 0)).imp
    ((((E.const 200).mul width).le A.pos).imp (isFalse (A.bits false)))
  exact clear.and (good.and (anchor.and pad))

private theorem fault (test : TestAt E hh P c) :
    E.Test fun x => (plan (P x)).fault (phase (sample hh c x)) (Fields.reg (sample hh c x)) := by
  have bad := ((A.phaseTag.le (E.const 1)).or (A.phaseTag.eq (E.const 8))).and A.blank.not
  have failed := (A.phaseTag.eq (E.const 7)).and (Env.Bit.toTest test).not
  exact (bad.or failed).congr fun _ => (fault_iff _ _).symm

private theorem alarm (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (test : TestAt E hh P c) :
    E.Test fun x => Alarm (P x) (c x).1 (sample hh c x) := by
  have zero := (A.last width cap fun x => (c x).1).and A.mode.toTest
  exact (A.tag.eq (E.const 3)).and ((A.fault test).or (zero.and (A.done.and A.blank)))

theorem zeroOne (M : Machine) (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (test : TestAt E hh P c) :
    E.Test fun x => (checked M (hh x) ((design (hh x) (P x)).tests (hh x)) False).zero [c x] :=
  (A.canonical.not.or ((A.alarm width cap test).or (A.acceptable width cap).not)).congr
    fun _ => (zero_one _ _ _ _).symm

include B

private theorem inside :
    E.Test fun x => Inside (sample hh c x).mark (sample hh f x).mark := by
  have idle := ((A.markIs .idle).or (A.markIs .cursor)).and (B.markIs .idle)
  have left := (A.markIs .left).and ((B.markIs .left).or ((B.markIs .cursor).or (B.markIs .head)))
  have right := ((A.markIs .head).or (A.markIs .right)).and (B.markIs .right)
  exact (idle.or (left.or right)).congr fun _ => (inside_iff _ _).symm

private theorem fits (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) :
    E.Test fun x => Fits (sample hh c x) (sample hh f x) := by
  have same : E.Test fun x => part (sample hh f x) = part (sample hh c x) :=
    (B.partCode.eq A.partCode).congr fun _ => part_inj.eq_iff
  have step := (B.place.eq (A.place.add (E.const 1))).and (same.or (B.partIs .idle))
  have wrap := ((A.place.add (E.const 1)).eq ((width.pow cap).add (E.const 1))).and
    ((B.place.eq (E.const 0)).and ((B.partIs .second).imp (A.partIs .first)))
  exact (step.or wrap).and ((B.atCut.imp (A.markIs .left).not).and
    (B.atCut.not.imp (A.inside B)))

private theorem extra (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) :
    E.Test fun x => ExtraPair (c x).1 (f x).1 (sample hh c x) (sample hh f x) := by
  have far := (A.markIs .head).or (A.markIs .right)
  have last := A.last width cap (fun x => (c x).1)
  have joined := A.joins B width cap (fun x => (c x).1) (fun x => (f x).1)
  exact (B.atCut.imp (far.imp last)).and
    (B.atCut.not.imp ((A.markIs .idle).not.imp ((B.markIs .idle).not.imp joined)))

theorem zeroPair (M : Machine) (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (P : ∀ x, Program (h x)) :
    E.Test fun x => (checked M (hh x) ((design (hh x) (P x)).tests (hh x)) False).zero [c x,f x] :=
  ((A.fits B width cap).not.or
    (A.canonical.and (B.canonical.and (A.extra B width cap).not))).congr
    fun _ => (zero_pair _ _ _ _ _).symm

end Access
end
end ShortGroups.Raw.Standard.Fields
