import ShortGroups.FieldTests
import ShortGroups.Ops

/-!
Arithmetic on the exposed fields. The schedule starts at zero and the
last successor is the distinguished joint with no index. In the numeric
tests this joint has tag zero and cannot be mistaken for index zero.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Arithmetic Control
noncomputable section

variable {X : Type} {E : Env X} {h : X → ℕ} {hh : ∀ x, 16 ≤ h x}
    {c f : ∀ x, Block.Cell (h x)}

abbrev sample (hh : ∀ x, 16 ≤ h x) (c : ∀ x, Block.Cell (h x)) (x : X) :=
  (alphabet (hh x)).label (c x)

theorem isFalse {b : X → Bool} (k : E.Bit b) : E.Test fun x => b x = false :=
  k.toTest.not.congr fun x => by simp

theorem boolBoth {p : X → Bool → Prop} (k : ∀ i, E.Test fun x => p x i) :
    E.Test fun x => ∀ i, p x i :=
  ((k false).and (k true)).congr fun x => by simp

theorem regEq {a b : X → Verifier.Bits}
    (k : ∀ i, E.Test fun x => a x i = b x i) : E.Test fun x => a x = b x :=
  ((k 0).and ((k 1).and (k 2))).congr fun x => by
    rw [funext_iff]
    simp [Fin.forall_fin_succ]

private def decodePhase {g : ℕ} (j : ℕ) (i : Index g) : Phase (Index g) :=
  match j with
  | 0 => .joint none
  | 1 => .joint (some i)
  | 2 => .travel i .readOut
  | 3 => .travel i .readBack
  | 4 => .travel i .undoOut
  | 5 => .travel i .undoBack
  | 6 => .before i
  | 7 => .after i
  | _ => .exit i

theorem phase_eq {g : ℕ} (a b : Phase (Index g)) :
    number a = number b ∧ (idx a).val = (idx b).val ↔ a = b := by
  have inv (q : Phase (Index g)) : decodePhase (number q) (idx q) = q := by
    cases q with
    | joint i => cases i <;> rfl
    | travel _ l => cases l <;> rfl
    | _ => rfl
  constructor
  · intro h
    exact (inv a).symm.trans ((congrArg₂ decodePhase h.1 (Fin.ext h.2)).trans (inv b))
  · rintro rfl; exact ⟨rfl,rfl⟩

private theorem successor_at {I : Type} {l : List I} (nd : l.Nodup) {i : ℕ}
    (hi : i < l.length) : Tableau.successor l l[i] = l[i+1]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at nd
    cases i with
    | zero => simp [Tableau.successor,List.head?_eq_getElem?]
    | succ i =>
      have lt : i < t.length := by simpa using hi
      have ne : t[i] ≠ a := fun e => nd.1 (e ▸ List.getElem_mem lt)
      simpa only [Tableau.successor,List.getElem_cons_succ,List.getElem?_cons_succ,
        if_neg ne] using ih nd.2 lt

private theorem joint_at {g : ℕ} (q : Phase (Index g)) (i : ℕ) :
    q = .joint (schedule g)[i]? ↔
      (number q = 1 ∧ (idx q).val = i ∧ i < 2^g) ∨ (number q = 0 ∧ 2^g ≤ i) := by
  by_cases lt : i < 2^g
  · rw [List.getElem?_eq_getElem (by simpa [schedule] using lt)]
    have val : ((schedule g)[i]'(by simpa [schedule] using lt)).val = i := by
      simp [schedule]
    rw [← phase_eq]
    simp [number,idx,val,lt,Nat.not_le.mpr lt]
  · have le := Nat.le_of_not_gt lt
    rw [List.getElem?_eq_none (by simpa [schedule] using le)]
    cases q with
    | joint a => cases a <;> simp [number,lt,le]
    | travel _ l => cases l <;> simp [number,lt,le]
    | _ => simp [number,lt,le]

theorem next_at {g : ℕ} (P : Program g) (i : Index g) :
    (plan P).next i = (schedule g)[i.val+1]? := by
  have lt : i.val < (schedule g).length := by simp [schedule]
  have at_i : (schedule g)[i.val] = i := Fin.ext (by simp [schedule])
  change Tableau.successor _ _ = _
  simpa only [at_i] using successor_at (l := schedule g) (List.nodup_finRange _) lt

namespace Access

variable (A : Access E h hh c) (B : Access E h hh f)
include A

theorem good (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) (w : ∀ x, Window (h x)) :
    E.Test fun x => Good (w x,base (sample hh c x)) := by
  have size := width.pow cap
  have pad := ((E.const 200).mul width).le A.pos
  have falseBits := boolBoth (p := fun x i => (base (sample hh c x)).bits i = false)
    (fun s => isFalse (A.bits s))
  refine (((pad.imp falseBits).and ((A.mode.toTest.imp ((A.bits false).eq (A.bits true))).and
    ((A.block.toTest.imp A.arity.toTest).and (((A.pos.eq size).or A.block.toTest).imp
      (isFalse A.guess)))))).congr ?_
  intro x
  exact ⟨fun e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2⟩,
    fun k => ⟨k.pad,k.equal,k.second,k.unused⟩⟩

theorem first (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) (w : ∀ x, Window (h x)) :
    E.Test fun x => First (w x,base (sample hh c x)) :=
  (A.good width cap w).and ((isFalse A.block).and (A.pos.eq (E.const 0)))

theorem last (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) (w : ∀ x, Window (h x)) :
    E.Test fun x => Last (w x,base (sample hh c x)) :=
  (A.good width cap w).and ((A.pos.eq (width.pow cap)).and (A.block.eq A.arity))

theorem rankNum (size : E.Num (fun x => 2^(h x))) (w : ∀ x, Window (h x)) :
    E.Num fun x => rank (w x,base (sample hh c x)) :=
  (A.block.toTest.ite (size.add (E.const 1)) (E.const 0)).add A.pos

theorem blank : E.Test fun x => Fields.reg (sample hh c x) = Verifier.blank :=
  regEq fun i => isFalse (A.reg i)

theorem atJoint (size : E.Num (fun x => 2^(h x))) {i : X → ℕ} (k : E.Num i) :
    E.Test fun x => phase (sample hh c x) = .joint (schedule (h x))[i x]? :=
  (((A.phaseTag.eq (E.const 1)).and ((A.index.eq k).and (k.lt size))).or
    ((A.phaseTag.eq (E.const 0)).and (size.le k))).congr fun _ => (joint_at _ _).symm

theorem done : E.Test fun x => phase (sample hh c x) = .joint none := by
  refine (A.phaseTag.eq (E.const 0)).congr fun x => ?_
  unfold Fields.phaseTag sample
  cases phase _ with
  | joint i => cases i <;> simp [number]
  | travel _ l => cases l <;> simp [number]
  | _ => simp [number]

include B

theorem joins (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x) (w z : ∀ x, Window (h x)) :
    E.Test fun x => Join (w x,base (sample hh c x)) (z x,base (sample hh f x)) := by
  let size := width.pow cap
  have rise := (B.rankNum size z).eq ((A.rankNum size w).add (E.const 1))
  refine ((A.good width cap w).and ((B.good width cap z).and ((A.mode.eq B.mode).and
    ((A.arity.eq B.arity).and rise)))).congr ?_
  intro x
  exact ⟨fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩,
    fun v => ⟨v.left,v.right,v.mode,v.arity,v.rise⟩⟩

theorem posEq : E.Test fun x => (base (sample hh c x)).pos = (base (sample hh f x)).pos :=
  (A.pos.eq B.pos).congr fun _ => Fin.ext_iff.symm

theorem same : E.Test fun x => base (sample hh c x) = base (sample hh f x) := by
  refine ((A.posEq B).and ((A.arity.eq B.arity).and ((A.mode.eq B.mode).and
    ((A.block.eq B.block).and (((A.bits false).eq (B.bits false)).and
      (((A.bits true).eq (B.bits true)).and (A.guess.eq B.guess))))))).congr ?_
  intro x
  rw [← Payload.fields_injective.eq_iff]
  simp only [Payload.fields,Prod.mk.injEq]

theorem bitAt : E.Bit fun x => (base (sample hh c x)).bits (Fields.side (sample hh f x)) := by
  refine ((B.side.toTest.and (A.bits true).toTest).or
    ((isFalse B.side).and (A.bits false).toTest)).congr ?_
  intro x
  unfold sample
  cases he : Fields.side ((alphabet (hh x)).label (f x)) <;> simp [he]

theorem phaseEq : E.Test fun x => phase (sample hh c x) = phase (sample hh f x) :=
  ((A.phaseTag.eq B.phaseTag).and (A.index.eq B.index)).congr fun _ => phase_eq _ _

theorem registerEq : E.Test fun x => Fields.reg (sample hh c x) = Fields.reg (sample hh f x) :=
  regEq fun i => (A.reg i).eq (B.reg i)

end Access
end
end ShortGroups.Raw.Standard.Fields
