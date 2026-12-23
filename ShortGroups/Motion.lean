import ShortGroups.Access

/-! Arithmetic tests for every oriented motion of a cursor or checking head. -/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Arithmetic Control
noncomputable section

variable {X : Type} {E : Env X} {h : X → ℕ} {hh : ∀ x, 16 ≤ h x}
    {c f a b : ∀ x, Block.Cell (h x)} {P : ∀ x, Program (h x)}

def TestAt (E : Env X) (hh : ∀ x, 16 ≤ h x) (P : ∀ x, Program (h x))
    (c : ∀ x, Block.Cell (h x)) :=
  E.Bit fun x => (P x).test (index (sample hh c x)) (reg (sample hh c x))

def MaskAt (E : Env X) (hh : ∀ x, 16 ≤ h x) (P : ∀ x, Program (h x))
    (f c : ∀ x, Block.Cell (h x)) :=
  ∀ j, E.Bit fun x => (P x).mask (index (sample hh f x))
    ((c x).1,base (sample hh c x)) j

private theorem invBit {u v : X → Bool} (k : E.Bit u) (l : E.Bit v) :
    E.Test (fun x => u x = !(v x)) :=
  (k.eq l).not.congr fun x => by cases u x <;> cases v x <;> decide

private theorem xorBit {u v : X → Bool} (k : E.Bit u) (l : E.Bit v) :
    E.Bit (fun x => u x ^^ v x) :=
  (k.eq l).not.congr fun x => by dsimp only; cases u x <;> cases v x <;> decide

namespace Access
variable (A : Access E h hh c) (B : Access E h hh f) (C : Access E h hh a) (D : Access E h hh b)

include A B in
private theorem atPhase (n : ℕ) (kind : ∀ {g}, Index g → Phase (Index g))
    (code : ∀ {g} (i : Index g), number (kind i) = n)
    (arg : ∀ {g} (i : Index g), idx (kind i) = i) :
    E.Test fun x => phase (sample hh c x) = kind (Fields.index (sample hh f x)) := by
  refine ((A.phaseTag.eq (E.const n)).and (A.index.eq B.index)).congr ?_
  intro x
  rw [← phase_eq,code,arg]
  rfl

include A B in
private theorem turns (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (test : TestAt E hh P c) :
    E.Test fun x => Turn (P x) ((c x).1,base (sample hh c x))
      (phase (sample hh c x)) (phase (sample hh f x)) (Fields.reg (sample hh c x)) := by
  have st := A.first width cap (fun x => (c x).1)
  have last := A.last width cap (fun x => (c x).1)
  have from0 := A.atPhase A 1 (fun i => .joint (some i)) (fun _ => rfl) (fun _ => rfl)
  have from1 := A.atPhase A 2 (fun i => .travel i .readOut) (fun _ => rfl) (fun _ => rfl)
  have from2 := A.atPhase A 3 (fun i => .travel i .readBack) (fun _ => rfl) (fun _ => rfl)
  have from3 := A.atPhase A 6 (fun i => .before i) (fun _ => rfl) (fun _ => rfl)
  have from4 := A.atPhase A 7 (fun i => .after i) (fun _ => rfl) (fun _ => rfl)
  have from5 := A.atPhase A 4 (fun i => .travel i .undoOut) (fun _ => rfl) (fun _ => rfl)
  have from6 := A.atPhase A 5 (fun i => .travel i .undoBack) (fun _ => rfl) (fun _ => rfl)
  have from7 := A.atPhase A 8 (fun i => .exit i) (fun _ => rfl) (fun _ => rfl)
  have to1 := B.atPhase A 2 (fun i => .travel i .readOut) (fun _ => rfl) (fun _ => rfl)
  have to2 := B.atPhase A 3 (fun i => .travel i .readBack) (fun _ => rfl) (fun _ => rfl)
  have to3 := B.atPhase A 6 (fun i => .before i) (fun _ => rfl) (fun _ => rfl)
  have to4 := B.atPhase A 7 (fun i => .after i) (fun _ => rfl) (fun _ => rfl)
  have to5 := B.atPhase A 4 (fun i => .travel i .undoOut) (fun _ => rfl) (fun _ => rfl)
  have to6 := B.atPhase A 5 (fun i => .travel i .undoBack) (fun _ => rfl) (fun _ => rfl)
  have to7 := B.atPhase A 8 (fun i => .exit i) (fun _ => rfl) (fun _ => rfl)
  have to8 : E.Test fun x => phase (sample hh f x) =
      .joint ((plan (P x)).next (Fields.index (sample hh c x))) :=
    (B.atJoint (width.pow cap) (A.index.add (E.const 1))).congr fun x => by rw [next_at]
  have e0 := from0.and (to1.and last)
  have e1 := from1.and (to2.and st)
  have e2 := from2.and (to3.and last)
  have e3 := from3.and (to4.and (last.and test))
  have e4 := from4.and (to5.and last)
  have e5 := from5.and (to6.and st)
  have e6 := from6.and (to7.and last)
  have e7 := from7.and (to8.and (last.and A.blank))
  exact e0.or (e1.or (e2.or (e3.or (e4.or (e5.or (e6.or e7))))))

include A B in
theorem single (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (test : TestAt E hh P c) :
    E.Test fun x => Single (P x) (c x).1 (sample hh c x) (sample hh f x) := by
  have st := B.first width cap (fun x => (c x).1)
  have last := A.last width cap (fun x => (c x).1)
  have start := (A.tag.eq (E.const 0)).and ((B.tag.eq (E.const 2)).and
    ((A.posEq B).and (((A.bits false).eq (B.bitAt B)).and st)))
  have initialPhase : E.Test fun x => phase (sample hh f x) = .joint (schedule (h x)).head? :=
    (B.atJoint (width.pow cap) (E.const 0)).congr fun _ => by rw [List.head?_eq_getElem?]
  have enter := (A.tag.eq (E.const 2)).and ((B.tag.eq (E.const 3)).and
    ((A.same B).and ((A.side.eq B.side).and (initialPhase.and (B.blank.and last)))))
  have switch := (invBit B.side A.side).and (A.done.and (B.done.and (A.blank.and last)))
  have tour := (A.side.eq B.side).and (A.turns B width cap test)
  have check := (A.tag.eq (E.const 3)).and ((B.tag.eq (E.const 3)).and
    ((A.same B).and ((A.registerEq B).and (tour.or switch))))
  exact start.or (enter.or check)

include B C in
private theorem sweep (mask : MaskAt E hh P f c) :
    E.Test fun x => ∃ l, phase (sample hh f x) = .travel (Fields.index (sample hh f x)) l ∧
      Fields.reg (sample hh a x) = Verifier.toggle
        ((plan (P x)).change (Fields.index (sample hh f x)) l ((c x).1,base (sample hh c x)))
        (Fields.reg (sample hh f x)) := by
  let pred (x : X) (l : Leg) :=
    phase (sample hh f x) = .travel (Fields.index (sample hh f x)) l ∧
    Fields.reg (sample hh a x) = Verifier.toggle
      ((plan (P x)).change (Fields.index (sample hh f x)) l ((c x).1,base (sample hh c x)))
      (Fields.reg (sample hh f x))
  have one (l : Leg) : E.Test fun x => pred x l := by
    have eq : E.Test fun x => phase (sample hh f x) =
        .travel (Fields.index (sample hh f x)) l := by
      cases l
      · exact B.atPhase B 2 (fun i => .travel i .readOut) (fun _ => rfl) (fun _ => rfl)
      · exact B.atPhase B 3 (fun i => .travel i .readBack) (fun _ => rfl) (fun _ => rfl)
      · exact B.atPhase B 4 (fun i => .travel i .undoOut) (fun _ => rfl) (fun _ => rfl)
      · exact B.atPhase B 5 (fun i => .travel i .undoBack) (fun _ => rfl) (fun _ => rfl)
    apply eq.and
    apply regEq
    intro i
    have toggle := (C.reg i).eq (xorBit (B.reg i) (mask i))
    have same := (C.reg i).eq (B.reg i)
    cases l with
    | readOut | undoBack => exact toggle
    | readBack | undoOut => simpa [Verifier.toggle,Plan.change,Verifier.blank] using same
  refine ((one .readOut).or ((one .readBack).or
    ((one .undoOut).or (one .undoBack)))).congr ?_
  intro x
  change _ ↔ ∃ l, pred x l
  constructor
  · rintro (e|e|e|e) <;> exact ⟨_,e⟩
  · rintro ⟨l,e⟩
    cases l <;> tauto

include A B C D in
theorem double (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (mask : MaskAt E hh P f c) :
    E.Test fun x => Double (P x) (c x).1 (f x).1
      (sample hh c x) (sample hh f x) (sample hh a x) (sample hh b x) := by
  let w := fun x => (c x).1
  let z := fun x => (f x).1
  have take := (A.tag.eq (E.const 2)).and ((B.tag.eq (E.const 0)).and
    ((C.tag.eq (E.const 1)).and ((D.tag.eq (E.const 2)).and ((A.same C).and
    ((B.posEq D).and (((B.bits false).eq (D.bitAt A)).and ((A.side.eq D.side).and
      (A.joins D width cap w z))))))))
  have move := (A.tag.eq (E.const 1)).and ((B.tag.eq (E.const 3)).and
    ((C.tag.eq (E.const 3)).and ((D.tag.eq (E.const 4)).and ((A.same C).and ((B.same D).and
    ((B.side.eq C.side).and ((B.phaseEq C).and
      ((A.joins B width cap w z).and (B.sweep C mask)))))))))
  exact take.or move

end Access
end
end ShortGroups.Raw.Standard.Fields
