import Mathlib.Logic.Relation

/-!
Verification with a fixed payload. A read tour is a list of masks, one
three-bit XOR for each move, including a zero mask when no address is read.
Undo traverses the list in reverse. The physical tape and the construction of
the masks from its addressed bits lie outside this model.

The two lists around the current clause record the clause index. The first
is in reverse order. A state at a joint is the entry to its next clause, or
success if no clause remains. The committed side is suppressed because none
of the tests reads it. A side switch at success then projects to a loop.
-/

noncomputable section

namespace ShortGroups.Verifier

open Relation

abbrev Bits := Fin 3 → Bool

def blank : Bits := fun _ => false

def toggle (b r : Bits) : Bits := fun i => r i ^^ b i

@[simp] theorem toggle_twice (b r : Bits) : toggle b (toggle b r) = r := by
  funext i
  simp only [toggle, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

noncomputable def scan : List Bits → Bits → Bits
  | [], r => r
  | b :: bs, r => scan bs (toggle b r)

theorem scan_append (xs ys : List Bits) (r : Bits) :
    scan (xs ++ ys) r = scan ys (scan xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons b xs ih => exact ih _

@[simp] theorem reverse_scan (xs : List Bits) (r : Bits) :
    scan xs.reverse (scan xs r) = r := by
  induction xs generalizing r with
  | nil => rfl
  | cons b xs ih => simp only [List.reverse_cons, scan_append, scan, ih, toggle_twice]

theorem reverse_eq (xs : List Bits) (r u : Bits) :
    scan xs.reverse r = u ↔ r = scan xs u := by
  constructor
  · intro h
    rw [← h]
    simpa only [List.reverse_reverse] using (reverse_scan xs.reverse r).symm
  · intro h
    rw [h, reverse_scan]

structure Tour where
  past : List Bits
  next : List Bits
  reg : Bits

namespace Tour

def masks (s : Tour) := s.past.reverse ++ s.next

/-- The unique incoming register obtained by reversing all previous moves. -/
def incoming (s : Tour) := scan s.past s.reg

def enter (xs : List Bits) (r : Bits) : Tour := ⟨[], xs, r⟩
def exit (xs : List Bits) (r : Bits) : Tour := ⟨xs.reverse, [], r⟩

inductive Move : Tour → Tour → Prop where
  | advance (p n : List Bits) (b r : Bits) :
    Move ⟨p, b :: n, r⟩ ⟨b :: p, n, toggle b r⟩

theorem Move.fixed {s t : Tour} (e : Move s t) :
    s.masks = t.masks ∧ s.incoming = t.incoming := by
  cases e
  simp [masks, incoming, scan]

/-- Every interior state, including one with forged registers, lies on a
tour starting with its computed incoming register. -/
theorem from_entry (s : Tour) :
    ReflTransGen Move (enter s.masks s.incoming) s := by
  obtain ⟨p, n, r⟩ := s
  induction p generalizing n r with
  | nil => exact .refl
  | cons b p ih =>
    have e := Move.advance p n b (toggle b r)
    rw [toggle_twice] at e
    rw [← e.fixed.1, ← e.fixed.2]
    exact (ih _ _).tail e

theorem complete (xs : List Bits) (r : Bits) :
    ReflTransGen Move (enter xs r) (exit xs (scan xs r)) := by
  simpa only [masks, incoming, exit, List.reverse_reverse, List.append_nil, reverse_scan]
    using from_entry (exit xs (scan xs r))

end Tour

structure Clause where
  masks : List Bits
  test : Bits → Bool

def Clause.bits (c : Clause) : Bits := scan c.masks blank
def Clause.trueOnData (c : Clause) : Prop := c.test c.bits = true

abbrev Schedule := List Clause

def Valid (w : Schedule) : Prop := ∀ c ∈ w, c.trueOnData

@[simp] theorem valid_cons (c : Clause) (w : Schedule) :
    Valid (c :: w) ↔ c.trueOnData ∧ Valid w := by
  simp [Valid]

inductive State where
  | joint (p n : Schedule) (r : Bits)
  | reading (p : Schedule) (c : Clause) (n : Schedule) (s : Tour)
  | before (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)
  | after (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)
  | undo (p : Schedule) (c : Clause) (n : Schedule) (s : Tour)
  | done (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)

open State

def start (w : Schedule) := joint [] w blank
def success (w : Schedule) := joint w.reverse [] blank

def schedule : State → Schedule
  | joint p n _ => p.reverse ++ n
  | reading p c n _ | before p c n _ | after p c n _ | undo p c n _ | done p c n _ =>
    p.reverse ++ (c :: n)

/-- An interior tour must be at a position on the prescribed itinerary.
There is no constraint on the register or on any earlier test. -/
def Positioned : State → Prop
  | reading _ c _ s => s.masks = c.masks
  | undo _ c _ s => s.masks = c.masks.reverse
  | _ => True

/-- Semantic errors. The successful zero task is treated separately from
these errors, since its success is precisely the desired simulation. -/
def Error : State → Prop
  | joint _ _ r | done _ _ _ r => r ≠ blank
  | after _ c _ r => c.test r ≠ true
  | _ => False

inductive Edge : State → State → Prop where
  | enterRead (p c n r) : Edge (joint p (c :: n) r) (reading p c n (.enter c.masks r))
  | moveRead (p c n) {s t} (e : Tour.Move s t) : Edge (reading p c n s) (reading p c n t)
  | exitRead (p c n r) : Edge (reading p c n (.exit c.masks r)) (before p c n r)
  | gate (p c n r) (ok : c.test r = true) : Edge (before p c n r) (after p c n r)
  | enterUndo (p c n r) : Edge (after p c n r) (undo p c n (.enter c.masks.reverse r))
  | moveUndo (p c n) {s t} (e : Tour.Move s t) : Edge (undo p c n s) (undo p c n t)
  | exitUndo (p c n r) : Edge (undo p c n (.exit c.masks.reverse r)) (done p c n r)
  | advance (p c n) : Edge (done p c n blank) (joint (c :: p) n blank)

/-- Every edge can also be followed backwards. -/
abbrev Reach := ReflTransGen (fun a b => Edge a b ∨ Edge b a)

variable {a b : State}

theorem forward (e : Edge a b) : Reach a b := .single (.inl e)

theorem backwards (h : Reach a b) : Reach b a :=
  ReflTransGen.symmetric (fun _ _ e => Or.symm e) h

/-- Clean states remember precisely the tests crossed so far, together
with the correct register at this position of the current tour. -/
def Clean : State → Prop
  | joint p _ r => Valid p ∧ r = blank
  | reading p c _ s => Valid p ∧ s.masks = c.masks ∧ s.incoming = blank
  | before p c _ r => Valid p ∧ r = c.bits
  | after p c _ r => Valid p ∧ r = c.bits ∧ c.trueOnData
  | undo p c _ s =>
    Valid p ∧ s.masks = c.masks.reverse ∧ s.incoming = c.bits ∧ c.trueOnData
  | done p c _ r => Valid p ∧ r = blank ∧ c.trueOnData

theorem Edge.preserves (e : Edge a b) : Clean a ↔ Clean b := by
  cases e with
  | moveRead _ _ _ e | moveUndo _ _ _ e => simp only [Clean, e.fixed.1, e.fixed.2]
  | gate p c n r ok =>
    simp only [Clean]
    exact ⟨fun h => ⟨h.1, h.2, by unfold Clause.trueOnData; rwa [← h.2]⟩,
      fun h => ⟨h.1, h.2.1⟩⟩
  | exitRead p c n r =>
    simp only [Clean, Tour.masks, Tour.incoming, Tour.exit, List.reverse_reverse,
      List.append_nil, true_and, reverse_eq, Clause.bits]
  | exitUndo p c n r =>
    simp only [Clean, Tour.masks, Tour.incoming, Tour.exit, List.reverse_reverse,
      List.append_nil, true_and, Clause.bits]
    have h := reverse_eq c.masks.reverse r (scan c.masks blank)
    rw [List.reverse_reverse, reverse_scan] at h
    rw [h]
  | advance => simp [Clean, and_comm]
  | _ => simp [Clean, Tour.masks, Tour.incoming, Tour.enter, scan]

theorem same_clean (h : Reach a b) : Clean a ↔ Clean b := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ e ih => exact ih.trans (e.elim Edge.preserves (fun f => f.preserves.symm))

theorem invariant {w : Schedule} (h : Reach (start w) a) : Clean a :=
  (same_clean h).mp (by simp [Clean, start, Valid])

theorem Clean.no_error (hc : Clean a) : ¬ Error a := by
  cases a <;> simp only [Clean, Error] at *
  · exact fun he => he hc.2
  · exact id
  · exact id
  · exact fun he => he (hc.2.1.symm ▸ hc.2.2)
  · exact id
  · exact fun he => he hc.2.1

theorem clean_no_error {w : Schedule} (h : Reach (start w) a) : ¬ Error a :=
  (invariant h).no_error

theorem Edge.fixed (e : Edge a b) : schedule a = schedule b := by
  cases e <;> simp [schedule]

theorem fixed_schedule (h : Reach a b) : schedule a = schedule b := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (e.elim Edge.fixed (fun f => f.fixed.symm))

private theorem read_path (p : Schedule) (c : Clause) (n : Schedule) (s : Tour)
    (hs : s.masks = c.masks) :
    Reach (joint p (c :: n) s.incoming) (reading p c n s) := by
  have t := s.from_entry
  rw [hs] at t
  exact (forward (.enterRead p c n _)).trans
    (t.lift (reading p c n) fun _ _ e => Or.inl (Edge.moveRead p c n e))

private theorem undo_path (p : Schedule) (c : Clause) (n : Schedule) (s : Tour)
    (hs : s.masks = c.masks.reverse) :
    Reach (after p c n s.incoming) (undo p c n s) := by
  have t := s.from_entry
  rw [hs] at t
  exact (forward (.enterUndo p c n _)).trans
    (t.lift (undo p c n) fun _ _ e => Or.inl (Edge.moveUndo p c n e))

private theorem read_full (p : Schedule) (c : Clause) (n : Schedule) (r : Bits) :
    Reach (joint p (c :: n) r) (before p c n (scan c.masks r)) := by
  have t := (Tour.complete c.masks r).lift (p := fun a b => Edge a b ∨ Edge b a)
    (reading p c n) (fun _ _ e => Or.inl (Edge.moveRead p c n e))
  exact (forward (.enterRead p c n r)).trans (t.trans (forward (.exitRead p c n _)))

private theorem undo_full (p : Schedule) (c : Clause) (n : Schedule) (r : Bits) :
    Reach (after p c n r) (done p c n (scan c.masks.reverse r)) := by
  have t := (Tour.complete c.masks.reverse r).lift (p := fun a b => Edge a b ∨ Edge b a)
    (undo p c n) (fun _ _ e => Or.inl (Edge.moveUndo p c n e))
  exact (forward (.enterUndo p c n r)).trans (t.trans (forward (.exitUndo p c n _)))

theorem pass (p : Schedule) (c : Clause) (n : Schedule) (h : c.trueOnData) :
    Reach (joint p (c :: n) blank) (joint (c :: p) n blank) := by
  have t := undo_full p c n c.bits
  unfold Clause.bits at t
  rw [reverse_scan] at t
  exact (read_full p c n blank).trans ((forward (.gate p c n c.bits h)).trans
    (t.trans (forward (.advance p c n))))

private theorem finish (p n : Schedule) (h : Valid n) :
    Reach (joint p n blank) (success (p.reverse ++ n)) := by
  induction n generalizing p with
  | nil => simp only [success, List.append_nil, List.reverse_reverse]; exact .refl
  | cons c n ih =>
    obtain ⟨hc, hn⟩ := (valid_cons c n).mp h
    apply (pass p c n hc).trans
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (c :: p) hn

/-- The gate tests are necessary even if all edges may be traversed backwards. -/
theorem success_iff (w : Schedule) : Reach (start w) (success w) ↔ Valid w := by
  constructor
  · intro h
    have hg : Valid w.reverse := (invariant h).1
    simpa only [Valid, List.mem_reverse] using hg
  · exact finish [] w

/-- A forged state can be taken to the entry for its own schedule, or to a
semantic zero. This statement makes no assumption that the schedule passes. -/
def Recover (s : State) : Prop :=
  Reach s (start (schedule s)) ∨ ∃ t, Reach s t ∧ Error t

theorem Recover.pull (h : Reach a b) (hb : Recover b) : Recover a := by
  rcases hb with h' | ⟨t, h', he⟩
  · left
    rw [fixed_schedule h]
    exact h.trans h'
  · exact Or.inr ⟨t, h.trans h', he⟩

private theorem recover_error (he : Error a) : Recover a :=
  Or.inr ⟨a, .refl, he⟩

private theorem recover_before (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)
    (h : ∀ v, Recover (joint p (c :: n) v)) : Recover (before p c n r) := by
  have t := read_full p c n (scan c.masks.reverse r)
  have e := reverse_scan c.masks.reverse r
  rw [List.reverse_reverse] at e
  rw [e] at t
  exact Recover.pull (backwards t) (h _)

private theorem recover_after (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)
    (h : ∀ v, Recover (joint p (c :: n) v)) : Recover (after p c n r) := by
  by_cases ok : c.test r = true
  · exact Recover.pull (backwards (forward (.gate p c n r ok))) (recover_before p c n r h)
  · exact recover_error ok

private theorem recover_done (p : Schedule) (c : Clause) (n : Schedule) (r : Bits)
    (h : ∀ v, Recover (joint p (c :: n) v)) : Recover (done p c n r) := by
  have t := undo_full p c n (scan c.masks r)
  rw [reverse_scan] at t
  exact Recover.pull (backwards t) (recover_after p c n _ h)

theorem recover_joint (p n : Schedule) (r : Bits) : Recover (joint p n r) := by
  induction p generalizing n r with
  | nil =>
    by_cases hr : r = blank
    · subst r
      exact Or.inl .refl
    · exact recover_error hr
  | cons c p ih =>
    by_cases hr : r = blank
    · subst r
      exact Recover.pull (backwards (forward (.advance p c n)))
        (recover_done p c n blank (ih (c :: n)))
    · exact recover_error hr

theorem rollback (s : State) (hs : Positioned s) : Recover s := by
  cases s with
  | joint p n r => exact recover_joint p n r
  | reading p c n s =>
    exact Recover.pull (backwards (read_path p c n s hs)) (recover_joint p (c :: n) _)
  | before p c n r => exact recover_before p c n r (recover_joint p (c :: n))
  | after p c n r => exact recover_after p c n r (recover_joint p (c :: n))
  | undo p c n s =>
    exact Recover.pull (backwards (undo_path p c n s hs))
      (recover_after p c n _ (recover_joint p (c :: n)))
  | done p c n r => exact recover_done p c n r (recover_joint p (c :: n))

/-- A positioned state belongs to the component of its own entry precisely
when all the crossed tests and the current register are correct. -/
theorem reachable_iff (s : State) (hs : Positioned s) :
    Reach (start (schedule s)) s ↔ Clean s := by
  refine ⟨invariant, fun hc => ?_⟩
  rcases rollback s hs with h | ⟨t, h, he⟩
  · exact backwards h
  · exact ((same_clean h).mp hc).no_error he |>.elim

/-- This includes the case of a successful zero task. A marked success
can be reached from entry exactly when all clauses hold. -/
theorem reaches_zero_iff (w : Schedule) :
    (∃ s, Reach (start w) s ∧ (Error s ∨ s = success w)) ↔ Valid w := by
  constructor
  · rintro ⟨s, h, he | rfl⟩
    · exact (clean_no_error h he).elim
    · exact (success_iff w).mp h
  · exact fun h => ⟨_, (success_iff w).mpr h, Or.inr rfl⟩

end ShortGroups.Verifier
