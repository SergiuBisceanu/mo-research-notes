import ShortGroups.Transfer
import ShortGroups.Verifier
import Mathlib.Tactic.DeriveFintype

/-!
Physical head rules for one complete locked verification region.
The alphabet stores a local payload and, on the unique head, an index,
the travel phase and three register bits. The index set and payload type
are parameters. Assigning addresses to these payloads and implementing
acquisition and release at the two interfaces are separate obligations.
-/

noncomputable section

namespace ShortGroups.Control

open Transfer Verifier

inductive Leg
  | readOut | readBack | undoOut | undoBack
  deriving Fintype

inductive Phase (I : Type)
  | joint (i : Option I)
  | travel (i : I) (leg : Leg)
  | before (i : I)
  | after (i : I)
  | exit (i : I)
  deriving Fintype

inductive Cell (D I : Type)
  | left (a : D)
  | right (a : D)
  | head (a : D) (phase : Phase I) (reg : Bits)
  deriving Fintype

/-- The mask reads a separate addressed bit for each of the three
registers. Cells without an address supply zero. -/
structure Plan (D I : Type) where
  mask : I → D → Bits
  test : I → Bits → Bool
  next : I → Option I
  first : D → Prop
  last : D → Prop

variable {D I : Type}

namespace Plan

variable (P : Plan D I)

def change (i : I) (l : Leg) (a : D) : Bits :=
  match l with
  | .readOut | .undoBack => P.mask i a
  | .readBack | .undoOut => blank

/-- One oriented representative for each two-cell rule.
For the return legs the physical forward step uses the reverse orientation. -/
inductive Local : List (Cell D I) → List (Cell D I) → Prop
  | move (a b : D) (i : I) (l : Leg) (r : Bits) :
      Local [.left a, .head b (.travel i l) r]
        [.head a (.travel i l) (toggle (P.change i l a) r), .right b]
  | read (a : D) (i : I) (r : Bits) (h : P.last a) :
      Local [.head a (.joint (some i)) r] [.head a (.travel i .readOut) r]
  | readTurn (a : D) (i : I) (r : Bits) (h : P.first a) :
      Local [.head a (.travel i .readOut) r] [.head a (.travel i .readBack) r]
  | before (a : D) (i : I) (r : Bits) (h : P.last a) :
      Local [.head a (.travel i .readBack) r] [.head a (.before i) r]
  | cross (a : D) (i : I) (r : Bits) (h : P.last a) (ok : P.test i r = true) :
      Local [.head a (.before i) r] [.head a (.after i) r]
  | undo (a : D) (i : I) (r : Bits) (h : P.last a) :
      Local [.head a (.after i) r] [.head a (.travel i .undoOut) r]
  | undoTurn (a : D) (i : I) (r : Bits) (h : P.first a) :
      Local [.head a (.travel i .undoOut) r] [.head a (.travel i .undoBack) r]
  | exit (a : D) (i : I) (r : Bits) (h : P.last a) :
      Local [.head a (.travel i .undoBack) r] [.head a (.exit i) r]
  | advance (a : D) (i : I) (h : P.last a) :
      Local [.head a (.exit i) blank] [.head a (.joint (P.next i)) blank]

def fault (q : Phase I) (r : Bits) : Prop :=
  match q with
  | .joint _ | .exit _ => r ≠ blank
  | .after i => P.test i r ≠ true
  | _ => False

def table : Table (Cell D I) where
  replace x y := P.Local x y ∨ P.Local y x
  zero x := ∃ a q r, x = [.head a q r] ∧ P.fault q r
  reverse := Or.symm
  size := by
    rintro x y (h | h) <;> cases h <;> simp
  zero_size := by
    rintro _ ⟨_, _, _, rfl, _⟩
    simp

abbrev Path (x y : List (Cell D I)) := P.table.Reach x y

/-- Nearest cells come first in either wing. -/
def focus (p : List D) (a : D) (s : List D) (q : Phase I) (r : Bits) : List (Cell D I) :=
  p.reverse.map Cell.left ++ .head a q r :: s.map Cell.right

variable {P} {a b : D} {q t : Phase I} {r v : Bits}

theorem unary (p s : List D) (e : P.Local [.head a q r] [.head a t v]) :
    P.Path (focus p a s q r) (focus p a s t v) :=
  .single ⟨p.reverse.map Cell.left, _, _, s.map Cell.right,
    by simp [focus], by simp [focus], Or.inl e⟩

theorem error (p s : List D) (h : P.fault q r) : P.table.Exposed (focus p a s q r) :=
  ⟨p.reverse.map Cell.left, [.head a q r], s.map Cell.right, by simp [focus], a, q, r, rfl, h⟩

variable (P)

theorem left (p : List D) (a b : D) (s : List D) (i : I) (l : Leg) (r : Bits) :
    P.Path (focus (a :: p) b s (.travel i l) r)
      (focus p a (b :: s) (.travel i l) (toggle (P.change i l a) r)) :=
  .single ⟨p.reverse.map Cell.left, _, _, s.map Cell.right,
    by simp [focus], by simp [focus], Or.inl (.move a b i l r)⟩

theorem right (p : List D) (a b : D) (s : List D) (i : I) (l : Leg) (r : Bits) :
    P.Path (focus p a (b :: s) (.travel i l) r)
      (focus (a :: p) b s (.travel i l) (toggle (P.change i l a) r)) := by
  have h := Table.reverse_path (P.left p a b s i l (toggle (P.change i l a) r))
  rwa [toggle_twice] at h

/-- The head can reach the right endpoint from any position on either
leg. This makes no assumption on the initial register. -/
theorem to_right (p : List D) (a : D) (s : List D) (i : I) (l : Leg) (r : Bits)
    {body : List D} {last : D} (eq : p.reverse ++ a :: s = body ++ [last]) :
    ∃ r', P.Path (focus p a s (.travel i l) r) (focus body.reverse last [] (.travel i l) r') := by
  induction s generalizing p a r with
  | nil =>
    have h := congrArg List.reverse eq
    simp only [List.reverse_append, List.reverse_singleton, List.reverse_reverse,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, .refl⟩
  | cons b s ih =>
    obtain ⟨u, h⟩ := ih (a :: p) b (toggle (P.change i l a) r) (by simpa)
    exact ⟨u, (P.right p a b s i l r).trans h⟩

/-- The triple read by a whole left sweep, calculated from the actual
individual two-cell rules. -/
theorem sweep (p : List D) (first a : D) (s : List D) (i : I) (l : Leg) (r : Bits) :
    P.Path (focus (p ++ [first]) a s (.travel i l) r)
      (focus [] first (p.reverse ++ a :: s) (.travel i l)
        (scan ((p ++ [first]).map (P.change i l)) r)) := by
  induction p generalizing a s r with
  | nil => exact P.left [] first a s i l r
  | cons b p ih =>
    apply (P.left (p ++ [first]) b a s i l r).trans
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append,
      List.map_cons, scan] using ih b (a :: s) (toggle (P.change i l b) r)

theorem no_read (p : List D) (i : I) (l : Leg) (r : Bits)
    (h : l = .readBack ∨ l = .undoOut) : scan (p.map (P.change i l)) r = r := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have e : toggle (P.change i l a) r = r := by
      funext j
      rcases h with rfl | rfl <;> simp [toggle, change, blank]
    rw [List.map_cons, scan, e, ih]

/-- The nonempty payload precedes a final unaddressed stop. The data
in this structure are frozen throughout the verification. -/
structure Region where
  first : D
  more : List D
  last : D
  start : P.first first
  finish : P.last last

end Plan

namespace Plan.Region

open Plan

variable {P : Plan D I} (R : P.Region)

def body := R.first :: R.more

def atEnd (q : Phase I) (r : Bits) : List (Cell D I) :=
  focus R.body.reverse R.last [] q r

def clause (i : I) : Clause :=
  ⟨R.body.reverse.map (P.mask i), P.test i⟩

/-- No lower-level control field carries the list of masks. It is
obtained here by following the head through the fixed cells. -/
theorem read (i : I) (r : Bits) :
    P.Path (R.atEnd (.joint (some i)) r) (R.atEnd (.before i) (scan (R.clause i).masks r)) := by
  have h := P.sweep R.more.reverse R.first R.last [] i .readOut r
  have h' := P.sweep R.more.reverse R.first R.last [] i .readBack (scan (R.clause i).masks r)
  rw [P.no_read _ _ _ _ (Or.inl rfl)] at h'
  simp only [atEnd, body, clause, List.reverse_cons] at h h' ⊢
  refine (unary _ _ (.read _ _ _ R.finish)).trans (h.trans ?_)
  exact (unary _ _ (.readTurn _ _ _ R.start)).trans
    ((Table.reverse_path h').trans (unary _ _ (.before _ _ _ R.finish)))

theorem undo (i : I) (r : Bits) :
    P.Path (R.atEnd (.after i) (scan (R.clause i).masks r)) (R.atEnd (.exit i) r) := by
  have h := P.sweep R.more.reverse R.first R.last [] i .undoOut (scan (R.clause i).masks r)
  rw [P.no_read _ _ _ _ (Or.inr rfl)] at h
  have h' := P.sweep R.more.reverse R.first R.last [] i .undoBack r
  simp only [atEnd, body, clause, List.reverse_cons] at h h' ⊢
  refine (unary _ _ (.undo _ _ _ R.finish)).trans (h.trans ?_)
  exact (unary _ _ (.undoTurn _ _ _ R.start)).trans
    ((Table.reverse_path h').trans (unary _ _ (.exit _ _ _ R.finish)))

theorem cross (i : I) (r : Bits) (h : P.test i r = true) :
    P.Path (R.atEnd (.before i) r) (R.atEnd (.after i) r) :=
  unary _ _ (.cross _ _ _ R.finish h)

theorem advance (i : I) :
    P.Path (R.atEnd (.exit i) blank) (R.atEnd (.joint (P.next i)) blank) :=
  unary _ _ (.advance _ _ R.finish)

theorem pass (i : I) (h : (R.clause i).trueOnData) :
    P.Path (R.atEnd (.joint (some i)) blank) (R.atEnd (.joint (P.next i)) blank) :=
  (R.read i blank).trans ((R.cross i (R.clause i).bits h).trans
    ((R.undo i blank).trans (R.advance i)))

end Plan.Region

/-- Consecutive indices follow the plan. A final step has no successor. -/
inductive Ordered (P : Plan D I) : List I → Prop
  | nil : Ordered P []
  | cons {i : I} {is : List I} : P.next i = is.head? → Ordered P is → Ordered P (i :: is)

namespace Plan.Region

open Plan

variable {P : Plan D I} (R : P.Region)

def entry (w : List I) := R.atEnd (.joint w.head?) blank

theorem perform {w : List I} (order : Ordered P w) (ok : Valid (w.map R.clause)) :
    P.Path (R.entry w) (R.atEnd (.joint none) blank) := by
  induction order with
  | nil => exact .refl
  | @cons i t step _ ih =>
    rw [List.map_cons, valid_cons] at ok
    have e := R.pass i ok.1
    rw [step] at e
    exact e.trans (ih ok.2)

/-- An accepting path in the abstract verifier can always be implemented
by local rewrites on the locked region. -/
theorem implement {w : List I} (order : Ordered P w)
    (ok : Reach (Verifier.start (w.map R.clause)) (success (w.map R.clause))) :
    P.Path (R.entry w) (R.atEnd (.joint none) blank) :=
  R.perform order ((success_iff _).mp ok)

end Plan.Region

namespace Plan

variable {P : Plan D I} {x y goal : List (Cell D I)}

/-- A surviving region can return to the indicated configuration. -/
def Back (P : Plan D I) (goal x : List (Cell D I)) : Prop :=
  P.table.Survives x → P.Path x goal

theorem Back.pull (e : P.Path x y) (h : P.Back goal y) : P.Back goal x :=
  fun hx => e.trans (h (hx.follow e))

theorem Back.alternative (h : P.Back goal x) :
    P.Path x goal ∨ ∃ y, P.Path x y ∧ P.table.Exposed y := by
  by_cases hx : P.table.Survives x
  · exact Or.inl (h hx)
  · unfold Table.Survives at hx
    push_neg at hx
    exact Or.inr hx

namespace Region

variable (R : P.Region)

theorem before_back (i : I) (r : Bits)
    (h : ∀ v, P.Back goal (R.atEnd (.joint (some i)) v)) :
    P.Back goal (R.atEnd (.before i) r) := by
  have e := R.read i (scan (R.clause i).masks.reverse r)
  have he := reverse_scan (R.clause i).masks.reverse r
  rw [List.reverse_reverse] at he
  rw [he] at e
  exact Back.pull (Table.reverse_path e) (h _)

theorem after_back (i : I) (r : Bits)
    (h : ∀ v, P.Back goal (R.atEnd (.joint (some i)) v)) :
    P.Back goal (R.atEnd (.after i) r) := by
  by_cases ok : P.test i r = true
  · exact Back.pull (Table.reverse_path (R.cross i r ok)) (R.before_back i r h)
  · intro hs
    exact (hs.unexposed (error _ _ (q := .after i) ok)).elim

theorem exit_back (i : I) (r : Bits)
    (h : ∀ v, P.Back goal (R.atEnd (.joint (some i)) v)) :
    P.Back goal (R.atEnd (.exit i) r) :=
  Back.pull (Table.reverse_path (R.undo i r)) (R.after_back i _ h)

theorem entry_back (p n : List I) (h : Ordered P (p.reverse ++ n)) (r : Bits) :
    P.Back (R.entry (p.reverse ++ n)) (R.atEnd (.joint n.head?) r) := by
  induction p generalizing n r with
  | nil =>
    intro hs
    by_cases hr : r = blank
    · subst r
      exact .refl
    · exact (hs.unexposed (error _ _ (q := .joint n.head?) hr)).elim
  | cons i p ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
    have order_suffix (xs : List I) (hs : Ordered P (xs ++ i :: n)) :
        Ordered P (i :: n) := by
      induction xs with
      | nil => exact hs
      | cons j xs it =>
        cases hs with
        | cons _ ht => exact it ht
    have nx : P.next i = n.head? := by
      cases order_suffix p.reverse h with
      | cons he _ => exact he
    by_cases hr : r = blank
    · subst r
      rw [← nx]
      exact Back.pull (Table.reverse_path (R.advance i)) (R.exit_back i blank (ih (i :: n) h))
    · intro hs
      exact (hs.unexposed (error _ _ (q := .joint n.head?) hr)).elim

theorem end_back (i : I) (l : Leg) (r : Bits)
    (h : ∀ v, P.Back goal (R.atEnd (.joint (some i)) v)) :
    P.Back goal (R.atEnd (.travel i l) r) := by
  cases l with
  | readOut =>
    exact Back.pull (Table.reverse_path (unary _ _ (.read _ _ _ R.finish))) (h _)
  | readBack =>
    exact Back.pull (unary _ _ (.before _ _ _ R.finish)) (R.before_back i _ h)
  | undoOut =>
    exact Back.pull (Table.reverse_path (unary _ _ (.undo _ _ _ R.finish))) (R.after_back i _ h)
  | undoBack =>
    exact Back.pull (unary _ _ (.exit _ _ _ R.finish)) (R.exit_back i _ h)

/-- An arbitrary traveling head can be returned to the first blank
entry, or a zero is exposed. The index must be in the given schedule,
and the two wings and the head together must cover the locked payload.
There is no reachability or register-correctness hypothesis. -/
theorem rollback (p n : List I) (i : I) (l : Leg) (r : Bits)
    (order : Ordered P (p.reverse ++ i :: n)) (u : List D) (a : D) (v : List D)
    (payload : u.reverse ++ a :: v = R.body ++ [R.last]) :
    let x := focus u a v (.travel i l) r
    P.Path x (R.entry (p.reverse ++ i :: n)) ∨ ∃ y, P.Path x y ∧ P.table.Exposed y := by
  obtain ⟨r', e⟩ := P.to_right u a v i l r payload
  exact (Back.pull e (R.end_back i l r' (R.entry_back p (i :: n) order))).alternative

end Region

end Plan

namespace Ordered

variable {P : Plan D I} {p s u : List I}

theorem suffix (h : Ordered P (p ++ s)) : Ordered P s := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    cases h with
    | cons _ ht => exact ih ht

/-- Two terminating schedules with the same first index coincide. -/
theorem same_head (hs : Ordered P s) (hu : Ordered P u) (he : s.head? = u.head?) : s = u := by
  induction hs generalizing u with
  | nil => cases hu <;> simp_all
  | @cons i is h _ ih =>
    cases hu with
    | nil => cases he
    | @cons j js h' hj =>
      have : i = j := Option.some.inj he
      subst j
      rw [ih hj (h.symm.trans h')]

end Ordered

namespace Plan

variable {P : Plan D I} {x y : List (Cell D I)}

def payload : Cell D I → D
  | .left a | .right a | .head a _ _ => a

theorem Local.payload_eq (h : P.Local x y) : x.map payload = y.map payload := by
  cases h <;> rfl

namespace Region

variable (R : P.Region)

/-- The stop signals in the payload occur only at the two intended ends. -/
structure Distinct : Prop where
  first : ∀ p a s, p ++ a :: s = R.body ++ [R.last] → P.first a → p = []
  last : ∀ p a s, p ++ a :: s = R.body ++ [R.last] → P.last a → p = R.body

/-- Every clause strictly before the given joint has been checked. -/
def Passed (w : List I) (i : Option I) : Prop :=
  ∃ p s, w = p ++ s ∧ s.head? = i ∧ Valid (p.map R.clause)

theorem passed_cut {p s : List I} (h : Ordered P (p ++ s)) :
    R.Passed (p ++ s) s.head? ↔ Valid (p.map R.clause) := by
  constructor
  · rintro ⟨p', s', eq, he, hv⟩
    have h' : Ordered P (p' ++ s') := eq ▸ h
    have := Ordered.same_head h'.suffix h.suffix he
    subst s'
    have := List.append_cancel_right eq
    subst p'
    exact hv
  · exact fun hv => ⟨p, s, rfl, rfl, hv⟩

theorem passed_next {w : List I} (order : Ordered P w) (i : I) (hi : i ∈ w) :
    R.Passed w (P.next i) ↔ R.Passed w (some i) ∧ (R.clause i).trueOnData := by
  obtain ⟨p, s, rfl⟩ := List.mem_iff_append.mp hi
  have hn : P.next i = s.head? := by
    cases order.suffix with
    | cons he _ => exact he
  have order' : Ordered P ((p ++ [i]) ++ s) := by simpa
  have hc := R.passed_cut order'
  rw [List.append_assoc, List.singleton_append, List.map_append, List.map_singleton] at hc
  rw [hn, hc, show some i = (i :: s).head? from rfl, R.passed_cut order]
  simp only [Valid, List.forall_mem_append]
  simp

/-- On a reading leg we complete the scan from the current head to the
left edge. The resulting bits must agree with the whole clause. This
condition can be checked in either direction of any movement rule. -/
def proper (w : List I) (p : List D) (q : Phase I) (r : Bits) : Prop :=
  match q with
  | .joint i => R.Passed w i ∧ r = blank
  | .travel i .readOut =>
    R.Passed w (some i) ∧ scan (p.reverse.map (P.mask i)) r = (R.clause i).bits
  | .travel i .readBack | .before i => R.Passed w (some i) ∧ r = (R.clause i).bits
  | .after i | .travel i .undoOut =>
    R.Passed w (some i) ∧ r = (R.clause i).bits ∧ (R.clause i).trueOnData
  | .travel i .undoBack =>
    R.Passed w (some i) ∧ scan (p.reverse.map (P.mask i)) r = (R.clause i).bits ∧
      (R.clause i).trueOnData
  | .exit i => R.Passed w (some i) ∧ r = blank ∧ (R.clause i).trueOnData

def validCell (w : List I) (p : List D) : Cell D I → Prop
  | .head _ q r => R.proper w p q r
  | _ => True

noncomputable def Good (w : List I) : List D → List (Cell D I) → Prop
  | _, [] => True
  | p, a :: xs => R.validCell w p a ∧ Good w (p ++ [payload a]) xs

theorem good_append (w : List I) (p : List D) (u v : List (Cell D I)) :
    R.Good w p (u ++ v) ↔ R.Good w p u ∧ R.Good w (p ++ u.map payload) v := by
  induction u generalizing p with
  | nil => simp [Good]
  | cons a u ih => simp only [Good, List.cons_append, ih, List.map_cons, List.append_assoc,
      List.nil_append, and_assoc]

theorem scan_full (i : I) (r : Bits) :
    scan (R.body.reverse.map (P.mask i)) r = (R.clause i).bits ↔ r = blank := by
  change scan (R.clause i).masks r = scan (R.clause i).masks blank ↔ r = blank
  constructor
  · intro h
    simpa using congrArg (scan (R.clause i).masks.reverse) h
  · rintro rfl
    rfl

theorem good_local {w : List I} (d : R.Distinct) (order : Ordered P w)
    (all : ∀ i, i ∈ w) (h : P.Local x y) (p s : List D)
    (eq : p ++ x.map payload ++ s = R.body ++ [R.last]) : R.Good w p x ↔ R.Good w p y := by
  have zero (r : Bits) : toggle blank r = r := by
    funext j
    simp [toggle, blank]
  cases h with
  | move a b i l r => cases l <;> simp [Good, validCell, proper, payload, change, scan, zero]
  | read a i r hl | exit a i r hl =>
    have hp := d.last p a s (by simpa [payload] using eq) hl
    subst p
    simp [Good, validCell, proper, R.scan_full, -List.map_reverse]
  | readTurn a i r hf | undoTurn a i r hf =>
    have hp := d.first p a s (by simpa [payload] using eq) hf
    subst p
    simp [Good, validCell, proper, scan]
  | before | undo => simp [Good, validCell, proper]
  | cross a i r hl ok =>
    simp only [Good, validCell, proper, and_true]
    exact ⟨fun ⟨hp, he⟩ => ⟨hp, he, by subst r; exact ok⟩, fun h => ⟨h.1, h.2.1⟩⟩
  | advance a i hl => simp [Good, validCell, proper, R.passed_next order i (all i)]

def Clean (w : List I) (x : List (Cell D I)) : Prop :=
  x.map payload = R.body ++ [R.last] ∧ R.Good w [] x

variable {w : List I}

theorem clean_context (d : R.Distinct) (order : Ordered P w) (all : ∀ i, i ∈ w)
    (h : P.Local x y) (p s : List (Cell D I)) :
    R.Clean w (p ++ x ++ s) ↔ R.Clean w (p ++ y ++ s) := by
  simp only [Clean, good_append, List.nil_append, List.map_append, ← h.payload_eq]
  exact and_congr_right fun he => and_congr
    (and_congr_right fun _ => R.good_local d order all h _ _ he) Iff.rfl

theorem clean_step (d : R.Distinct) (order : Ordered P w) (all : ∀ i, i ∈ w)
    (e : P.table.Step x y) : R.Clean w x ↔ R.Clean w y := by
  obtain ⟨p, a, b, s, rfl, rfl, h | h⟩ := e
  · exact R.clean_context d order all h _ _
  · exact (R.clean_context d order all h _ _).symm

theorem preserved (d : R.Distinct) (order : Ordered P w) (all : ∀ i, i ∈ w)
    (e : P.Path x y) : R.Clean w x ↔ R.Clean w y := by
  induction e with
  | refl => exact Iff.rfl
  | tail _ h ih => exact ih.trans (R.clean_step d order all h)

theorem clean_joint (i : Option I) :
    R.Clean w (R.atEnd (.joint i) blank) ↔ R.Passed w i := by
  have good_left (p u : List D) : R.Good w p (u.map Cell.left) := by
    induction u generalizing p with
    | nil => exact trivial
    | cons a u ih => exact ⟨trivial, ih _⟩
  simp [Clean, atEnd, focus, good_append, good_left, Good, validCell, proper,
    List.map_map, Function.comp_def, payload]

theorem entry_clean : R.Clean w (R.entry w) :=
  (R.clean_joint w.head?).mpr ⟨[], w, rfl, rfl, by simp [Valid]⟩

theorem unexposed (hc : R.Clean w x) : ¬P.table.Exposed x := by
  rintro ⟨p, u, s, rfl, a, q, r, rfl, hf⟩
  have h := hc.2
  rw [good_append, good_append] at h
  have reg : R.proper w ([] ++ p.map payload) q r := h.1.2.1
  cases q with
  | joint => exact hf reg.2
  | exit => exact hf reg.2.1
  | after i =>
    have eq := reg.2.1
    subst r
    exact hf reg.2.2
  | travel | before => exact hf

/-- All paths, including paths using the rules backwards, keep the entry
away from the local zeros. The schedule must include every available index. -/
theorem survives (d : R.Distinct) (order : Ordered P w) (all : ∀ i, i ∈ w) :
    P.table.Survives (R.entry w) :=
  fun _ e => R.unexposed ((R.preserved d order all e).mp R.entry_clean)

/-- The physical verification channel accepts exactly the same payloads
as the abstract verifier. -/
theorem acceptance_iff (d : R.Distinct) (order : Ordered P w) (all : ∀ i, i ∈ w) :
    P.Path (R.entry w) (R.atEnd (.joint none) blank) ↔
      Reach (Verifier.start (w.map R.clause)) (success (w.map R.clause)) := by
  refine ⟨fun h => ?_, R.implement order⟩
  have hc := (R.preserved d order all h).mp R.entry_clean
  obtain ⟨p, s, eq, he, hv⟩ := (R.clean_joint none).mp hc
  have : s = [] := by cases s <;> simp_all
  simpa [success_iff, eq, this] using hv

/-- The non-travel phases can occur only at the final stop. -/
inductive Locked : List (Cell D I) → Prop
  | stopped (q : Phase I) (r : Bits) : Locked (R.atEnd q r)
  | moving (i : I) (l : Leg) (r : Bits) (p : List D) (a : D) (s : List D) :
      p.reverse ++ a :: s = R.body ++ [R.last] → Locked (focus p a s (.travel i l) r)

theorem joint_back (order : Ordered P w) (all : ∀ i, i ∈ w) (u : Option I) (r : Bits) :
    P.Back (R.entry w) (R.atEnd (.joint u) r) := by
  cases u with
  | none => simpa using R.entry_back w.reverse [] (by simpa) r
  | some i =>
    obtain ⟨p, s, rfl⟩ := List.mem_iff_append.mp (all i)
    simpa using R.entry_back p.reverse (i :: s) (by simpa using order) r

/-- Uniform recovery including forged unary phases and the final joint.
The condition on the spelling is geometric. No correctness of registers,
masks, or test data is needed. -/
theorem rollback_all (order : Ordered P w) (all : ∀ i, i ∈ w) (h : R.Locked x) :
    P.Path x (R.entry w) ∨ ∃ y, P.Path x y ∧ P.table.Exposed y := by
  have back (i : I) := R.joint_back order all (some i)
  apply Back.alternative
  cases h with
  | stopped q r =>
    cases q with
    | joint u => exact R.joint_back order all u r
    | travel i l => exact R.end_back i l r (back i)
    | before i => exact R.before_back i r (back i)
    | after i => exact R.after_back i r (back i)
    | exit i => exact R.exit_back i r (back i)
  | moving i l r p a s he =>
    obtain ⟨v, e⟩ := P.to_right p a s i l r he
    exact Back.pull e (R.end_back i l v (back i))

end Region

/-- An address can refer to any named bit in a cell. In particular a
single cell may carry several addressed bits. A stop supplies none. -/
structure Wiring (P : Plan D I) (A : Type) where
  address : I → Fin 3 → A
  slot : A → D → Option Bool
  mask_eq : ∀ i a j, P.mask i a j = (slot (address i j) a).getD false
  stop : ∀ u a, P.last a → slot u a = none

namespace Wiring

variable {A : Type} (W : Wiring P A) (R : P.Region)

theorem scan_slot (i : I) (j : Fin 3) (u : List D) (r : Bits) :
    scan (u.map (P.mask i)) r j =
      (u.filterMap (W.slot (W.address i j))).foldl Bool.xor (r j) := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, scan, ih]
    cases he : W.slot (W.address i j) a <;>
      simp [toggle, W.mask_eq, he]

/-- Every requested address is present exactly once with the indicated
value. Requests may repeat, including within a single clause. -/
def Stores (value : A → Bool) : Prop :=
  ∀ i j, (R.body ++ [R.last]).filterMap (W.slot (W.address i j)) = [value (W.address i j)]

variable {value : A → Bool}

theorem reads (h : W.Stores R value) (i : I) :
    (R.clause i).bits = fun j => value (W.address i j) := by
  funext j
  have eq := h i j
  simp [List.filterMap_append, W.stop _ _ R.finish] at eq
  change scan (R.body.reverse.map (P.mask i)) blank j = _
  rw [W.scan_slot]
  simp [eq, blank]

/-- The endpoint is reachable exactly when the tests on the addressed
payload all pass. This does not assume the path respects the order or
direction of the intended computation. -/
theorem accepts {w : List I} (d : R.Distinct) (order : Ordered P w)
    (all : ∀ i, i ∈ w) (h : W.Stores R value) :
    P.Path (R.entry w) (R.atEnd (.joint none) blank) ↔
      ∀ i, P.test i (fun j => value (W.address i j)) = true := by
  rw [R.acceptance_iff d order all, success_iff]
  simp [Valid, Clause.trueOnData, W.reads R h, all]
  rfl

end Wiring

end Plan

end ShortGroups.Control
