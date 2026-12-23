import ShortGroups.Control
import ShortGroups.Ownership
import Mathlib.Data.List.Chain

/-!
Acquisition and release, including a change of side at success.
The ambient alphabet may contain any number of kinds of locked region.
Each protocol names the symbols and local rules for one such kind.
-/

noncomputable section

namespace ShortGroups.Acquire

open Transfer Control Verifier

/-- D is a frozen cell with slots and guesses. A is the type of idle
data. Only a cursor or a head names the committed side. -/
structure Protocol (X A D I : Type) where
  plan : Plan D I
  order : List I
  ordered : Ordered plan order
  covers : ∀ i, i ∈ order
  read : Bool → D → A
  idle : A → X
  left : D → X
  right : D → X
  cursor : D → Bool → X
  head : D → Bool → Phase I → Bits → X
  join : D → D → Prop
  replace : Prop

variable {X A D I : Type}

namespace Protocol

variable (P : Protocol X A D I)

def commit (s : Bool) (x : List D) : List X := x.map (P.idle ∘ P.read s)

def partialWord (s : Bool) (p : List D) (a : D) : List X :=
  p.map P.left ++ [P.cursor a s]

def embed (s : Bool) : Control.Cell D I → X
  | .left a => P.left a
  | .right a => P.right a
  | .head a q r => P.head a s q r

/-- Inclusion of elementary rules in the ambient table. For a controller
step the join test only matters in the two-cell case. Extra zero rules
elsewhere in the table are allowed. -/
structure Includes (T : Table X) : Prop where
  start : ∀ a s, P.plan.first a → T.replace [P.idle (P.read s a)] [P.cursor a s]
  take : ∀ a b s, P.join a b →
    T.replace [P.cursor a s, P.idle (P.read s b)] [P.left a, P.cursor b s]
  enter : ∀ a s, P.plan.last a →
    T.replace [P.cursor a s] [P.head a s (.joint P.order.head?) blank]
  travel : ∀ {x y}, (P.plan.table.replace x y) → (x.map Plan.payload).IsChain P.join →
    ∀ s, T.replace (x.map (P.embed s)) (y.map (P.embed s))
  fault : ∀ a q r, P.plan.fault q r → ∀ s, T.zero [P.head a s q r]
  change : P.replace → ∀ a, P.plan.last a → T.replace
    [P.head a false (.joint none) blank] [P.head a true (.joint none) blank]
  kill : ¬P.replace → ∀ a, P.plan.last a → T.zero [P.head a false (.joint none) blank]

variable {P} {T : Table X} {x y : List X}

theorem one (h : T.replace x y) : T.Reach x y :=
  .single ⟨[], x, y, [], by simp, by simp, h⟩

namespace Includes

variable (H : P.Includes T)

include H

/-- A cursor can be placed at the end of any joined prefix, including a
prefix whose slot guesses are entirely wrong. -/
theorem acquire (s : Bool) (p : List D) (a : D)
    (start : ∀ b ∈ (p ++ [a]).head?, P.plan.first b)
    (joined : (p ++ [a]).IsChain P.join) :
    T.Reach (P.commit s (p ++ [a])) (P.partialWord s p a) := by
  induction p using List.reverseRecOn generalizing a with
  | nil => exact one (H.start a s (start _ rfl))
  | append_singleton p b ih =>
    have h₀ : ∀ u ∈ (p ++ [b]).head?, P.plan.first u := by
      cases p <;> simpa using start
    have h₁ := ih b h₀ joined.left_of_append
    have h₂ : P.join b a := by
      rw [List.append_assoc, List.singleton_append] at joined
      exact joined.right_of_append.rel_head
    have h₃ := Table.path_append h₁ (x' := [P.idle (P.read s a)]) .refl
    have h₄ := Table.path_context (p.map P.left) [] (one (H.take b a s h₂))
    simp only [partialWord, commit, List.map_append, List.map_singleton, Function.comp_apply,
      List.append_assoc, List.singleton_append, List.append_nil] at h₃ h₄ ⊢
    exact h₃.trans h₄

theorem release (s : Bool) (p : List D) (a : D)
    (start : ∀ b ∈ (p ++ [a]).head?, P.plan.first b)
    (joined : (p ++ [a]).IsChain P.join) (u v : List X) :
    T.Reach (u ++ P.partialWord s p a ++ v) (u ++ P.commit s (p ++ [a]) ++ v) :=
  Table.path_context u v (Table.reverse_path (H.acquire s p a start joined))

variable {u v : List (Control.Cell D I)}

theorem step (s : Bool) (joined : (u.map Plan.payload).IsChain P.join)
    (e : P.plan.table.Step u v) :
    T.Step (u.map (P.embed s)) (v.map (P.embed s)) ∧ v.map Plan.payload = u.map Plan.payload := by
  obtain ⟨p, x, y, q, rfl, rfl, h⟩ := e
  rw [List.map_append, List.map_append] at joined
  constructor
  · exact ⟨p.map (P.embed s), _, _, q.map (P.embed s), by simp, by simp,
      H.travel h joined.left_of_append.right_of_append s⟩
  · have eq : x.map Plan.payload = y.map Plan.payload := by
      rcases h with h | h
      · exact h.payload_eq
      · exact h.payload_eq.symm
    simp [eq]

/-- Every controller path can be run on either committed side. The
initial join tests suffice, since each step fixes the payload. -/
theorem follow (s : Bool) (joined : (u.map Plan.payload).IsChain P.join)
    (e : P.plan.Path u v) :
    T.Reach (u.map (P.embed s)) (v.map (P.embed s)) ∧ v.map Plan.payload = u.map Plan.payload := by
  induction e with
  | refl => exact ⟨.refl, rfl⟩
  | tail _ h ih =>
    have next := H.step s (by rw [ih.2]; exact joined) h
    exact ⟨ih.1.tail next.1, next.2.trans ih.2⟩

theorem error (s : Bool) (h : P.plan.table.Exposed u) :
    T.Exposed (u.map (P.embed s)) := by
  obtain ⟨p, x, q, rfl, a, t, r, rfl, hf⟩ := h
  exact ⟨p.map (P.embed s), _, q.map (P.embed s), by simp [embed], H.fault a t r hf s⟩

variable (R : P.plan.Region)

theorem lock (s : Bool) (joined : (R.body ++ [R.last]).IsChain P.join) :
    T.Reach (P.commit s (R.body ++ [R.last])) ((R.entry P.order).map (P.embed s)) := by
  have first : ∀ b ∈ (R.body ++ [R.last]).head?, P.plan.first b := by
    simpa [Plan.Region.body] using R.start
  apply (H.acquire s R.body R.last first joined).trans
  have h := Table.path_context (R.body.map P.left) [] (one (H.enter R.last s R.finish))
  simpa [partialWord, Plan.Region.entry, Plan.Region.atEnd, Plan.focus, embed,
    List.map_map, Function.comp_def] using h

theorem check (s : Bool) (joined : (R.body ++ [R.last]).IsChain P.join)
    (ok : Valid (P.order.map R.clause)) :
    T.Reach (P.commit s (R.body ++ [R.last]))
      (R.body.map P.left ++ [P.head R.last s (.joint none) blank]) := by
  have chain : ((R.entry P.order).map Plan.payload).IsChain P.join := by
    simpa [Plan.Region.entry, Plan.Region.atEnd, Plan.focus, Plan.payload,
      List.map_map, Function.comp_def] using joined
  have h := H.follow s chain (R.perform P.ordered ok)
  apply (H.lock R s joined).trans
  simpa [Plan.Region.atEnd, Plan.focus, embed, List.map_map, Function.comp_def] using h.1

theorem switch (joined : (R.body ++ [R.last]).IsChain P.join)
    (ok : Valid (P.order.map R.clause)) (kind : P.replace) :
    T.Reach (P.commit false (R.body ++ [R.last])) (P.commit true (R.body ++ [R.last])) := by
  apply (H.check R false joined ok).trans
  have h := Table.path_context (R.body.map P.left) [] (one (H.change kind R.last R.finish))
  simp only [List.append_nil] at h
  exact h.trans (Table.reverse_path (H.check R true joined ok))

theorem zero (joined : (R.body ++ [R.last]).IsChain P.join)
    (ok : Valid (P.order.map R.clause)) (kind : ¬P.replace) :
    ∃ y, T.Reach (P.commit false (R.body ++ [R.last])) y ∧ T.Exposed y :=
  ⟨_, H.check R false joined ok, R.body.map P.left, _, [], by simp, H.kill kind R.last R.finish⟩

/-- A complete checked region can be released without changing the
selected slot, even when its head or register was supplied by an
adversary. No escape through a register fault is possible in a survivor. -/
theorem restore (s : Bool) (joined : (R.body ++ [R.last]).IsChain P.join)
    (hu : R.Locked u) (live : T.Survives (u.map (P.embed s))) :
    T.Reach (u.map (P.embed s)) (P.commit s (R.body ++ [R.last])) := by
  have payload : u.map Plan.payload = R.body ++ [R.last] := by
    cases hu with
    | stopped q r =>
      simp [Plan.Region.atEnd, Plan.focus, Plan.payload, List.map_map, Function.comp_def]
    | moving i l r p a v e =>
      simpa [Plan.focus, Plan.payload, List.map_map, Function.comp_def] using e
  have h : (u.map Plan.payload).IsChain P.join := payload.symm ▸ joined
  rcases R.rollback_all P.ordered P.covers hu with back | ⟨_, e, hf⟩
  · exact (H.follow s h back).1.trans (Table.reverse_path (H.lock R s joined))
  · exact (live _ (H.follow s h e).1 (H.error s hf)).elim

theorem restore_context (s : Bool) (joined : (R.body ++ [R.last]).IsChain P.join)
    (hu : R.Locked u) (x y : List X)
    (live : T.Survives (x ++ u.map (P.embed s) ++ y)) :
    T.Reach (x ++ u.map (P.embed s) ++ y) (x ++ P.commit s (R.body ++ [R.last]) ++ y) :=
  Table.path_context x y (H.restore R s joined hu (Table.Survives.factor x y live))

end Includes

end Protocol

variable {B : Type} {L : ℕ} {T : Table X} {U : Table B} {C : Code X B L}

/-- A certificate for a replacement is a choice of frozen slots and
test data, with a proof that each local test is true. It need not
include any low-level execution trace. -/
def Witness (T : Table X) (x : List X) (result : Option (List X)) : Prop :=
  ∃ (A D I : Type) (P : Protocol X A D I) (R : P.plan.Region),
    P.Includes T ∧ (R.body ++ [R.last]).IsChain P.join ∧
    Valid (P.order.map R.clause) ∧ x = P.commit false (R.body ++ [R.last]) ∧
    match result with
    | none => ¬P.replace
    | some y => P.replace ∧ y = P.commit true (R.body ++ [R.last])

theorem Witness.move {x y : List X} (h : Witness T x (some y)) : T.Reach x y := by
  obtain ⟨_, _, _, _, R, H, joined, ok, rfl, kind, rfl⟩ := h
  exact H.switch R joined ok kind

theorem Witness.kill {x : List X} (h : Witness T x none) :
    ∃ y, T.Reach x y ∧ T.Exposed y := by
  obtain ⟨_, _, _, _, R, H, joined, ok, rfl, kind⟩ := h
  exact H.zero R joined ok kind

def simulation
    (move : ∀ {x u v}, C.enc x u → U.replace u v → ∃ y, Witness T x (some y) ∧ C.enc y v)
    (kill : ∀ {x u}, C.enc x u → U.zero u → Witness T x none) : Simulation T U C where
  move h e := by
    obtain ⟨y, hw, enc⟩ := move h e
    exact ⟨y, hw.move, enc⟩
  kill h e := (kill h e).kill

/-- A concrete spelling with idle reading y. A cursor may be followed
by an idle suffix. A checking head covers the full region. -/
inductive Spelling (T : Table X) : List X → List X → Prop
  | idle (x : List X) : Spelling T x x
  | cursor {A D I : Type} (P : Protocol X A D I) (s : Bool) (p : List D) (a : D) (z : List X)
      (H : P.Includes T) (start : ∀ b ∈ (p ++ [a]).head?, P.plan.first b)
      (joined : (p ++ [a]).IsChain P.join) :
      Spelling T (P.partialWord s p a ++ z) (P.commit s (p ++ [a]) ++ z)
  | locked {A D I : Type} (P : Protocol X A D I) (R : P.plan.Region)
      (s : Bool) (u : List (Control.Cell D I)) (H : P.Includes T)
      (joined : (R.body ++ [R.last]).IsChain P.join) (hu : R.Locked u) :
      Spelling T (u.map (P.embed s)) (P.commit s (R.body ++ [R.last]))

theorem Spelling.restore {x y : List X} (h : Spelling T x y) (hx : T.Survives x) :
    T.Reach x y := by
  cases h with
  | idle => exact .refl
  | cursor P s p a z H start joined => exact H.release s p a start joined [] z
  | locked P R s u H joined hu => exact H.restore R s joined hu hx


/-- The remaining obligation in the geometry argument is a static parse.
The existence of a rewriting path back to an idle reading is proved here. -/
def cuts {f : Layout X L} {m : X → Ownership.Mark} (g : Ownership.Grammar T f m)
    (parse : ∀ {a p b}, f.cut a → Uncut f.cut p → f.cut b →
      T.Survives (a :: (p ++ [b])) → Ownership.Shape ((a :: p).map m) →
      ((a :: p).length = L ∨ (a :: p).length = 2 * L) →
      ∃ y u, Spelling T (a :: p) y ∧ C.enc y u) : Cuts T C := by
  apply g.cuts
  intro a p b ha hp hb h shape len
  obtain ⟨y, u, spell, enc⟩ := parse ha hp hb h shape len
  have live : T.Survives (a :: p) := Table.Survives.prefix (y := [b]) h
  exact ⟨y, u, spell.restore live, enc⟩

end ShortGroups.Acquire
