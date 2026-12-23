import ShortGroups.Acquire
import ShortGroups.Tableau

/-!
A physical side bit, held exclusively by a checking head. The unsigned
controller supplies the register invariant. The only other move flips
the side at a successful replacement. In a zero check the selected side
is always false and success is itself a zero.
-/

noncomputable section

namespace ShortGroups.Readout

open Transfer Control Verifier

inductive Glyph (D I : Type)
  | left (a : D)
  | head (a : D) (s : Bool) (q : Phase I) (r : Bits)
  | right (a : D)
  deriving Fintype

variable {A B D I : Type}

namespace Glyph

def put (s : Bool) : Control.Cell D I → Glyph D I
  | .left a => .left a
  | .right a => .right a
  | .head a q r => .head a s q r

def erase : Glyph D I → Control.Cell D I
  | .left a => .left a
  | .right a => .right a
  | .head a _ q r => .head a q r

def tag : Glyph D I → Option Bool
  | .head _ s _ _ => some s
  | _ => none

def done (a : D) (s : Bool) : Glyph D I := .head a s (.joint none) blank

@[simp] theorem strip (s : Bool) (x : List (Control.Cell D I)) :
    (x.map (put s)).map erase = x := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp [put, erase, ih]

theorem tags {P : Plan D I} {x y : List (Control.Cell D I)}
    (h : P.Local x y) (s : Bool) :
    (x.map (put s)).filterMap tag = (y.map (put s)).filterMap tag := by
  cases h <;> rfl

theorem single {p q : List (Glyph D I)} {a : D} {s t : Bool}
    (h : (p ++ [done a t] ++ q).filterMap tag = [s]) :
    t = s ∧ p.filterMap tag = [] ∧ q.filterMap tag = [] := by
  simp [List.filterMap_append, done, tag] at h
  cases he : p.filterMap tag with
  | nil => simpa [he] using h
  | cons => simp [he] at h

end Glyph

structure Channel (D I : Type) where
  plan : Plan D I
  order : List I
  ordered : Ordered plan order
  covers : ∀ i, i ∈ order
  replace : Prop

namespace Channel

open Glyph

variable (K : Channel D I)

def Allowed (s : Bool) := s = false ∨ K.replace

inductive Local : List (Glyph D I) → List (Glyph D I) → Prop
  | control {u v} (s : Bool) : K.Allowed s → K.plan.table.replace u v →
      Local (u.map (put s)) (v.map (put s))
  | switch (a : D) (s : Bool) : K.replace → K.plan.last a →
      Local [done a s] [done a (!s)]

def table : Table (Glyph D I) where
  replace := K.Local
  zero x := K.plan.table.zero (x.map erase) ∨
    (¬K.replace ∧ ∃ a, K.plan.last a ∧ x = [done a false])
  reverse := by
    intro x y h
    cases h with
    | control s hs e => exact .control s hs (K.plan.table.reverse e)
    | switch a s hr hl => simpa using Local.switch a (!s) hr hl
  size := by
    intro x y h
    cases h with
    | control _ _ e => simpa using K.plan.table.size e
    | switch => simp
  zero_size := by
    rintro x (h | ⟨_, a, _, rfl⟩)
    · simpa using K.plan.table.zero_size h
    · simp

variable (R : K.plan.Region)

/-- A head can be away from the stop only on a travel leg. -/
def Placed : Control.Cell D I → Prop
  | .head _ (.travel _ _) _ => True
  | .head a _ _ => K.plan.last a
  | _ => True

theorem placed_rule {u v : List (Control.Cell D I)} (e : K.plan.table.replace u v) :
    ∀ a ∈ v, K.Placed a := by
  rcases e with e | e <;> cases e <;> simp [Placed] <;> assumption

/-- An invariant on one locked tile. It controls arbitrary contexts
inside the tile, including backwards moves. -/
structure Honest (s : Bool) (x : List (Glyph D I)) : Prop where
  clean : R.Clean K.order (x.map erase)
  side : x.filterMap tag = [s] ∧ K.Allowed s
  placed : ∀ a ∈ x.map erase, K.Placed a

theorem enter (s : Bool) (ok : K.Allowed s) :
    K.Honest R s ((R.entry K.order).map (put s)) := by
  refine ⟨by rw [strip]; exact R.entry_clean, ⟨?_, ok⟩, ?_⟩
  case refine_2 =>
    rw [strip]
    simp only [Plan.Region.entry, Plan.Region.atEnd, Plan.focus, List.forall_mem_append]
    simp [Placed, R.finish]
  have ep (p : List D) : ((p.map Control.Cell.left).map (put (I := I) s)).filterMap tag = [] := by
    induction p with
    | nil => rfl
    | cons a p ih => simpa only [List.map_cons] using ih
  simp only [Plan.Region.entry, Plan.Region.atEnd, Plan.focus, List.map_append,
    List.filterMap_append, ep]
  rfl

variable {K} {R : K.plan.Region} {s : Bool} {x y : List (Glyph D I)}

/-- Discovering a success head anywhere in an honest word certifies
all tests. This uses the prefix passed by that head, independently of
any intended time order on the rewrites. -/
theorem Honest.success {p q : List (Glyph D I)} {a : D} {t : Bool}
    (h : K.Honest R s (p ++ [done a t] ++ q)) : Valid (K.order.map R.clause) := by
  have good := h.1.2
  rw [List.map_append, List.map_append, R.good_append, R.good_append] at good
  have passed : R.Passed K.order none := good.1.2.1.1
  obtain ⟨u, v, eq, he, hv⟩ := passed
  have : v = [] := by cases v <;> simp_all
  simpa [eq, this] using hv

theorem Honest.control {p q : List (Glyph D I)} {u v : List (Control.Cell D I)}
    {t : Bool} (h : K.Honest R s (p ++ u.map (put t) ++ q)) (d : R.Distinct)
    (e : K.plan.table.replace u v) : K.Honest R s (p ++ v.map (put t) ++ q) := by
  refine ⟨?_, ⟨?_, h.2.2⟩, ?_⟩
  · have hc := h.1
    simp only [List.map_append, strip] at hc ⊢
    exact (R.clean_step d K.ordered K.covers ⟨_, _, _, _, rfl, rfl, e⟩).mp hc
  · have eq : (u.map (put t)).filterMap tag = (v.map (put t)).filterMap tag := by
      rcases e with e | e
      · exact tags e t
      · exact (tags e t).symm
    simpa only [List.filterMap_append, eq] using h.2.1
  · have old := h.placed
    simp only [List.map_append, strip, List.forall_mem_append] at old ⊢
    exact ⟨⟨old.1.1, K.placed_rule e⟩, old.2⟩

theorem Honest.switch {p q : List (Glyph D I)} {a : D} {t : Bool}
    (h : K.Honest R s (p ++ [done a t] ++ q)) (kind : K.replace) :
    K.Honest R (!s) (p ++ [done a (!t)] ++ q) := by
  obtain ⟨rfl, hp, hq⟩ := Glyph.single h.2.1
  refine ⟨?_, ⟨?_, Or.inr kind⟩, ?_⟩
  · simpa [done, erase] using h.1
  · rw [List.filterMap_append, List.filterMap_append, hp, hq]
    rfl
  · simpa [done, erase] using h.placed

/-- At each step either nothing changes in the reading, or the old
and new readings are the two sides of a certified replacement. -/
theorem Honest.event (h : K.Honest R s x) (d : R.Distinct) (e : K.table.Step x y) :
    K.Honest R s y ∨
      (K.Honest R (!s) y ∧ K.replace ∧ Valid (K.order.map R.clause)) := by
  obtain ⟨p, u, v, q, rfl, rfl, eq⟩ := e
  change K.Local u v at eq
  cases eq with
  | control t ht move => exact Or.inl (h.control d move)
  | switch a t kind last => exact Or.inr ⟨h.switch kind, kind, h.success⟩

theorem Honest.failure (h : K.Honest R s x) (hz : K.table.Exposed x) :
    s = false ∧ ¬K.replace ∧ Valid (K.order.map R.clause) := by
  obtain ⟨p, u, q, rfl, he | ⟨kind, a, _, rfl⟩⟩ := hz
  · exact (R.unexposed h.1 ⟨p.map erase, u.map erase, q.map erase, by simp, he⟩).elim
  · exact ⟨(Glyph.single h.2.1).1.symm, kind, h.success⟩

/-- All obligations referring to the upper table are static truth
conditions on one frozen payload. -/
structure Labels (K : Channel D I) (R : K.plan.Region) (U : Table B) where
  word : Bool → List B
  move : Valid (K.order.map R.clause) → K.replace →
    word false = word true ∨ U.replace (word false) (word true)
  kill : Valid (K.order.map R.clause) → ¬K.replace → U.zero (word false)

namespace Labels

variable {U : Table B} (F : Labels K R U)

def Reads (x : List (Glyph D I)) (w : List B) : Prop :=
  ∃ s, K.Honest R s x ∧ w = F.word s

theorem update {u : List B} (d : R.Distinct) (h : F.Reads x u) (e : K.table.Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ F.Reads y v := by
  obtain ⟨s, hx, rfl⟩ := h
  rcases hx.event d e with h | ⟨h, kind, valid⟩
  · exact ⟨_, Or.inl rfl, s, h, rfl⟩
  · have rule : F.word s = F.word (!s) ∨ U.replace (F.word s) (F.word (!s)) := by
      cases s
      · exact F.move valid kind
      · exact (F.move valid kind).imp Eq.symm U.reverse
    exact ⟨_, rule.imp_right (fun e => ⟨[], _, _, [], by simp, by simp, e⟩), !s, h, rfl⟩

theorem guard {u : List B} (h : F.Reads x u) (e : K.table.Exposed x) : U.Exposed u := by
  obtain ⟨s, hx, rfl⟩ := h
  obtain ⟨rfl, kind, valid⟩ := hx.failure e
  exact ⟨[], _, [], by simp, F.kill valid kind⟩

end Labels

end Channel


namespace Compiled

open Tableau

variable {S : Type} [Fintype S] {N T : ℕ}
    (C : Circuit S N) (final : S) (kind : Prop)

def channel (T : ℕ) : Channel (Letter (Addr S N T)) (Check S N T) where
  plan := C.plan final T
  order := schedule S N T
  ordered := C.scheduled final
  covers := Circuit.covers_schedule
  replace := kind

theorem valid (k : ℕ) (v : Addr S N T → Bool) :
    Valid ((schedule S N T).map (C.region final k v).clause) ↔ C.Pass final v := by
  rw [← C.accepts_iff final k v]
  unfold Circuit.Accepts
  dsimp only
  rw [(C.region final k v).acceptance_iff (C.endpoints final k v)
    (C.scheduled final) Circuit.covers_schedule, success_iff]

/-- Supply the interpretation of one bounded circuit on the input
row. The checked guesses need no extra soundness assumption. -/
def labels (k : ℕ) (input : S → Bool) (v : Addr S N T → Bool)
    (init : v ∘ seed = input) (U : Table B) (word : Bool → List B)
    (move : C.step^[T] input final = true → kind → U.replace (word false) (word true))
    (kill : C.step^[T] input final = true → ¬kind → U.zero (word false)) :
    Channel.Labels (channel C final kind T) (C.region final k v) U where
  word := word
  move h hk := Or.inr (move (C.sound final init ((valid C final k v).mp h)) hk)
  kill h := kill (C.sound final init ((valid C final k v).mp h))

end Compiled


inductive Symbol (A D I : Type)
  | idle (a : A)
  | cursor (d : D) (s : Bool)
  | lock (g : Glyph D I)
  deriving Fintype

/-- A single kind and arity. The read function projects a slot with
its immutable data. The join condition also checks the position fields. -/
structure Setup (A D I : Type) where
  K : Channel D I
  read : Bool → D → A
  join : D → D → Prop

namespace Setup

open Glyph Symbol

variable (Q : Setup A D I)

open scoped Classical in
/-- For zero tests both formal side parameters name slot zero. -/
def side (s : Bool) : Bool := if Q.K.replace then s else false

theorem side_ok (s : Bool) : Q.K.Allowed (Q.side s) := by
  by_cases h : Q.K.replace
  · exact Or.inr h
  · exact Or.inl (by simp [side, h])

@[simp] theorem zero_side : Q.side false = false := by simp [side]

def protocol : Acquire.Protocol (Symbol A D I) A D I where
  plan := Q.K.plan
  order := Q.K.order
  ordered := Q.K.ordered
  covers := Q.K.covers
  read s := Q.read (Q.side s)
  idle := .idle
  left a := .lock (.left a)
  right a := .lock (.right a)
  cursor a s := .cursor a (Q.side s)
  head a s q r := .lock (.head a (Q.side s) q r)
  join := Q.join
  replace := Q.K.replace

theorem embedding (s : Bool) : Q.protocol.embed s = Symbol.lock ∘ Glyph.put (Q.side s) := by
  funext a
  cases a <;> rfl

inductive Op : List (Symbol A D I) → List (Symbol A D I) → Prop
  | start (a : D) (s : Bool) : Q.K.Allowed s → Q.K.plan.first a →
      Op [.idle (Q.read s a)] [.cursor a s]
  | take (a b : D) (s : Bool) : Q.K.Allowed s → Q.join a b →
      Op [.cursor a s, .idle (Q.read s b)] [.lock (.left a), .cursor b s]
  | enter (a : D) (s : Bool) : Q.K.Allowed s → Q.K.plan.last a →
      Op [.cursor a s] [.lock (.head a s (.joint Q.K.order.head?) blank)]
  | check {x y : List (Glyph D I)} : Q.K.Local x y →
      ((x.map erase).map Plan.payload).IsChain Q.join →
      Op (x.map Symbol.lock) (y.map Symbol.lock)

/-- The ambient syntax and window zeros can be added as unary or
binary tests. They do not disable moves incident to register faults. -/
structure Extra (A D I : Type) where
  unary : Symbol A D I → Prop
  pair : Symbol A D I → Symbol A D I → Prop

variable (E : Extra A D I)

def table : Table (Symbol A D I) where
  replace x y := Q.Op x y ∨ Q.Op y x
  zero x := (∃ u, x = u.map Symbol.lock ∧ Q.K.table.zero u) ∨
    (∃ a, x = [a] ∧ E.unary a) ∨ (∃ a b, x = [a, b] ∧ E.pair a b)
  reverse := Or.symm
  size := by
    have size {x y} (e : Q.Op x y) :
        1 ≤ x.length ∧ x.length ≤ 2 ∧ x.length = y.length := by
      cases e with
      | check h _ => simpa using Q.K.table.size h
      | _ => simp
    rintro x y (h | h)
    · exact size h
    · obtain ⟨_, _, _⟩ := size h
      omega
  zero_size := by
    rintro x (⟨u, rfl, h⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩)
    · simpa using Q.K.table.zero_size h
    · simp
    · simp

theorem includes : Q.protocol.Includes (Q.table E) where
  start a s h := Or.inl (.start a (Q.side s) (Q.side_ok s) h)
  take a b s h := Or.inl (.take a b (Q.side s) (Q.side_ok s) h)
  enter a s h := Or.inl (.enter a (Q.side s) (Q.side_ok s) h)
  travel := by
    intro x y he join s
    rw [Q.embedding, ← List.map_map, ← List.map_map]
    exact Or.inl (.check (.control _ (Q.side_ok s) he) (by rwa [strip]))
  fault a q r hf s :=
    Or.inl ⟨[.head a (Q.side s) q r], rfl, Or.inl ⟨a, q, r, rfl, hf⟩⟩
  change := by
    intro kind a hl
    have h := Op.check (Q := Q) (.switch a false kind hl) (.singleton _)
    change Q.K.replace at kind
    simpa [protocol, side, kind, done] using Or.inl (b := Q.Op _ _) h
  kill := by
    intro kind a hl
    exact Or.inl ⟨[done a false], by simp [protocol, done], Or.inr ⟨kind, a, hl, rfl⟩⟩

private theorem lock_inj :
    Function.Injective (List.map (@Symbol.lock A D I)) := by
  rw [List.map_injective_iff]
  exact fun _ _ h => Symbol.lock.inj h

/-- On a completely locked tile only a control rule or the inverse of
the entry rule can apply. In particular a reverse acquisition cannot
consume the checking head. -/
theorem locked_step {x : List (Glyph D I)} {y : List (Symbol A D I)}
    (e : (Q.table E).Step (x.map Symbol.lock) y) :
    (∃ z, y = z.map Symbol.lock ∧ Q.K.table.Step x z) ∨
    (∃ p a s q, x = p ++ [Glyph.head a s (.joint Q.K.order.head?) blank] ++ q ∧
      y = p.map Symbol.lock ++ [Symbol.cursor a s] ++ q.map Symbol.lock ∧ Q.K.plan.last a) := by
  obtain ⟨l, u, v, r, eq, rfl, he⟩ := e
  obtain ⟨x₀, q, rfl, hx, rfl⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨p, w, rfl, rfl, hw⟩ := List.map_eq_append_iff.mp hx
  rcases he with he | he
  · cases he with
    | start | take | enter => cases w <;> simp at hw
    | @check a b h _ =>
      have := lock_inj hw
      subst w
      exact Or.inl ⟨p ++ b ++ q, by simp, p, a, b, q, rfl, rfl, h⟩
  · cases he with
    | start => cases w <;> simp at hw
    | take =>
      obtain ⟨f, u, _, _, h⟩ := List.map_eq_cons_iff.mp hw
      cases u <;> simp at h
    | enter a s _ hl =>
      obtain ⟨g, rfl, hg⟩ := List.map_eq_singleton_iff.mp hw
      have := Symbol.lock.inj hg
      subst g
      exact Or.inr ⟨p, a, s, q, rfl, rfl, hl⟩
    | @check a b h _ =>
      have := lock_inj hw
      subst w
      exact Or.inl ⟨p ++ a ++ q, by simp, p, b, a, q, rfl, rfl, Q.K.table.reverse h⟩

theorem locked_zero {x : List (Glyph D I)} (e : (Q.table E).Exposed (x.map Symbol.lock)) :
    Q.K.table.Exposed x ∨
    (∃ p a q, x = p ++ [a] ++ q ∧ E.unary (.lock a)) ∨
    (∃ p a b q, x = p ++ [a, b] ++ q ∧ E.pair (.lock a) (.lock b)) := by
  obtain ⟨l, u, r, eq, he⟩ := e
  obtain ⟨x₀, q, rfl, hx, rfl⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨p, w, rfl, rfl, hw⟩ := List.map_eq_append_iff.mp hx
  rcases he with ⟨v, rfl, h⟩ | ⟨a, rfl, h⟩ | ⟨a, b, rfl, h⟩
  · have := lock_inj hw
    subst w
    exact Or.inl ⟨p, v, q, rfl, h⟩
  · obtain ⟨a, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hw
    exact Or.inr (Or.inl ⟨p, a, q, rfl, h⟩)
  · obtain ⟨a, l, rfl, rfl, hh⟩ := List.map_eq_cons_iff.mp hw
    obtain ⟨b, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hh
    exact Or.inr (Or.inr ⟨p, a, b, q, rfl, h⟩)

end Setup


namespace Glyph

def Left (p : List (Glyph D I)) := ∀ a ∈ p, ∃ d, a = .left d
def Right (q : List (Glyph D I)) := ∀ a ∈ q, ∃ d, a = .right d

noncomputable def Aligned : List (Glyph D I) → Prop
  | [] => False
  | .left _ :: w => Aligned w
  | .head _ _ _ _ :: w => Right w
  | .right _ :: _ => False

theorem at_head (p : List (Glyph D I)) (a : D) (s : Bool) (t : Phase I) (r : Bits)
    (q : List (Glyph D I)) :
    Aligned (p ++ head a s t r :: q) ↔ Left p ∧ Right q := by
  induction p with
  | nil => simp [Aligned, Left]
  | cons g p ih =>
    cases g with
    | left => simp [Aligned, ih, Left]
    | head =>
      have h : ¬Right (p ++ head a s t r :: q) := by
        intro hr
        obtain ⟨_, eq⟩ := hr (head a s t r) (by simp)
        cases eq
      simp [Aligned, Left, h]
    | right => simp [Aligned, Left]

theorem before_head (p : List (Glyph D I)) (a b : D) (s : Bool) (t : Phase I) (r : Bits)
    (q : List (Glyph D I)) :
    Aligned (p ++ left a :: head b s t r :: q) ↔ Left p ∧ Right q := by
  rw [← List.singleton_append (x := left a), ← List.append_assoc, at_head]
  simp only [Left, List.forall_mem_append]
  simp

theorem preserve {P : Plan D I} {x y : List (Control.Cell D I)}
    (p q : List (Glyph D I)) (s : Bool) (h : P.Local x y) :
    Aligned (p ++ x.map (put s) ++ q) ↔ Aligned (p ++ y.map (put s) ++ q) := by
  cases h <;> simp [put, at_head, before_head, Right]

theorem invariant {K : Channel D I} {x y : List (Glyph D I)} (e : K.table.Step x y) :
    Aligned x ↔ Aligned y := by
  obtain ⟨p, u, v, q, rfl, rfl, he⟩ := e
  change K.Local u v at he
  cases he with
  | control s _ h =>
    rcases h with h | h
    · exact preserve p q s h
    · exact (preserve p q s h).symm
  | switch => simp [done, at_head]

theorem aligned_entry {K : Channel D I} (R : K.plan.Region) (s : Bool) :
    Aligned ((R.entry K.order).map (put s)) := by
  simp [Plan.Region.entry, Plan.Region.atEnd, Plan.focus, put, at_head, Left, Right,
    Function.comp_def]

theorem left_eq {p : List (Glyph D I)} (h : Left p) :
    p = ((p.map erase).map Plan.payload).map left := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨b, rfl⟩ := h a List.mem_cons_self
    exact congrArg (left b :: ·) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

end Glyph


namespace Setup

open Glyph Symbol

variable {Q : Setup A D I} {U : Table B} {R : Q.K.plan.Region} {E : Extra A D I}

theorem exit {a : D} {s t : Bool} {p q : List (Glyph D I)}
    (d : R.Distinct) (hl : Q.K.plan.last a)
    (h : Q.K.Honest R s (p ++ [Glyph.head a t (.joint Q.K.order.head?) blank] ++ q))
    (align : Aligned (p ++ [Glyph.head a t (.joint Q.K.order.head?) blank] ++ q)) :
    p.map Symbol.lock ++ [Symbol.cursor a t] ++ q.map Symbol.lock =
      Q.protocol.partialWord s R.body R.last := by
  have ht : t = s := by
    have mem : t ∈ (p ++ [Glyph.head a t (.joint Q.K.order.head?) blank] ++ q).filterMap tag :=
      List.mem_filterMap.mpr ⟨Glyph.head a t (.joint Q.K.order.head?) blank, by simp, rfl⟩
    rw [h.2.1, List.mem_singleton] at mem
    exact mem
  subst t
  have side : Q.side s = s := by
    rcases h.2.2 with rfl | kind
    · exact Q.zero_side
    · simp [side, kind]
  have hw := h.1.1
  simp only [List.map_append, List.map_cons, erase, Plan.payload,
    List.append_assoc, List.singleton_append] at hw
  have hp := d.last _ _ _ hw hl
  rw [hp, List.append_cancel_left_eq, List.cons.injEq, List.map_eq_nil_iff,
    List.map_eq_nil_iff] at hw
  obtain ⟨ha, rfl⟩ := hw
  subst a
  rw [List.append_assoc, List.singleton_append, at_head] at align
  have hp' := left_eq align.1
  rw [hp] at hp'
  rw [hp']
  simp [Acquire.Protocol.partialWord, protocol, side, Function.comp_def]

/-- Every step from a locked tile either gives another such tile, or
returns to the cursor poised to release the selected side. -/
theorem update (F : Channel.Labels Q.K R U) {x : List (Glyph D I)}
    {y : List (Symbol A D I)} {u : List B}
    (d : R.Distinct) (h : F.Reads x u) (align : Aligned x)
    (e : (Q.table E).Step (x.map Symbol.lock) y) :
    (∃ z v, y = z.map Symbol.lock ∧ Aligned z ∧ (u = v ∨ U.Step u v) ∧ F.Reads z v) ∨
    (∃ s, Q.K.Allowed s ∧ y = Q.protocol.partialWord s R.body R.last ∧ u = F.word s) := by
  rcases Q.locked_step E e with ⟨z, rfl, step⟩ | ⟨p, a, t, q, rfl, rfl, hl⟩
  · obtain ⟨v, eq, hz⟩ := F.update d h step
    exact Or.inl ⟨z, v, rfl, (invariant step).mp align, eq, hz⟩
  · obtain ⟨s, hx, rfl⟩ := h
    exact Or.inr ⟨s, hx.2.2, exit d hl hx align, rfl⟩

theorem guard (F : Channel.Labels Q.K R U) {x : List (Glyph D I)} {u : List B}
    (h : F.Reads x u) (e : (Q.table E).Exposed (x.map Symbol.lock))
    (one : ∀ p a q, x = p ++ [a] ++ q → E.unary (.lock a) → U.Exposed u)
    (two : ∀ p a b q, x = p ++ [a,b] ++ q → E.pair (.lock a) (.lock b) → U.Exposed u) :
    U.Exposed u := by
  rcases Q.locked_zero E e with bad | ⟨p, a, q, eq, ha⟩ | ⟨p, a, b, q, eq, hab⟩
  · exact F.guard h bad
  · exact one p a q eq ha
  · exact two p a b q eq hab

end Setup

end ShortGroups.Readout
