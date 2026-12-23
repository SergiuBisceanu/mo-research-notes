import ShortGroups.Readout
import ShortGroups.Locality

/-!
Single-step readout in the presence of a cursor. Idle data can have
many lifts to frozen cells. No injectivity of either slot projection
is assumed. A fixed mode cannot start inside its own tile. Operations
crossing from one tile to another require a separate boundary argument.
-/

noncomputable section

namespace ShortGroups.Cursor

open Readout Readout.Symbol Readout.Glyph Transfer Control Verifier Locality

variable {A B D I : Type} {Q : Setup A D I} {U : Table B}
    {E : Setup.Extra A D I} {V : List A → List B → Prop}

def plain (q : List A) : List (Symbol A D I) := q.map Symbol.idle

def wing (p : List D) : List (Symbol A D I) := p.map (fun d => .lock (.left d))

def held (p : List D) (a : D) (s : Bool) (q : List A) : List (Symbol A D I) :=
  wing p ++ .cursor a s :: plain q

/-- The selected data form the entire idle reading, even while the
last part of the tile is unclaimed. -/
def view (Q : Setup A D I) (p : List D) (a : D) (s : Bool) (q : List A) : List A :=
  (p ++ [a]).map (Q.read s) ++ q

def Starts (Q : Setup A D I) (p : List D) (a : D) :=
  ∀ d ∈ (p ++ [a]).head?, Q.K.plan.first d

structure Closed (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop) where
  region : Q.K.plan.Region
  labels : Channel.Labels Q.K region U
  distinct : region.Distinct
  joined : (region.body ++ [region.last]).IsChain Q.join
  read : ∀ s, Q.K.Allowed s →
    V ((region.body ++ [region.last]).map (Q.read s)) (labels.word s)

/-- Static checks for the idle data and, at the end of acquisition,
the completed payload. -/
structure Format (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop) : Prop where
  first : ∀ {p a s q u}, V (p ++ Q.read s a :: q) u → Q.K.plan.first a → p = []
  finish : ∀ {p a s q u}, V (view Q p a s q) u → Q.K.Allowed s →
    Starts Q p a → (p ++ [a]).IsChain Q.join → Q.K.plan.last a →
    q = [] ∧ ∃ c : Closed Q U V, c.region.body = p ∧ c.region.last = a ∧ c.labels.word s = u

inductive Tile (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop) :
    List (Symbol A D I) → List B → Prop
  | idle {q u} : V q u → Tile Q U V (plain q) u
  | cursor {p a s q u} : V (view Q p a s q) u → Q.K.Allowed s → Starts Q p a →
      (p ++ [a]).IsChain Q.join → Tile Q U V (held p a s q) u
  | head (c : Closed Q U V) {x u} : Aligned x → c.labels.Reads x u →
      Tile Q U V (x.map Symbol.lock) u

variable {p : List D} {a : D} {s : Bool} {q : List A} {u : List B}

theorem unique {l r : List (Symbol A D I)} {b : D} {t : Bool}
    (eq : held p a s q = l ++ Symbol.cursor b t :: r) :
    l = wing p ∧ b = a ∧ t = s ∧ r = plain q := by
  unfold held at eq
  rcases List.append_eq_append_iff.mp eq with ⟨z, rfl, ez⟩ | ⟨z, ew, ez⟩
  · cases z with
    | nil => simp_all
    | cons c z =>
      rw [List.cons_append, List.cons.injEq] at ez
      have hm : Symbol.cursor b t ∈ plain (I := I) q := by rw [ez.2]; simp
      simp [plain] at hm
  · have hm : Symbol.cursor b t ∈ wing (I := I) (A := A) p ∨ z = [] := by
      cases z with
      | nil => exact Or.inr rfl
      | cons c z =>
        rw [List.cons_append, List.cons.injEq] at ez
        rw [ew, ← ez.1]
        exact Or.inl (by simp)
    rcases hm with hm | rfl
    · simp [wing] at hm
    · simp_all

theorem idle_mem {b : A} (h : Symbol.idle b ∈ held (I := I) p a s q) : b ∈ q := by
  simpa [held, wing, plain] using h

theorem no_head {b : D} {t : Bool} {i : Phase I} {r : Bits} :
    Symbol.lock (.head b t i r) ∉ held p a s q := by
  simp [held, wing, plain]

theorem inactive {x : List (Glyph D I)} {y : List (Glyph D I)} (op : Q.K.Local x y) :
    ∃ b t i r, Glyph.head b t i r ∈ x ∧ ∃ a s j v, Glyph.head a s j v ∈ y := by
  cases op with
  | switch a s _ _ =>
    exact ⟨a, s, _, _, List.mem_cons_self, a, !s, _, _, List.mem_cons_self⟩
  | control t _ move =>
    have h {w z} (e : Q.K.plan.Local w z) :
        (∃ b i r, Glyph.head b t i r ∈ w.map (put t)) ∧
        (∃ b i r, Glyph.head b t i r ∈ z.map (put t)) := by
      cases e <;> simp [put]
    rcases move with move | move
    · obtain ⟨⟨b,i,r,m⟩,a,j,v,n⟩ := h move
      exact ⟨b,t,i,r,m,a,t,j,v,n⟩
    · obtain ⟨⟨a,j,v,n⟩,b,i,r,m⟩ := h move
      exact ⟨b,t,i,r,m,a,t,j,v,n⟩

theorem idle_local (hz : V q u)
    (front : ∀ {p a s r}, q = p ++ Q.read s a :: r → Q.K.plan.first a → p = [])
    {y : List (Symbol A D I)}
    (e : (Q.table E).Step (plain q) y) : Tile Q U V y u := by
  obtain ⟨l, x, z, r, eq, rfl, h⟩ := e
  obtain ⟨x₀, n, rfl, hx, rfl⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨m, w, rfl, rfl, hw⟩ := List.map_eq_append_iff.mp hx
  rcases h with h | h
  · cases h with
    | start a s ok hf =>
      obtain ⟨c, rfl, hc⟩ := List.map_eq_singleton_iff.mp hw
      have := Symbol.idle.inj hc
      subst c
      rw [List.append_assoc, List.singleton_append] at hz
      have hm := front (p := m) (a := a) (s := s) (r := n) (by simp) hf
      subst m
      exact Tile.cursor (p := []) (q := n) (by exact hz) ok
        (fun d hd => by obtain rfl : a = d := Option.some.inj hd; exact hf) (.singleton _)
    | take | enter => cases w <;> simp at hw
    | check op _ =>
      obtain ⟨a, s, t, r, hm, _⟩ := inactive op
      have h : Symbol.lock (.head a s t r) ∈ w.map (@Symbol.idle A D I) := by
        rw [hw]
        simp [hm]
      simp at h
  · cases h with
    | start | take | enter => cases w <;> simp at hw
    | check op _ =>
      obtain ⟨_, _, _, _, _, a, s, t, r, hm⟩ := inactive op
      have h : Symbol.lock (.head a s t r) ∈ w.map (@Symbol.idle A D I) := by
        rw [hw]
        simp [hm]
      simp at h

theorem cursor_local (hz : V (view Q p a s q) u) (ok : Q.K.Allowed s) (hf : Starts Q p a)
    (chain : (p ++ [a]).IsChain Q.join)
    (inside : ∀ {b t}, Q.read t b ∈ q → ¬Q.K.plan.first b)
    (back : Q.K.plan.first a → p = [])
    (finish : Q.K.plan.last a → q = [] ∧
      ∃ c : Closed Q U V, c.region.body = p ∧ c.region.last = a ∧ c.labels.word s = u)
    {y : List (Symbol A D I)}
    (e : (Q.table E).Step (held p a s q) y) : Tile Q U V y u := by
  obtain ⟨l, x, z, r, eq, rfl, h⟩ := e
  rcases h with h | h
  · cases h with
    | start b t _ first =>
      have mem : Q.read t b ∈ q := idle_mem (I := I) (p := p) (a := a) (s := s)
        (by rw [eq]; simp)
      exact (inside mem first).elim

    | take b c t _ join =>
      rw [List.append_assoc, List.cons_append, List.singleton_append] at eq
      obtain ⟨rfl, rfl, rfl, er⟩ := unique eq
      obtain ⟨v, n, rfl, hc, rfl⟩ := List.map_eq_cons_iff.mp er.symm
      have := Symbol.idle.inj hc
      subst v
      have start : Starts Q (p ++ [b]) c := by
        unfold Starts at *
        cases p <;> simpa using hf
      have joined : (p ++ [b] ++ [c]).IsChain Q.join :=
        chain.append (.singleton _) (by simpa)
      have read : V (view Q (p ++ [b]) c t n) u := by simpa [view] using hz
      simpa [held, wing, plain] using
        (Tile.cursor (U := U) (p := p ++ [b]) read ok start joined)
    | enter b t _ last =>
      rw [List.append_assoc, List.singleton_append] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := unique eq
      obtain ⟨rfl, c, hp, ha, hu⟩ := finish last
      subst p b u
      have he := Tile.head c (aligned_entry (K := Q.K) c.region t)
        (u := c.labels.word t) ⟨t, Q.K.enter c.region t ok, rfl⟩
      simpa [Plan.Region.entry, Plan.Region.atEnd, Plan.focus, put, plain, wing,
        Function.comp_def] using he
    | check op _ =>
      obtain ⟨b, t, i, v, hm, _⟩ := inactive op
      exact (no_head (p := p) (q := q) (a := a) (s := s) (b := b) (t := t) (i := i)
        (r := v) (by rw [eq]; simp [hm])).elim
  · cases h with
    | start b t _ first =>
      rw [List.append_assoc, List.singleton_append] at eq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := unique eq
      have em := back first
      subst p
      simpa [view, wing, plain] using (Tile.idle (Q := Q) (U := U) hz)
    | take b c t _ _ =>
      rw [List.append_assoc, List.cons_append, List.singleton_append,
        ← List.singleton_append (x := Symbol.lock (.left b)), ← List.append_assoc] at eq
      obtain ⟨el, rfl, rfl, rfl⟩ := unique eq
      obtain ⟨m, w, rfl, rfl, hw⟩ := List.map_eq_append_iff.mp el.symm
      obtain ⟨v, rfl, hc⟩ := List.map_eq_singleton_iff.mp hw
      have := Glyph.left.inj (Symbol.lock.inj hc)
      subst v
      have start : Starts Q m b := by
        unfold Starts at *
        cases m <;> simpa using hf
      have read : V (view Q m b t (Q.read t c :: q)) u := by simpa [view] using hz
      simpa [held, wing, plain] using
        (Tile.cursor (U := U) read ok start chain.left_of_append)
    | enter b t _ _ =>
      exact (no_head (p := p) (q := q) (a := a) (s := s) (b := b) (t := t)
        (i := .joint Q.K.order.head?) (r := blank) (by rw [eq]; simp)).elim
    | check op _ =>
      obtain ⟨_, _, _, _, _, b, t, i, v, hm⟩ := inactive op
      exact (no_head (p := p) (q := q) (a := a) (s := s) (b := b) (t := t) (i := i)
        (r := v) (by rw [eq]; simp [hm])).elim

namespace Format

variable (F : Format Q U V)

include F

theorem plain_step (hz : V q u) {y : List (Symbol A D I)}
    (e : (Q.table E).Step (plain q) y) : Tile Q U V y u :=
  idle_local hz (fun eq first => F.first (eq ▸ hz) first) e

theorem cursor_step (hz : V (view Q p a s q) u) (ok : Q.K.Allowed s) (hf : Starts Q p a)
    (chain : (p ++ [a]).IsChain Q.join) {y : List (Symbol A D I)}
    (e : (Q.table E).Step (held p a s q) y) : Tile Q U V y u := by
  apply cursor_local hz ok hf chain _ _ (F.finish hz ok hf chain) e
  · intro b t mem first
    obtain ⟨m, n, rfl⟩ := List.mem_iff_append.mp mem
    unfold view at hz
    rw [← List.append_assoc] at hz
    have bad := F.first hz first
    simp at bad
  · intro first
    exact List.map_eq_nil_iff.mp (F.first (p := p.map (Q.read s)) (s := s) (q := q)
      (u := u) (by simpa [view] using hz) first)

end Format

theorem closed_step (c : Closed Q U V) {x : List (Glyph D I)} {y : List (Symbol A D I)}
    (align : Aligned x) (h : c.labels.Reads x u) (e : (Q.table E).Step (x.map Symbol.lock) y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tile Q U V y v := by
  rcases Setup.update c.labels c.distinct h align e with
    ⟨z, v, rfl, ha, step, hz⟩ | ⟨s, ok, rfl, rfl⟩
  · exact ⟨v, step, Tile.head c ha hz⟩
  · have hs : Q.side s = s := by
      rcases ok with rfl | kind
      · exact Q.zero_side
      · simp [Setup.side, kind]
    have first : Starts Q c.region.body c.region.last := by
      simpa [Starts, Plan.Region.body] using c.region.start
    have read : V (view Q c.region.body c.region.last s []) (c.labels.word s) := by
      simpa [view] using c.read s ok
    refine ⟨_, Or.inl rfl, ?_⟩
    simpa [held, wing, plain, Acquire.Protocol.partialWord, Setup.protocol, hs] using
      (Tile.cursor (U := U) read ok first c.joined)

variable {x y : List (Symbol A D I)}

theorem update (F : Format Q U V) (tile : Tile Q U V x u) (e : (Q.table E).Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tile Q U V y v := by
  cases tile with
  | idle h => exact ⟨_, Or.inl rfl, F.plain_step h e⟩
  | cursor h ok hf chain => exact ⟨_, Or.inl rfl, F.cursor_step h ok hf chain e⟩
  | head c ha hz => exact closed_step c ha hz e

theorem size (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2)
    (tile : Tile Q U V x u) : 0 < x.length ∧ u.length ≤ 2 := by
  cases tile with
  | idle h => simpa [plain] using length h
  | cursor h _ _ _ => exact ⟨by simp [held], (length h).2⟩
  | @head c x u align h =>
    obtain ⟨t, hx, rfl⟩ := h
    have e := congrArg List.length hx.1.1
    simp only [List.length_map] at e
    simpa [e] using length (c.read t hx.2.2)

/-- The extra zeros are the local format and immutable-window checks.
Register faults and successful semantic zeros are treated separately. -/
def Safe (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop)
    (E : Setup.Extra A D I) : Prop :=
  ∀ {x u}, Tile Q U V x u →
    (∀ p a q, x = p ++ [a] ++ q → E.unary a → U.Exposed u) ∧
    (∀ p a b q, x = p ++ [a,b] ++ q → E.pair a b → U.Exposed u)

theorem fault_has_head {w : List (Glyph D I)} (h : Q.K.table.zero w) :
    ∃ d t i r, Glyph.head d t i r ∈ w := by
  rcases h with ⟨a, i, r, eq, _⟩ | ⟨_, a, _, rfl⟩
  · obtain ⟨b, rfl, he⟩ := List.map_eq_singleton_iff.mp eq
    cases b <;> simp [erase] at he ⊢
  · exact ⟨_, _, _, _, List.mem_cons_self⟩

theorem guard (safe : Safe Q U V E) (tile : Tile Q U V x u) (e : (Q.table E).Exposed x) :
    U.Exposed u := by
  obtain ⟨one, two⟩ := safe tile
  cases tile with
  | head c ha h =>
    apply Setup.guard c.labels h e
    · intro p a q eq hz
      exact one (p.map Symbol.lock) (.lock a) (q.map Symbol.lock) (by simp [eq]) hz
    · intro p a b q eq hz
      exact two (p.map Symbol.lock) (.lock a) (.lock b) (q.map Symbol.lock) (by simp [eq]) hz
  | idle h | cursor h _ _ _ =>
    obtain ⟨l, w, r, eq, ⟨g, rfl, bad⟩ | ⟨a, rfl, bad⟩ | ⟨a, b, rfl, bad⟩⟩ := e
    · obtain ⟨d, t, i, v, hm⟩ := fault_has_head (Q := Q) bad
      have hh := List.mem_append_left r (List.mem_append_right l
        (show Symbol.lock (.head d t i v) ∈ g.map (@Symbol.lock A D I) by simp [hm]))
      rw [← eq] at hh
      simp [held, wing, plain] at hh
    · exact one l a r eq bad
    · exact two l a b r eq bad

theorem split {X : Type} {x y p z q : List X} (eq : x ++ y = p ++ z ++ q)
    (len : z.length ≤ 2) :
    (∃ n, x = p ++ z ++ n ∧ q = n ++ y) ∨
    (∃ n, p = x ++ n ∧ y = n ++ z ++ q) ∨
    (∃ a b, x = p ++ [a] ∧ z = [a,b] ∧ y = b :: q) := by
  rw [List.append_assoc] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨m, rfl, ey⟩ | ⟨m, rfl, ez⟩
  · exact Or.inr (Or.inl ⟨m, rfl, by simpa⟩)
  rcases List.append_eq_append_iff.mp ez with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · exact Or.inl ⟨n, by simp, rfl⟩
  · cases m with
    | nil => exact Or.inr (Or.inl ⟨[], by simp, by simp⟩)
    | cons a m =>
      cases n with
      | nil => exact Or.inl ⟨[], by simp, by simp⟩
      | cons b n =>
        simp only [List.length_append, List.length_cons] at len
        obtain rfl := List.eq_nil_of_length_eq_zero (show m.length = 0 by omega)
        obtain rfl := List.eq_nil_of_length_eq_zero (show n.length = 0 by omega)
        exact Or.inr (Or.inr ⟨a, b, rfl, rfl, rfl⟩)

/-- The fixed-mode tiling used below has free exterior edges. In a
multi-mode model a two-block claim may instead combine adjacent tiles. -/
def Separate (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop)
    (E : Setup.Extra A D I) : Prop :=
  ∀ {p a b q u v}, Tile Q U V (p ++ [a]) u → Tile Q U V (b :: q) v →
    (∀ z, ¬(Q.table E).replace [a,b] z) ∧ ¬(Q.table E).zero [a,b]

theorem edge (sep : Separate Q U V E)
    (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2)
    {p a b q v} (h : Tile Q U V (p ++ [a]) u) (k : Tiles (Tile Q U V) (b :: q) v) :
    (∀ z, ¬(Q.table E).replace [a,b] z) ∧ ¬(Q.table E).zero [a,b] := by
  generalize he : b :: q = t at k
  cases k with
  | nil => cases he
  | @cons x y w z hx hy =>
    cases x with
    | nil => have := (size length hx).1; simp at this
    | cons a x =>
      rw [List.cons_append, List.cons.injEq] at he
      rw [he.1]
      exact sep h hx

theorem update_tiles (F : Format Q U V) (sep : Separate Q U V E)
    (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2)
    (h : Tiles (Tile Q U V) x u) (e : (Q.table E).Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tiles (Tile Q U V) y v := by
  induction h generalizing y with
  | nil =>
    obtain ⟨p, z, w, q, eq, _, move⟩ := e
    have := ((Q.table E).size move).1
    rw [List.nil_eq_append_iff, List.append_eq_nil_iff] at eq
    simp [eq.1.2] at this
  | @cons x t u v a rest ih =>
    obtain ⟨p, z, w, q, eq, rfl, move⟩ := e
    rcases split eq ((Q.table E).size move).2.1 with
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨b, c, rfl, rfl, rfl⟩
    · obtain ⟨u', step, after⟩ := update F a
        (show (Q.table E).Step _ (p ++ w ++ n) from ⟨p, z, w, n, rfl, rfl, move⟩)
      refine ⟨u' ++ v, step.imp (by simp) (fun e => ?_), by simpa using Tiles.cons after rest⟩
      simpa using e.context [] v
    · obtain ⟨v', step, after⟩ := ih
        (show (Q.table E).Step _ (n ++ w ++ q) from ⟨n, z, w, q, rfl, rfl, move⟩)
      refine ⟨u ++ v', step.imp (by simp) (fun e => ?_), by simpa using Tiles.cons a after⟩
      simpa using e.context u []
    · exact ((edge sep length a rest).1 _ move).elim

theorem guard_tiles (safe : Safe Q U V E) (sep : Separate Q U V E)
    (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2)
    (h : Tiles (Tile Q U V) x u) (e : (Q.table E).Exposed x) : U.Exposed u := by
  induction h with
  | nil => exact ((Q.table E).empty.unexposed e).elim
  | @cons x t u v a rest ih =>
    obtain ⟨p, z, q, eq, bad⟩ := e
    rcases split eq ((Q.table E).zero_size bad).2 with
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨b, c, rfl, rfl, rfl⟩
    · have h := guard safe a ⟨p, z, n, rfl, bad⟩
      simpa using h.context [] v
    · have h := ih ⟨n, z, q, rfl, bad⟩
      simpa using h.context u []
    · exact ((edge sep length a rest).2 bad).elim

def single (_Q : Setup A D I) (V : List A → List B → Prop)
    (x : List (Symbol A D I)) (b : B) : Prop :=
  ∃ q, x = plain q ∧ V q [b]

/-- A full reading with unrestricted slot guesses for one fixed mode
with no cross-tile moves. Only local syntax, the static interpretation
of the completed payload, and free-edge checks are assumed. -/
def reading (F : Format Q U V) (sep : Separate Q U V E) (safe : Safe Q U V E)
    (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2) :
    Reading (Q.table E) U (single Q V) (fun _ => True) (Tile Q U V) where
  size t := size length t
  factor _ := trivial
  seed := by
    rintro x b ⟨q, rfl, h⟩ _
    exact Tile.idle h
  update h _ e := update_tiles F sep length h e
  guard h _ e := guard_tiles safe sep length h e

/-- A complete cursor at the far end of this fixed-mode tile cannot
reach over the edge to claim another position. -/
def Stops (Q : Setup A D I) (V : List A → List B → Prop) : Prop :=
  ∀ {p a s u}, V ((p ++ [a]).map (Q.read s)) u → Starts Q p a →
    (p ++ [a]).IsChain Q.join → ∀ b, ¬Q.join a b

theorem left_last (w : List (Glyph D I)) (a : D) : ¬Aligned (w ++ [.left a]) := by
  induction w with
  | nil => simp [Aligned]
  | cons b w ih =>
    cases b with
    | left => exact ih
    | right => exact id
    | head =>
      intro h
      obtain ⟨_,e⟩ := h (Glyph.left a) (by simp)
      cases e

theorem same_last {X : Type} {p q : List X} {a b : X} (e : p ++ [a] = q ++ [b]) :
    b = a := by
  have h := congrArg List.reverse e
  simpa using (List.cons.inj (show a :: p.reverse = b :: q.reverse by simpa using h)).1.symm

private theorem last (stop : Stops Q V) (tile : Tile Q U V x u)
    {w : List (Symbol A D I)} {a : Symbol A D I} (eq : x = w ++ [a]) :
    (∀ d, a ≠ .lock (.left d)) ∧ (∀ d t, a = .cursor d t → ∀ b, ¬Q.join d b) := by
  cases tile with
  | @idle q u h =>
    obtain ⟨_, n, _, _, he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨i, _, rfl⟩ := List.map_eq_singleton_iff.mp he
    simp
  | @cursor p d t q u h ok first chain =>
    rcases List.eq_nil_or_concat' q with rfl | ⟨q', b, rfl⟩
    · have ha := same_last eq
      subst a
      refine ⟨by simp, ?_⟩
      intro c v he
      obtain ⟨rfl, rfl⟩ := Symbol.cursor.inj he
      exact stop (u := u) (s := t) (by simpa [view] using h) first chain
    · simp only [held, plain, List.map_append, List.map_singleton, ← List.cons_append,
        ← List.append_assoc] at eq
      have ha := same_last eq
      subst a
      simp
  | @head c x u align h =>
    obtain ⟨m, n, rfl, _, he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.mp he
    refine ⟨?_, by simp⟩
    intro d e
    have := Symbol.lock.inj e
    subst i
    exact left_last m d align

theorem first (tile : Tile Q U V x u) {w : List (Symbol A D I)}
    {a : Symbol A D I} (eq : x = a :: w) : ∀ d, a ≠ .lock (.right d) := by
  cases tile with
  | idle =>
    obtain ⟨_, _, _, rfl, _⟩ := List.map_eq_cons_iff.mp eq
    simp
  | @cursor p d t q u h ok hf chain =>
    cases p <;> simp [held, wing] at eq <;> rw [← eq.1] <;> simp
  | @head c x u align h =>
    obtain ⟨i, m, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp eq
    intro d e
    have := Symbol.lock.inj e
    subst i
    exact align

private def Contact (Q : Setup A D I) (a b : Symbol A D I) :=
  (∃ d, a = .lock (.left d)) ∨ (∃ d, b = .lock (.right d)) ∨
  (∃ d t e, a = .cursor d t ∧ Q.join d e)

private theorem touch {a b : Symbol A D I} (h : Q.Op x y) :
    (x = [a,b] → Contact Q a b) ∧ (y = [a,b] → Contact Q a b) := by
  cases h with
  | start | enter => simp
  | take d e t _ joined =>
    constructor
    · intro he
      obtain ⟨rfl, _⟩ := List.cons.inj he
      exact Or.inr (Or.inr ⟨d,t,e,rfl,joined⟩)
    · intro he
      obtain ⟨rfl, _⟩ := List.cons.inj he
      exact Or.inl ⟨d, rfl⟩
  | check h _ =>
    cases h with
    | switch => simp
    | control t _ move =>
      rcases move with move | move <;> cases move <;> simp [Contact, put] <;>
        constructor <;> rintro rfl rfl <;> simp

theorem separate (stop : Stops Q V)
    (pair : ∀ {p a b q u v}, Tile Q U V (p ++ [a]) u → Tile Q U V (b :: q) v → ¬E.pair a b) :
    Separate Q U V E := by
  intro p a b q u v ha hb
  obtain ⟨hl, hc⟩ := last stop ha rfl
  have hr := first hb rfl
  have clear : ¬Contact Q a b := by
    rintro (⟨d,h⟩ | ⟨d,h⟩ | ⟨d,t,e,h,join⟩)
    · exact hl d h
    · exact hr d h
    · exact hc d t h e join
  constructor
  · rintro z (h | h)
    · exact clear ((touch h).1 rfl)
    · exact clear ((touch h).2 rfl)
  · rintro (⟨w, hw, bad⟩ | ⟨c, eq, _⟩ | ⟨c, d, eq, bad⟩)
    · have h := congrArg List.length hw
      rcases bad with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq⟩
      · have := congrArg List.length eq
        simp at h this
        omega
      · simp [eq] at h
    · simp at eq
    · simp only [List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact pair ha hb bad

/-- No additional syntax or window zeros. The register checks and
the successful semantic zeros remain in the physical table. -/
def basic (A D I : Type) : Setup.Extra A D I := ⟨fun _ => False, fun _ _ => False⟩

def isolated (F : Format Q U V) (stop : Stops Q V)
    (length : ∀ {q u}, V q u → 0 < q.length ∧ u.length ≤ 2) :
    Reading (Q.table (basic A D I)) U (single Q V) (fun _ => True) (Tile Q U V) :=
  reading F (separate stop (fun _ _ => id))
    (fun _ => ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩) length

end ShortGroups.Cursor
