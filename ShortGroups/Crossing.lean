import ShortGroups.Cursor

/-!
A cursor can claim the next idle block by moving over a block boundary.
The inverse move can split an acquired region into a shorter region
and a whole idle block. We maintain a tiling with strictly less than a
whole idle block trailing any cursor, so that a new start in that
suffix is impossible. A checking head never straddles the exterior of
its own region.
-/

noncomputable section

namespace ShortGroups.Crossing

open Readout Readout.Symbol Readout.Glyph Transfer Control Verifier Locality Cursor

variable {A B D I : Type} {L : ℕ} {Q : Setup A D I} {U : Table B}
    {E : Setup.Extra A D I} {V : List A → List B → Prop}
    {x y : List (Symbol A D I)} {p : List D} {a : D} {s : Bool} {q : List A} {u : List B}

/-- Static position and slot checks. A full two-block payload cannot
continue to a third block. A join cannot enter the first position of a
region, even if it is allowed to enter the first cell of its second block. -/
structure Format (L : ℕ) (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop) : Prop where
  pos : 0 < L
  size : ∀ {w u}, V w u → (u.length = 1 ∨ u.length = 2) ∧ w.length = L * u.length
  cut : ∀ {w z u}, V (w ++ z) u → w.length = L → z.length = L →
    ∃ b c, u = [b,c] ∧ V w [b] ∧ V z [c]
  append : ∀ {w z u v}, V w u → V z v → u.length = 1 → v.length = 1 → V (w ++ z) (u ++ v)
  first : ∀ {w a s r u}, V (w ++ Q.read s a :: r) u → Q.K.plan.first a →
    w.length = 0 ∨ w.length = L
  inside : ∀ {d a}, Q.join d a → ¬Q.K.plan.first a
  limit : ∀ {p a s u b}, V ((p ++ [a]).map (Q.read s)) u → u.length = 2 →
    Starts Q p a → (p ++ [a]).IsChain Q.join → ¬Q.join a b
  finish : ∀ {p a s q u}, V (view Q p a s q) u → Q.K.Allowed s →
    Starts Q p a → (p ++ [a]).IsChain Q.join → q.length < L → Q.K.plan.last a →
    q = [] ∧ ∃ c : Closed Q U V, c.region.body = p ∧ c.region.last = a ∧ c.labels.word s = u

inductive Piece (L : ℕ) (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop) :
    List (Symbol A D I) → List B → Prop
  | idle {q u} : V q u → u.length = 1 → Piece L Q U V (plain q) u
  | cursor {p a s q u} : V (view Q p a s q) u → Q.K.Allowed s → Starts Q p a →
      (p ++ [a]).IsChain Q.join → q.length < L → Piece L Q U V (held p a s q) u
  | head (c : Closed Q U V) {x u} : Aligned x → c.labels.Reads x u →
      Piece L Q U V (x.map Symbol.lock) u

theorem Piece.tile (h : Piece L Q U V x u) : Tile Q U V x u := by
  cases h with
  | idle h _ => exact .idle h
  | cursor h o f j _ => exact .cursor h o f j
  | head c a h => exact .head c a h

namespace Format

variable (F : Format L Q U V)

include F

theorem sizes (h : V q u) : 0 < q.length ∧ u.length ≤ 2 := by
  obtain ⟨len, eq⟩ := F.size h
  exact ⟨eq.symm ▸ Nat.mul_pos F.pos (by omega), by omega⟩

theorem normalize (h : Tile Q U V x u) : Tiles (Piece L Q U V) x u := by
  cases h with
  | @idle q u h =>
    obtain ⟨one | two, len⟩ := F.size h
    · exact .one (.idle h one)
    · rw [two, Nat.mul_two] at len
      have hv : V (q.take L ++ q.drop L) u := by simpa
      obtain ⟨a,b,rfl,ha,hb⟩ := F.cut hv (by simp; omega) (by simp; omega)
      have hh := Tiles.cons (Piece.idle (L := L) (Q := Q) (U := U) ha rfl)
        (Tiles.one (.idle hb rfl))
      simpa [plain, ← List.map_append] using hh
  | @cursor p a s q u h o f j =>
    by_cases short : q.length < L
    · exact .one (.cursor h o f j short)
    obtain ⟨sz,len⟩ := F.size h
    simp only [view, List.length_append, List.length_map, List.length_singleton] at len
    rcases sz with one | two
    · rw [one, Nat.mul_one] at len
      omega
    rw [two, Nat.mul_two] at len
    let m := q.length - L
    have read : V (view Q p a s (q.take m) ++ q.drop m) u := by simpa [view] using h
    obtain ⟨b,c,rfl,hb,hc⟩ := F.cut read (by simp [view, m]; omega) (by simp [m]; omega)
    have hh := Tiles.cons (Piece.cursor (L := L) (U := U) hb o f j
      (by simp [m]; omega)) (Tiles.one (.idle hc rfl))
    simpa [held, plain, ← List.map_append] using hh
  | head c ha hz => exact .one (.head c ha hz)

theorem one_step (h : Piece L Q U V x u) (e : (Q.table E).Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tiles (Piece L Q U V) y v := by
  cases h with
  | @idle q u h len =>
    refine ⟨_, Or.inl rfl, F.normalize (idle_local h ?_ e)⟩
    intro w a s r eq hf
    subst q
    have hs := (F.size h).2
    rw [len, Nat.mul_one, List.length_append, List.length_cons] at hs
    exact List.eq_nil_of_length_eq_zero (by have := F.first h hf; omega)
  | @cursor p a s q u h ok first chain short =>
    refine ⟨_, Or.inl rfl, F.normalize (cursor_local h ok first chain ?_ ?_
      (F.finish h ok first chain short) e)⟩
    · intro b t mem hf
      obtain ⟨w,r,rfl⟩ := List.mem_iff_append.mp mem
      unfold view at h
      rw [← List.append_assoc] at h
      have pos := F.first h hf
      obtain ⟨sz,len⟩ := F.size h
      simp only [List.length_append, List.length_map,
        List.length_cons] at len pos short
      rcases sz with one | two
      · rw [one, Nat.mul_one] at len
        omega
      · rw [two, Nat.mul_two] at len
        omega
    · intro hf
      rcases List.eq_nil_or_concat' p with empty | ⟨z,d,rfl⟩
      · exact empty
      · rw [List.append_assoc, List.singleton_append] at chain
        exact (F.inside chain.right_of_append.rel_head hf).elim
  | head c ha hz =>
    obtain ⟨v, step, h⟩ := closed_step c ha hz e
    exact ⟨v, step, F.normalize h⟩

end Format


private theorem no_left {w : List (Symbol A D I)} {a : Symbol A D I}
    (h : Piece L Q U V x u) (eq : x = w ++ [a]) : ∀ d, a ≠ .lock (.left d) := by
  cases h with
  | idle =>
    obtain ⟨_, n, _, _, he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨i, _, rfl⟩ := List.map_eq_singleton_iff.mp he
    simp
  | @cursor p d t q u h ok first chain _ =>
    rcases List.eq_nil_or_concat' q with rfl | ⟨q', b, rfl⟩
    · have ha := same_last eq
      subst a
      simp
    · simp only [held, plain, List.map_append, List.map_singleton, ← List.cons_append,
        ← List.append_assoc] at eq
      have ha := same_last eq
      subst a
      simp
  | @head c x u align h =>
    obtain ⟨m, n, rfl, _, he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨i, rfl, rfl⟩ := List.map_eq_singleton_iff.mp he
    intro d e
    have := Symbol.lock.inj e
    subst i
    exact left_last m d align

private theorem ends_cursor {w : List (Symbol A D I)}
    (h : Piece L Q U V x u) (eq : x = w ++ [Symbol.cursor a s]) :
    ∃ p, w = wing p ∧ V ((p ++ [a]).map (Q.read s)) u ∧ Q.K.Allowed s ∧
      Starts Q p a ∧ (p ++ [a]).IsChain Q.join := by
  cases h with
  | idle | head =>
    obtain ⟨_, n, _, _, he⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨_, _, he⟩ := List.map_eq_singleton_iff.mp he
    cases he
  | @cursor p d t q u h ok first chain _ =>
    obtain ⟨rfl,rfl,rfl,er⟩ := unique (r := []) eq
    have eq' : q = [] := List.map_eq_nil_iff.mp er.symm
    subst q
    exact ⟨p, rfl, by simpa [view] using h, ok, first, chain⟩

private theorem starts_idle {w : List (Symbol A D I)} {a : A}
    (h : Piece L Q U V x u) (eq : x = Symbol.idle a :: w) :
    ∃ q, w = plain q ∧ V (a :: q) u ∧ u.length = 1 := by
  cases h with
  | idle h one =>
    obtain ⟨_, q, rfl, e, rfl⟩ := List.map_eq_cons_iff.mp eq
    have := Symbol.idle.inj e
    subst a
    exact ⟨q, rfl, h, one⟩
  | @cursor p d t q u h ok first chain _ =>
    cases p <;> simp [held, wing] at eq
  | head =>
    obtain ⟨_, _, _, e, _⟩ := List.map_eq_cons_iff.mp eq
    cases e

private theorem boundary {a b : Symbol A D I}
    (hl : ∀ d, a ≠ .lock (.left d)) (hr : ∀ d, b ≠ .lock (.right d))
    (h : (Q.table E).replace [a,b] x) :
    ∃ d c t, a = .cursor d t ∧ b = .idle (Q.read t c) ∧ Q.join d c ∧
      x = [.lock (.left d), .cursor c t] := by
  have locked {u v} (h : Q.K.Local u v) :
      u.map Symbol.lock ≠ [a,b] ∧ v.map Symbol.lock ≠ [a,b] := by
    cases h with
    | switch => simp
    | control t _ move =>
      rcases move with move | move <;> cases move <;> simp [put] <;> constructor <;>
        intro ha hb <;> subst a b <;> first | exact hl _ rfl | exact hr _ rfl
  rcases h with h | h
  · generalize eq : [a,b] = w at h
    cases h with
    | start | enter => simp at eq
    | check h _ => exact ((locked h).1 eq.symm).elim
    | take d c t allowed join =>
      simp only [List.cons.injEq, and_true] at eq
      exact ⟨d,c,t,eq.1,eq.2,join,rfl⟩
  · generalize eq : [a,b] = w at h
    cases h with
    | start | enter => simp at eq
    | check h _ => exact ((locked h).2 eq.symm).elim
    | take d c t allowed join => exact (hl d (List.cons.inj eq).1).elim

namespace Format

variable (F : Format L Q U V)

include F

/-- An operation over a boundary is necessarily a forward take. Its
source tiles have exactly one block each. -/
theorem merge {p q : List (Symbol A D I)} {a b : Symbol A D I} {v : List B}
    (h : Piece L Q U V (p ++ [a]) u) (k : Piece L Q U V (b :: q) v)
    (e : (Q.table E).replace [a,b] x) : Piece L Q U V (p ++ x ++ q) (u ++ v) := by
  obtain ⟨d,c,t,rfl,rfl,join,rfl⟩ := boundary (no_left h rfl) (Cursor.first k.tile rfl) e
  obtain ⟨w, rfl, left, ok, first, chain⟩ := ends_cursor h rfl
  obtain ⟨z, rfl, right, one⟩ := starts_idle k rfl
  have left_one : u.length = 1 := by
    rcases (F.size left).1 with ht | ht
    · exact ht
    · exact (F.limit left ht first chain join).elim
  have data : V (view Q (w ++ [d]) c t z) (u ++ v) := by
    simpa [view] using F.append left right left_one one
  have first' : Starts Q (w ++ [d]) c := by
    unfold Starts at *
    cases w <;> simpa using first
  have chain' : (w ++ [d] ++ [c]).IsChain Q.join :=
    chain.append (.singleton _) (by simpa)
  have short : z.length < L := by
    have len := (F.size right).2
    rw [one, Nat.mul_one, List.length_cons] at len
    omega
  simpa [held, wing] using (Piece.cursor (U := U) data ok first' chain' short)

end Format


namespace Format

variable (F : Format L Q U V)

include F

theorem dimension (h : Piece L Q U V x u) :
    1 ≤ u.length ∧ u.length ≤ 2 ∧ x.length = L * u.length := by
  cases h with
  | idle h one => simp [plain, (F.size h).2, one]
  | cursor h _ _ _ _ =>
    obtain ⟨len, eq⟩ := F.size h
    simp [view, held, wing, plain] at eq ⊢
    omega
  | @head c x u align h =>
    obtain ⟨t, hx, rfl⟩ := h
    have e := congrArg List.length hx.1.1
    obtain ⟨len, eq⟩ := F.size (c.read t hx.2.2)
    simp only [List.length_map] at e eq ⊢
    exact ⟨by omega, by omega, e.trans eq⟩

private theorem next {b : Symbol A D I} {q : List (Symbol A D I)}
    (h : Tiles (Piece L Q U V) (b :: q) u) :
    ∃ r z v w, q = r ++ z ∧ u = v ++ w ∧ Piece L Q U V (b :: r) v ∧
      Tiles (Piece L Q U V) z w := by
  generalize he : b :: q = t at h
  cases h with
  | nil => cases he
  | @cons x y v w hx hy =>
    cases x with
    | nil => have := (Cursor.size F.sizes hx.tile).1; simp at this
    | cons a r =>
      rw [List.cons_append, List.cons.injEq] at he
      exact ⟨r, y, v, w, he.2, rfl, he.1.symm ▸ hx, hy⟩

theorem update (h : Tiles (Piece L Q U V) x u) (e : (Q.table E).Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tiles (Piece L Q U V) y v := by
  induction h generalizing y with
  | nil =>
    obtain ⟨p, z, w, q, eq, _, move⟩ := e
    have := ((Q.table E).size move).1
    rw [List.nil_eq_append_iff, List.append_eq_nil_iff] at eq
    simp [eq.1.2] at this
  | @cons x t u v a rest ih =>
    obtain ⟨p, z, w, q, eq, rfl, move⟩ := e
    rcases Cursor.split eq ((Q.table E).size move).2.1 with
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨b, c, rfl, rfl, rfl⟩
    · obtain ⟨u', step, after⟩ := F.one_step a
        (show (Q.table E).Step _ (p ++ w ++ n) from ⟨p, z, w, n, rfl, rfl, move⟩)
      refine ⟨u' ++ v, step.imp (by simp) (fun e => ?_), by simpa using after.append rest⟩
      simpa using e.context [] v
    · obtain ⟨v', step, after⟩ := ih
        (show (Q.table E).Step _ (n ++ w ++ q) from ⟨n, z, w, q, rfl, rfl, move⟩)
      refine ⟨u ++ v', step.imp (by simp) (fun e => ?_), by simpa using Tiles.cons a after⟩
      simpa using e.context u []
    · obtain ⟨r, l, i, j, rfl, rfl, t, more⟩ := F.next rest
      exact ⟨_, Or.inl rfl, by simpa using Tiles.cons (F.merge a t move) more⟩

/-- Only the added pairs need checking at exterior edges. All
semantic zeros of the controller are unary. -/
theorem guard (safe : Safe Q U V E)
    (pair : ∀ {p a b q u v}, Piece L Q U V (p ++ [a]) u → Piece L Q U V (b :: q) v →
      ¬E.pair a b)
    (h : Tiles (Piece L Q U V) x u) (e : (Q.table E).Exposed x) : U.Exposed u := by
  induction h with
  | nil => exact ((Q.table E).empty.unexposed e).elim
  | @cons x t u v a rest ih =>
    obtain ⟨p, z, q, eq, bad⟩ := e
    rcases Cursor.split eq ((Q.table E).zero_size bad).2 with
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨b, c, rfl, rfl, rfl⟩
    · have h := Cursor.guard safe a.tile ⟨p, z, n, rfl, bad⟩
      simpa using h.context [] v
    · have h := ih ⟨n, z, q, rfl, bad⟩
      simpa using h.context u []
    · obtain ⟨r, l, i, j, rfl, rfl, t, more⟩ := F.next rest
      rcases bad with ⟨w, hw, bad⟩ | ⟨_, eq, _⟩ | ⟨_, _, eq, bad⟩
      · have h := congrArg List.length hw
        rcases bad with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq⟩
        · have := congrArg List.length eq
          simp at h this
          omega
        · simp [eq] at h
      · simp at eq
      · simp only [List.cons.injEq, and_true] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact (pair a t bad).elim

def reading (safe : Safe Q U V E)
    (pair : ∀ {p a b q u v}, Piece L Q U V (p ++ [a]) u → Piece L Q U V (b :: q) v →
      ¬E.pair a b) :
    Reading (Q.table E) U (single Q V) (fun _ => True) (Piece L Q U V) where
  size t := Cursor.size F.sizes t.tile
  factor _ := trivial
  seed := by
    rintro x b ⟨q, rfl, h⟩ _
    exact Piece.idle h rfl
  update h _ e := F.update h e
  guard h _ e := F.guard safe pair h e

def standard :
    Reading (Q.table (basic A D I)) U (single Q V) (fun _ => True) (Piece L Q U V) :=
  F.reading (fun _ => ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim⟩)
    (fun _ _ => id)

end Format

end ShortGroups.Crossing
