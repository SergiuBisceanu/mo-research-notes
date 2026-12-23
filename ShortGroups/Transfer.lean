import ShortGroups.Assembly
import ShortGroups.Paths

/-!
Length-preserving local rules and transfer between consecutive levels.
The alphabet, the elementary table and the local specifications of a block
are parameters. The arguments here deal with arbitrary contexts, arbitrary
finite paths of replacements, and arbitrary incomplete blocks at the ends.
-/

noncomputable section

namespace ShortGroups.Transfer

open Relation

/-- All orientations are included in the replacement table. -/
structure Table (A : Type) where
  replace : List A → List A → Prop
  zero : List A → Prop
  reverse : ∀ {u v}, replace u v → replace v u
  size : ∀ {u v : List A}, replace u v →
    1 ≤ u.length ∧ u.length ≤ 2 ∧ u.length = v.length
  zero_size : ∀ {u : List A}, zero u → 1 ≤ u.length ∧ u.length ≤ 2

variable {A B : Type} {T : Table A} {U : Table B}
    {x y z : List A} {u v : List B}

namespace Table

def Step (T : Table A) (x y : List A) : Prop :=
  ∃ p a b s, x = p ++ a ++ s ∧ y = p ++ b ++ s ∧ T.replace a b

abbrev Reach (T : Table A) := ReflTransGen T.Step

def Exposed (T : Table A) (x : List A) : Prop :=
  ∃ p a s, x = p ++ a ++ s ∧ T.zero a

def Survives (T : Table A) (x : List A) : Prop :=
  ∀ y, T.Reach x y → ¬ T.Exposed y

def live (T : Table A) (adm : List A → Prop) (n : ℕ) : Prop :=
  ∃ x : List A, x.length = n ∧ adm x ∧ T.Survives x

theorem Step.reverse (e : T.Step x y) : T.Step y x := by
  obtain ⟨p, a, b, s, h, h', hab⟩ := e
  exact ⟨p, b, a, s, h', h, T.reverse hab⟩

theorem Step.context (p s : List A) (e : T.Step x y) :
    T.Step (p ++ x ++ s) (p ++ y ++ s) := by
  obtain ⟨q, a, b, r, rfl, rfl, hab⟩ := e
  exact ⟨p ++ q, a, b, r ++ s, by simp, by simp, hab⟩

theorem Step.length (e : T.Step x y) : x.length = y.length := by
  obtain ⟨_, a, b, _, rfl, rfl, h⟩ := e
  simp [(T.size h).2.2]

theorem reverse_path (e : T.Reach x y) : T.Reach y x :=
  ReflTransGen.symmetric (fun _ _ h => Step.reverse h) e

theorem path_context (p s : List A) (e : T.Reach x y) :
    T.Reach (p ++ x ++ s) (p ++ y ++ s) :=
  e.lift (fun t => p ++ t ++ s) (fun _ _ h => Step.context p s h)

theorem path_append (ex : T.Reach x y) {x' y' : List A} (ex' : T.Reach x' y') :
    T.Reach (x ++ x') (y ++ y') := by
  have h := path_context [] x' ex
  have h' := path_context y [] ex'
  simp only [List.nil_append, List.append_nil] at h h'
  exact h.trans h'

theorem path_length (e : T.Reach x y) : x.length = y.length := by
  induction e with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.length

theorem Exposed.context (p s : List A) (e : T.Exposed x) :
    T.Exposed (p ++ x ++ s) := by
  obtain ⟨q, a, r, rfl, ha⟩ := e
  exact ⟨p ++ q, a, r ++ s, by simp, ha⟩

theorem Survives.unexposed (h : T.Survives x) : ¬ T.Exposed x := h x .refl

theorem Survives.follow (h : T.Survives x) (e : T.Reach x y) : T.Survives y :=
  fun _ h' => h _ (e.trans h')

theorem Survives.factor (p s : List A) (h : T.Survives (p ++ x ++ s)) : T.Survives x :=
  fun _ e hz => h _ (path_context p s e) (hz.context p s)

theorem Survives.prefix (h : T.Survives (x ++ y)) : T.Survives x :=
  Survives.factor [] y (by simpa)

theorem Survives.suffix (h : T.Survives (x ++ y)) : T.Survives y :=
  Survives.factor x [] (by simpa)

theorem inert (stuck : ∀ y, ¬ T.Step x y) (clear : ¬ T.Exposed x) : T.Survives x := by
  intro y h
  rcases h.cases_head with rfl | ⟨a, e, _⟩
  · exact clear
  · exact (stuck a e).elim

theorem empty (T : Table A) : T.Survives [] := by
  apply inert
  · rintro _ ⟨p, a, b, s, h, _, e⟩
    have := (T.size e).1
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_nil] at hl
    omega
  · rintro ⟨p, a, s, h, e⟩
    have := (T.zero_size e).1
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_nil] at hl
    omega

end Table

/-- An encoding is relational. A prescribed upper letter can have several
lower realizations differing in unobserved, immutable signs. -/
structure Code (A B : Type) (L : ℕ) where
  enc : List A → List B → Prop
  empty : enc [] []
  length : ∀ {x : List A} {u : List B}, enc x u → x.length = L * u.length
  join : ∀ {x y u v}, enc x u → enc y v → enc (x ++ y) (u ++ v)
  split : ∀ {x u v}, enc x (u ++ v) → ∃ p s, x = p ++ s ∧ enc p u ∧ enc s v

variable {L : ℕ} {C : Code A B L}

/-- Only elementary rules require certificates. The encoded words in
these two obligations represent at most two upper letters. -/
structure Simulation (T : Table A) (U : Table B) (C : Code A B L) : Prop where
  move : ∀ {x u v}, C.enc x u → U.replace u v → ∃ y, T.Reach x y ∧ C.enc y v
  kill : ∀ {x u}, C.enc x u → U.zero u → ∃ y, T.Reach x y ∧ T.Exposed y

namespace Simulation

variable (S : Simulation T U C)

include S

theorem step (h : C.enc x u) (e : U.Step u v) : ∃ y, T.Reach x y ∧ C.enc y v := by
  obtain ⟨p, a, b, s, rfl, rfl, hab⟩ := e
  obtain ⟨q, t, rfl, hq, ht⟩ := C.split h
  obtain ⟨r, l, rfl, hr, hl⟩ := C.split hq
  obtain ⟨m, hm, hm'⟩ := S.move hl hab
  exact ⟨_, Table.path_context r t hm, C.join (C.join hr hm') ht⟩

theorem path (h : C.enc x u) (e : U.Reach u v) : ∃ y, T.Reach x y ∧ C.enc y v := by
  induction e with
  | refl => exact ⟨x, .refl, h⟩
  | tail _ e ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    obtain ⟨z, hz, hz'⟩ := S.step hy' e
    exact ⟨z, hy.trans hz, hz'⟩

theorem read (h : C.enc x u) (hx : T.Survives x) : U.Survives u := by
  rintro v e ⟨p, a, s, rfl, hz⟩
  obtain ⟨y, hy, hy'⟩ := S.path h e
  obtain ⟨q, t, rfl, hq, _⟩ := C.split hy'
  obtain ⟨r, l, rfl, _, hl⟩ := C.split hq
  obtain ⟨z, ez, bad⟩ := S.kill hl hz
  exact hx _ (hy.trans (Table.path_context r t ez)) (bad.context r t)

end Simulation

/-- A partial acquisition is read using its committed side. A single
lower move either leaves that reading unchanged or performs an upper
step. The guard hypothesis concerns only an immediately exposed zero. -/
structure Projection (T : Table A) (U : Table B) (C : Code A B L)
    (adm : List A → Prop) where
  represents : List A → List B → Prop
  idle : ∀ {x u}, C.enc x u → adm x → represents x u
  update : ∀ {x y u}, represents x u → T.Step x y →
    ∃ v, (u = v ∨ U.Step u v) ∧ represents y v
  guard : ∀ {x u}, represents x u → T.Exposed x → U.Exposed u

namespace Projection

variable {adm : List A → Prop} (P : Projection T U C adm)

theorem follow (h : P.represents x u) (e : T.Reach x y) :
    ∃ v, U.Reach u v ∧ P.represents y v := by
  induction e with
  | refl => exact ⟨u, .refl, h⟩
  | tail _ e ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨w, hw | hw, hw'⟩ := P.update hv' e
    · exact ⟨_, hw ▸ hv, hw'⟩
    · exact ⟨_, hv.tail hw, hw'⟩

include P in
theorem lift (h : C.enc x u) (hx : adm x) (hu : U.Survives u) : T.Survives x := by
  intro y e hz
  obtain ⟨v, hv, hv'⟩ := P.follow (P.idle h hx) e
  exact hu v hv (P.guard hv' hz)

end Projection

/-- A cut is read from the cell on its right. The rank increases at
every step that does not enter a cut. Rollback is needed only for a
single interval delimited by two successive cuts. -/
def Uncut (cut : A → Prop) (x : List A) : Prop := ∀ a ∈ x, ¬ cut a

structure Cuts (T : Table A) (C : Code A B L) where
  cut : A → Prop
  rank : A → ℕ
  below : ∀ a, rank a < 2 * L
  rise : ∀ {a b}, T.Survives [a, b] → ¬ cut b → rank a < rank b
  restore : ∀ {a p b}, cut a → Uncut cut p → cut b → T.Survives (a :: (p ++ [b])) →
    ∃ y u, T.Reach (a :: p) y ∧ C.enc y u

/-- Stop at the next cut or the end of the word. -/
theorem first_cut (cut : A → Prop) (x : List A) :
    Uncut cut x ∨ ∃ p a s, x = p ++ a :: s ∧ Uncut cut p ∧ cut a := by
  induction x with
  | nil => exact Or.inl (by simp [Uncut])
  | cons a x ih =>
    by_cases ha : cut a
    · exact Or.inr ⟨[], a, x, rfl, by simp [Uncut], ha⟩
    rcases ih with nc | ⟨p, b, s, rfl, np, hb⟩
    · exact Or.inl (by simpa [Uncut, ha] using nc)
    · exact Or.inr ⟨a :: p, b, s, rfl, by simpa [Uncut, ha] using np, hb⟩

namespace Cuts

variable (D : Cuts T C) {a : A}

theorem rank_bound (hx : T.Survives (a :: x)) (hn : Uncut D.cut x) :
    D.rank a + x.length < 2 * L := by
  induction x generalizing a with
  | nil => exact D.below a
  | cons b x ih =>
    have hab : T.Survives [a, b] := Table.Survives.prefix (y := x) hx
    have hbx : T.Survives (b :: x) := Table.Survives.suffix (x := [a]) hx
    have h' := ih hbx (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    have hr := D.rise hab (hn _ List.mem_cons_self)
    rw [List.length_cons]
    omega

theorem uncut_bound (hx : T.Survives x) (hn : Uncut D.cut x) : x.length ≤ 2 * L := by
  cases x with
  | nil => exact Nat.zero_le _
  | cons a x =>
    have h := D.rank_bound hx (fun c hc => hn c (List.mem_cons_of_mem _ hc))
    rw [List.length_cons]
    omega

/-- Begin at the first cut and stop at the last. The final suffix
includes the final cut letter and hence also has length at most `2 * L`. -/
theorem middle (ha : D.cut a) (hx : T.Survives (a :: x)) :
    ∃ m s y u, a :: x = m ++ s ∧ s.length ≤ 2 * L ∧ T.Reach m y ∧ C.enc y u := by
  generalize he : x.length = n
  induction n using Nat.strong_induction_on generalizing a x with
  | h n ih =>
    rcases first_cut D.cut x with nc | ⟨p, b, t, rfl, np, hb⟩
    · have h := D.rank_bound hx nc
      exact ⟨[], a :: x, [], [], rfl, by simp only [List.length_cons]; omega, .refl, C.empty⟩
    have hbt : T.Survives (b :: t) :=
      Table.Survives.suffix (x := a :: p) (by simpa)
    have hap : T.Survives (a :: (p ++ [b])) :=
      Table.Survives.prefix (y := t) (by simpa)
    obtain ⟨y, u, hy, hu⟩ := D.restore ha np hb hap
    obtain ⟨m, s, z, v, eq, hs, hz, hv⟩ :=
      ih t.length (by simp only [List.length_append, List.length_cons] at he; omega) hb hbt rfl
    exact ⟨(a :: p) ++ m, s, y ++ z, u ++ v, by simp [eq], hs,
      Table.path_append hy hz, C.join hu hv⟩

include D in
/-- The incomplete parts together cost at most four block lengths. -/
theorem extract (hx : T.Survives x) :
    ∃ p m s y u, x = p ++ m ++ s ∧ p.length ≤ 2 * L ∧ s.length ≤ 2 * L ∧
      T.Reach m y ∧ C.enc y u := by
  rcases first_cut D.cut x with nc | ⟨p, a, t, rfl, np, ha⟩
  · exact ⟨x, [], [], [], [], by simp, D.uncut_bound hx nc, Nat.zero_le _, .refl, C.empty⟩
  have hp := D.uncut_bound hx.prefix np
  obtain ⟨m, s, y, u, he, hs, hy, hu⟩ := D.middle ha hx.suffix
  exact ⟨p, m, s, y, u, by rw [he, List.append_assoc], hp, hs, hy, hu⟩

end Cuts

/-- For the end bound only three types of cells matter. A cell in
either marked block may already have released its idle suffix. -/
inductive Part where
  | idle
  | first
  | second
  deriving DecidableEq

structure Layout (A : Type) (L : ℕ) where
  pos : A → Fin L
  part : A → Part

namespace Layout

variable (f : Layout A L)

/-- A cut before a block start is omitted only in a second marked block. -/
def cut (a : A) := (f.pos a).val = 0 ∧ f.part a ≠ .second

/-- Within a block one can leave the acquired prefix for the idle suffix.
Across the boundary a second marked block can only follow the first. -/
def Fits (a b : A) : Prop :=
  ((f.pos b).val = (f.pos a).val + 1 ∧ (f.part b = f.part a ∨ f.part b = .idle)) ∨
  ((f.pos a).val + 1 = L ∧ (f.pos b).val = 0 ∧ (f.part b = .second → f.part a = .first))

def rank (a : A) := (f.pos a).val + if f.part a = .first then 0 else L

theorem bounded (a : A) : f.rank a < 2 * L := by
  have := (f.pos a).isLt
  unfold rank
  split <;> omega

theorem increases {a b : A} (h : f.Fits a b) (nc : ¬ f.cut b) : f.rank a < f.rank b := by
  rcases h with ⟨eq, he | he⟩ | ⟨_, hb, hi⟩
  · rw [rank, rank, eq, he]
    omega
  · rw [rank, rank, eq, he, if_neg (by decide : Part.idle ≠ .first)]
    split <;> omega
  · have hs : f.part b = .second := by
      by_contra ht
      exact nc ⟨hb, ht⟩
    rw [rank, rank, hi hs, if_pos rfl, hs, if_neg (by decide : Part.second ≠ .first)]
    omega

/-- The rise and bound fields of `Cuts` follow from these local pair tests. -/
def cuts (syntaxZero : ∀ a b, ¬ f.Fits a b → T.zero [a,b])
    (undo : ∀ {a p b}, f.cut a → Uncut f.cut p → f.cut b → T.Survives (a :: (p ++ [b])) →
      ∃ y u, T.Reach (a :: p) y ∧ C.enc y u) : Cuts T C where
  cut := f.cut
  rank := f.rank
  below := f.bounded
  rise := by
    intro a b h nc
    apply f.increases _ nc
    by_contra h'
    exact h.unexposed ⟨[], [a,b], [], rfl, syntaxZero a b h'⟩
  restore := undo

end Layout

/-- An admissible word records a stretch of the immutable data. -/
structure Level where
  A : Type
  rules : Table A
  adm : List A → Prop
  factor : ∀ {p x s}, adm (p ++ x ++ s) → adm x
  keep : ∀ {x y}, adm x → rules.Step x y → adm y

def Level.live (lo : Level) := lo.rules.live lo.adm

def Level.ofWindows {D : Type} (T : Table A) (window : A → D) (allowed : List D → Prop)
    (hered : ∀ {p x s}, allowed (p ++ x ++ s) → allowed x)
    (fixed : ∀ {x y}, T.replace x y → x.map window = y.map window) : Level where
  A := A
  rules := T
  adm x := allowed (x.map window)
  factor := by
    intro p x s h
    simp only [List.map_append] at h
    exact hered h
  keep := by
    rintro _ _ h ⟨p, x, y, s, rfl, rfl, e⟩
    simpa only [List.map_append, fixed e] using h

/-- The local obligations between two consecutive levels. `expand` and
`group` concern admissibility alone. No bound on surviving words or
global simulation of a sequence of replacements is assumed. -/
structure Bridge (lo hi : Level) (L : ℕ) where
  code : Code lo.A hi.A L
  sim : Simulation lo.rules hi.rules code
  projection : Projection lo.rules hi.rules code lo.adm
  cuts : Cuts lo.rules code
  expand : ∀ {u}, hi.adm u → ∃ x, lo.adm x ∧ code.enc x u
  group : ∀ {x u}, lo.adm x → code.enc x u → hi.adm u

namespace Bridge

variable {lo hi : Level} {n : ℕ} (F : Bridge lo hi L)

include F

theorem liftWord (h : hi.live n) : lo.live (L * n) := by
  obtain ⟨u, rfl, hu, hs⟩ := h
  obtain ⟨x, hx, hc⟩ := F.expand hu
  exact ⟨x, F.code.length hc, hx, F.projection.lift hc hx hs⟩

theorem readWord (h : lo.live n) : ∃ m, hi.live m ∧ n ≤ L * (m + 4) := by
  obtain ⟨x, rfl, hx, hs⟩ := h
  obtain ⟨p, mid, s, y, u, rfl, hp, hs', hy, hu⟩ := F.cuts.extract hs
  have had : lo.adm mid := lo.factor hx
  have hay : lo.adm y := by
    clear hs hx hp hs' hu
    induction hy with
    | refl => exact had
    | tail _ e ih => exact lo.keep ih e
  have hmid := Table.Survives.factor p s hs
  refine ⟨u.length, ⟨u, rfl, F.group hay hu, F.sim.read hu (hmid.follow hy)⟩, ?_⟩
  rw [List.length_append, List.length_append, Table.path_length hy, F.code.length hu,
    Nat.mul_add]
  omega

end Bridge

/-- For an idle interior, no move can start at any of its letters.
The local pair checks pass. Only the unary time test can kill a cell. -/
structure Fragment (lo : Level) (n : ℕ) (blocked : Prop) where
  cell : Fin n → lo.A
  signs : lo.adm (List.ofFn cell)
  idle : ∀ i p q, ¬ lo.rules.replace (cell i :: p) q
  pair : ∀ i j, j.val = i.val + 1 → ¬ lo.rules.zero [cell i, cell j]
  single : ∀ i, lo.rules.zero [cell i] → blocked

namespace Fragment

variable {lo : Level} {n : ℕ} {blocked : Prop} (d : Fragment lo n blocked)

private theorem at_index {p s : List lo.A} {a : lo.A} (h : List.ofFn d.cell = p ++ a :: s) :
    ∃ i, i.val = p.length ∧ d.cell i = a := by
  have hp : p.length < (List.ofFn d.cell).length := by simp [h]
  refine ⟨⟨p.length, by simpa using hp⟩, rfl, ?_⟩
  rw [← List.getElem_ofFn (f := d.cell) hp]
  simp [h, List.getElem_append_right]

include d in
theorem live (h : ¬ blocked) : lo.live n := by
  refine ⟨List.ofFn d.cell, List.length_ofFn, d.signs, Table.inert ?_ ?_⟩
  · rintro _ ⟨p, x, y, s, eq, _, move⟩
    have hl := (lo.rules.size move).1
    cases x with
    | nil => simp at hl
    | cons a t =>
      rw [List.append_assoc, List.cons_append] at eq
      obtain ⟨i, _, rfl⟩ := d.at_index eq
      exact d.idle i t y move
  · rintro ⟨p, x, s, eq, hz⟩
    obtain ⟨hlo, hhi⟩ := lo.rules.zero_size hz
    cases x with
    | nil => simp at hlo
    | cons a t =>
      rw [List.append_assoc, List.cons_append] at eq
      obtain ⟨i, hi, rfl⟩ := d.at_index eq
      cases t with
      | nil => exact h (d.single i hz)
      | cons b t =>
        have ht : t = [] := by simpa using hhi
        subst t
        have eq' : List.ofFn d.cell = (p ++ [d.cell i]) ++ b :: s := by simpa using eq
        obtain ⟨j, hj, rfl⟩ := d.at_index eq'
        exact d.pair i j (by simp [hi, hj]) hz

end Fragment

open Sampling

variable {α : Type} {H k : ℕ} {mark : α} {w : ZMod (2 ^ k) → α}

/-- In a nonempty admissible word the first letter carries a phase.
A positive time test at this phase is a unary zero. -/
def FirstTest (lo : Level) (test : ZMod (2 ^ k) → Prop) : Prop :=
  ∀ a s, lo.adm (a :: s) → ∃ x, test x → lo.rules.zero [a]

theorem some_clear {lo : Level} {test : ZMod (2 ^ k) → Prop}
    (ht : FirstTest lo test) {n : ℕ} (h : lo.live n) (hn : n ≠ 0) : ∃ x, ¬ test x := by
  obtain ⟨x, rfl, hx, hs⟩ := h
  cases x with
  | nil => exact (hn rfl).elim
  | cons a s =>
    obtain ⟨i, hi⟩ := ht a s hx
    exact ⟨i, fun hit => hs.unexposed ⟨[], [a], s, rfl, hi hit⟩⟩

/-- This builds the length tower from word systems. Realizing the local
interfaces `Bridge`, `Fragment` and `FirstTest` by a single uniform finite
table is a separate obligation. -/
def tower (hH : 4 ≤ H) (hw : Marked w mark) (run : List α → Option ℕ)
    (level : ℕ → Level)
    (step : ∀ j, Bridge (level j) (level (j+1)) (blockSize H j))
    (base : Fragment (level 0) (2 ^ width H 0 - 1) False)
    (interior : ∀ j, Fragment (level (j+1)) (2 ^ width H (j+1) - 1)
      (∃ x, bad hH w mark run j x))
    (test : ∀ j, FirstTest (level (j+1)) (bad hH w mark run j)) :
    Tower (fun t => run (body w) = some t) :=
  fromTests hH hw run (fun j => (level j).live)
    (base.live id)
    (fun j h => (interior j).live (fun ⟨x, hx⟩ => h x hx))
    (fun j _ h hn => some_clear (test j) h hn)
    (fun j _ => (step j).liftWord)
    (fun j _ h => by
      obtain ⟨m, hm, le⟩ := (step j).readWord h
      exact ⟨m, hm, le.trans (Nat.mul_le_mul_left _ (by omega))⟩)

/-- If one lower window sees a halt, every window one level above
sees it too. This accounts for a unary zero independent of the verifier. -/
theorem propagate {hH : 4 ≤ H} (hw : Marked w mark) (run : List α → Option ℕ)
    (j : ℕ) {x : ZMod (2 ^ k)} (hit : bad hH w mark run j x)
    (y : ZMod (2 ^ k)) : bad hH w mark run (j+1) y := by
  obtain ⟨t, ht, hle⟩ := trigger_sound hw hit
  obtain ⟨i, d, hd, hfit, hi, hi', _, _⟩ := hit
  have hp := marker_distance hw hi hd hi'
  have enough : 2 * 2 ^ k ≤ width H (j+1+1) := by
    rw [width_succ]
    omega
  apply (trigger_iff hH hw y enough).mpr
  exact ⟨t, ht, hle.trans (width_mono (Nat.le_succ _))⟩

/-- Concatenations of clean blocks. There is one block for each letter
in the second list and no relation between the choices at different sites. -/
inductive Blocks (single : List A → B → Prop) : List A → List B → Prop
  | nil : Blocks single [] []
  | cons {p x b u} : single p b → Blocks single x u → Blocks single (p ++ x) (b :: u)

namespace Blocks

variable {single : List A → B → Prop}

theorem length (sz : ∀ {p b}, single p b → p.length = L)
    (h : Blocks single x u) : x.length = L * u.length := by
  induction h with
  | nil => simp
  | cons e _ ih => rw [List.length_append, sz e, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem join (h : Blocks single x u) (h' : Blocks single y v) :
    Blocks single (x ++ y) (u ++ v) := by
  induction h with
  | nil => exact h'
  | cons e _ ih =>
    rw [List.append_assoc, List.cons_append]
    exact .cons e ih

theorem split (h : Blocks single x (u ++ v)) :
    ∃ p s, x = p ++ s ∧ Blocks single p u ∧ Blocks single s v := by
  induction u generalizing x with
  | nil => exact ⟨[], x, rfl, .nil, h⟩
  | cons b u ih =>
    cases h with
    | @cons p q _ _ hp hq =>
      obtain ⟨r, s, rfl, hr, hs⟩ := ih hq
      exact ⟨p ++ r, s, (List.append_assoc p r s).symm, .cons hp hr, hs⟩

def code (sz : ∀ {p b}, single p b → p.length = L) : Code A B L where
  enc := Blocks single
  empty := .nil
  length := length sz
  join := join
  split := split

end Blocks

/-- A stretch of a circular track at a fixed stride. -/
structure Tape (A : Type) (k : ℕ) where
  jump : ZMod (2 ^ k)
  ok : ZMod (2 ^ k) → A → Prop

namespace Tape

variable (f : Tape A k) {s : ZMod (2 ^ k)}

def Fits (s : ZMod (2 ^ k)) (x : List A) : Prop :=
  ∀ i (hi : i < x.length), f.ok (s + f.jump * i) x[i]

theorem cons {a : A} : f.Fits s (a :: x) ↔ f.ok s a ∧ f.Fits (s + f.jump) x := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    simpa [mul_add, add_comm (f.jump * (i : ZMod (2 ^ k))), add_assoc] using
      h (i+1) (by simpa)
  · rintro ⟨ha, hx⟩ i hi
    cases i with
    | zero => simpa
    | succ i =>
      simpa [mul_add, add_comm (f.jump * (i : ZMod (2 ^ k))), add_assoc] using
        hx i (by simpa using hi)

theorem unit_jump (one : f.jump = 1) :
    f.Fits s x ↔ Paths.compatible f.ok s x := by
  induction x generalizing s with
  | nil => simp [Fits, Paths.compatible]
  | cons a x ih => rw [cons, one, ih, Paths.compatible]

theorem append : f.Fits s (x ++ y) ↔ f.Fits s x ∧ f.Fits (s + f.jump * x.length) y := by
  induction x generalizing s with
  | nil => simp [Fits]
  | cons a x ih =>
    rw [List.cons_append, cons, ih, cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, and_assoc,
      add_comm (f.jump * (x.length : ZMod (2 ^ k))) f.jump, add_assoc]

def Fixed (T : Table A) := ∀ {x y}, T.replace x y → ∀ s, f.Fits s x ↔ f.Fits s y

def level (T : Table A) (hf : f.Fixed T) : Level where
  A := A
  rules := T
  adm x := ∃ s, f.Fits s x
  factor := by
    rintro p x t ⟨s, h⟩
    exact ⟨_, (f.append.mp (f.append.mp h).1).2⟩
  keep := by
    rintro _ _ ⟨s, h⟩ ⟨p, x, y, t, rfl, rfl, e⟩
    refine ⟨s, ?_⟩
    simpa only [append, hf e, List.length_append, (T.size e).2.2] using h

theorem first (hf : f.Fixed T) (test : ZMod (2 ^ k) → Prop)
    (kill : ∀ s a, f.ok s a → test s → T.zero [a]) : FirstTest (f.level T hf) test := by
  rintro a t ⟨s, h⟩
  exact ⟨s, kill s a (f.cons.mp h).1⟩

end Tape

structure LocalWindows (lo : Tape A k) (hi : Tape B k) (L : ℕ)
    (single : List A → B → Prop) : Prop where
  stride : hi.jump = lo.jump * L
  size : ∀ {p b}, single p b → p.length = L
  read : ∀ {p b s}, single p b → lo.Fits s p → hi.ok s b
  write : ∀ {s b}, hi.ok s b → ∃ p, lo.Fits s p ∧ single p b

namespace LocalWindows

variable {lo : Tape A k} {hi : Tape B k} {single : List A → B → Prop}
    (W : LocalWindows lo hi L single) {s : ZMod (2 ^ k)}

include W

theorem group (h : Blocks single x u) (hx : lo.Fits s x) : hi.Fits s u := by
  induction h generalizing s with
  | nil => simp [Tape.Fits]
  | cons e _ ih =>
    obtain ⟨ha, ht⟩ := lo.append.mp hx
    rw [hi.cons, W.stride]
    rw [W.size e] at ht
    exact ⟨W.read e ha, ih ht⟩

theorem expand (h : hi.Fits s u) : ∃ x, lo.Fits s x ∧ Blocks single x u := by
  induction u generalizing s with
  | nil => exact ⟨[], by simp [Tape.Fits], .nil⟩
  | cons b u ih =>
    obtain ⟨hb, ht⟩ := hi.cons.mp h
    obtain ⟨p, hp, e⟩ := W.write hb
    obtain ⟨x, hx, ex⟩ := ih ht
    refine ⟨p ++ x, lo.append.mpr ⟨hp, ?_⟩, .cons e ex⟩
    rwa [W.size e, ← W.stride]

def bridge (flo : lo.Fixed T) (fhi : hi.Fixed U)
    (sim : Simulation T U (Blocks.code (single := single) W.size))
    (proj : Projection T U (Blocks.code (single := single) W.size) (lo.level T flo).adm)
    (cuts : Cuts T (Blocks.code (single := single) W.size)) :
    Bridge (lo.level T flo) (hi.level U fhi) L where
  code := Blocks.code (single := single) W.size
  sim := sim
  projection := proj
  cuts := cuts
  expand := by
    rintro u ⟨s, h⟩
    obtain ⟨x, hx, e⟩ := W.expand h
    exact ⟨x, ⟨s, hx⟩, e⟩
  group := by
    rintro x u ⟨s, h⟩ e
    exact ⟨s, W.group e h⟩

end LocalWindows

namespace Packet

/-- Only one sign per bottom cell is constrained. -/
def slots (H j : ℕ) := if j = 0 then 1 else width H j

def window (hH : 4 ≤ H) (w : ZMod (2 ^ k) → α) (j : ℕ)
    (s : ZMod (2 ^ k)) (i : ℕ) : α :=
  if j = 0 then encode hH w s else sample hH w (j-1) s i

def tape (hH : 4 ≤ H) (w : ZMod (2 ^ k) → α) (j : ℕ) (view : A → ℕ → α) :
    Tape A k where
  jump := stride H j
  ok s a := ∀ i, i < slots H j → view a i = window hH w j s i

variable {hH : 4 ≤ H} {j : ℕ} {a : A} {lower : A → ℕ → α}
    {s : ZMod (2 ^ k)}

theorem leading (h : (tape hH w j lower).ok s a) : lower a 0 = encode hH w s := by
  have hp : 0 < slots H j := by
    have := large_width _ j hH
    unfold slots
    split <;> omega
  simpa [window, sample, perm_apply] using h 0 hp

theorem upper (hH : 4 ≤ H) (w : ZMod (2 ^ k) → α) (j : ℕ)
    (s : ZMod (2 ^ k)) (i : ℕ) :
    window hH w (j+1) s i = window hH w j (s + (stride H j : ZMod (2 ^ k)) * i) 0 := by
  simp [window, sample, perm_apply]

/-- At the level of individual cells the block encoder must expose the
first symbols at the indicated addresses and be able to populate the
remaining immutable data arbitrarily. -/
def windows (hH : 4 ≤ H) (w : ZMod (2 ^ k) → α) (j : ℕ)
    (lower : A → ℕ → α) (higher : B → ℕ → α)
    (single : List A → B → Prop)
    (sz : ∀ {p b}, single p b → p.length = blockSize H j)
    (read : ∀ {p b}, single p b → ∀ i, i < width H (j+1) →
      ∃ hi : i < p.length, higher b i = lower p[i] 0)
    (write : ∀ b (data : ℕ → ℕ → α),
      (∀ i, i < width H (j+1) → higher b i = data i 0) →
      ∃ p, single p b ∧ ∀ i (hi : i < p.length) r, r < slots H j → lower p[i] r = data i r) :
    LocalWindows (tape hH w j lower) (tape hH w (j+1) higher) (blockSize H j) single where
  stride := by simp [tape, Sampling.stride]
  size := sz
  read := by
    intro p b s he hf i hi
    obtain ⟨hi', hv⟩ := read he i (by simpa [slots] using hi)
    rw [hv, upper, leading (hf i hi')]
    simp [window, sample, perm_apply, tape]
  write := by
    intro s b hb
    let data := fun i : ℕ => window hH w j (s + (stride H j : ZMod (2 ^ k)) * i)
    obtain ⟨p, hp, hd⟩ := write b data (fun i hi =>
      (hb i (by simpa [slots])).trans (upper hH w j s i))
    exact ⟨p, fun i hi r hr => hd i hi r hr, hp⟩

theorem trigger_of_agree {ref obs : ℕ → α} {run : List α → Prop} {n : ℕ}
    (eq : ∀ i, i < n → obs i = ref i) (h : Trigger run mark n ref) :
    Trigger run mark n obs := by
  obtain ⟨i, d, hd, hn, hi, hi', hg, hr⟩ := h
  refine ⟨i, d, hd, hn, (eq i (by omega)).trans hi, (eq _ hn).trans hi', ?_, ?_⟩
  · intro l hl hlt
    rw [eq _ (by omega)]
    exact hg _ hl hlt
  · have hb : between obs i d = between ref i d := by
      unfold between
      apply List.map_congr_left
      intro l hmem
      have := List.mem_range.mp hmem
      exact eq _ (by omega)
    rwa [hb]

theorem firstTest (run : List α → Option ℕ)
    (fixed : (tape hH w (j+1) lower).Fixed T)
    (kill : ∀ a, Trigger (byTime run (width H (j+1))) mark (width H (j+1)) (lower a) →
      T.zero [a]) :
    FirstTest ((tape hH w (j+1) lower).level T fixed) (bad hH w mark run j) := by
  apply Tape.first _ fixed
  intro s a hv hs
  apply kill
  apply trigger_of_agree _ hs
  intro i hi
  simpa only [window, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using
    hv i (by simpa [slots])

end Packet

end ShortGroups.Transfer
