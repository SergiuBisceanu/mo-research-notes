import ShortGroups.Acquire
import ShortGroups.Locality

/-!
A protocol names letters of its ambient alphabet. Relabelling the letters
leaves the plan, frozen slots, and checking head unchanged. Forward inclusion
of the rules suffices for acquisition. A reading instead uses reflection
on words in the image, so it can also work with fewer zero rules.
-/

noncomputable section

namespace ShortGroups.Relabel

open Transfer Acquire Locality

variable {A B X D I J : Type} {T : Table A} {S : Table X} {U : Table B} {f : A → X}
  {a b : List A} {x y : List X} {u : List B}

structure Forward (T : Table A) (S : Table X) (f : A → X) : Prop where
  move : ∀ {a b}, T.replace a b → S.replace (a.map f) (b.map f)
  zero : ∀ {a}, T.zero a → S.zero (a.map f)

/-- A replacement starting in the image remains there. -/
structure Reflect (T : Table A) (S : Table X) (f : A → X) : Prop where
  move : ∀ {a y}, S.replace (a.map f) y → ∃ b, y = b.map f ∧ T.replace a b
  zero : ∀ {a}, S.zero (a.map f) → T.zero a

def protocol (f : A → X) (P : Protocol A J D I) : Protocol X J D I where
  plan := P.plan
  order := P.order
  ordered := P.ordered
  covers := P.covers
  read := P.read
  idle := f ∘ P.idle
  left := f ∘ P.left
  right := f ∘ P.right
  cursor a s := f (P.cursor a s)
  head a s q r := f (P.head a s q r)
  join := P.join
  replace := P.replace

private theorem commit (f : A → X) (P : Protocol A J D I) (s : Bool) (w : List D) :
    (P.commit s w).map f = (protocol f P).commit s w := by
  simp [Protocol.commit, protocol, Function.comp_def]

private theorem partialWord (f : A → X) (P : Protocol A J D I) (s : Bool) (p : List D)
    (a : D) : (P.partialWord s p a).map f = (protocol f P).partialWord s p a := by
  simp [Protocol.partialWord, protocol]

private theorem embed (f : A → X) (P : Protocol A J D I) (s : Bool) :
    f ∘ P.embed s = (protocol f P).embed s := by
  funext c
  cases c <;> rfl

namespace Forward

variable (F : Forward T S f)

include F

theorem includes {P : Protocol A J D I} (H : P.Includes T) : (protocol f P).Includes S where
  start a s h := F.move (H.start a s h)
  take a b s h := F.move (H.take a b s h)
  enter a s h := F.move (H.enter a s h)
  travel h j s := by simpa only [List.map_map, embed] using F.move (H.travel h j s)
  fault a q r h s := F.zero (H.fault a q r h s)
  change h a t := F.move (H.change h a t)
  kill h a t := F.zero (H.kill h a t)

theorem witness {r : Option (List A)} (h : Witness T a r) :
    Witness S (a.map f) (r.map (List.map f)) := by
  obtain ⟨J, D, I, P, R, H, joined, ok, rfl, result⟩ := h
  refine ⟨J, D, I, protocol f P, R, F.includes H, joined, ok, commit .., ?_⟩
  cases r with
  | none => exact result
  | some b =>
    obtain ⟨kind, rfl⟩ := result
    exact ⟨kind, commit ..⟩

theorem spelling (h : Spelling T a b) : Spelling S (a.map f) (b.map f) := by
  cases h with
  | idle => exact .idle _
  | cursor P s p d z H start joined =>
    rw [List.map_append, List.map_append, partialWord, commit]
    exact .cursor (protocol f P) s p d (z.map f) (F.includes H) start joined
  | locked P R s w H joined hu =>
    rw [List.map_map, embed, commit]
    exact .locked (protocol f P) R s w (F.includes H) joined hu

end Forward

abbrev tileMap (f : A → X) (tile : List A → List B → Prop) (x : List X) (u : List B) : Prop :=
  ∃ a, x = a.map f ∧ tile a u

variable {tile : List A → List B → Prop}

theorem tiles (f : A → X) (h : Tiles tile a u) : Tiles (tileMap f tile) (a.map f) u := by
  induction h with
  | nil => exact .nil
  | cons t _ ih =>
    rw [List.map_append]
    exact .cons ⟨_, rfl, t⟩ ih

theorem unpack (h : Tiles (tileMap f tile) x u) : ∃ a, x = a.map f ∧ Tiles tile a u := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons t _ ih =>
    obtain ⟨a, rfl, ha⟩ := t
    obtain ⟨b, rfl, hb⟩ := ih
    exact ⟨a ++ b, List.map_append.symm, .cons ha hb⟩

namespace Reflect

variable (R : Reflect T S f)

include R

theorem step (h : S.Step (a.map f) y) : ∃ b, y = b.map f ∧ T.Step a b := by
  obtain ⟨p, z, w, s, e, rfl, t⟩ := h
  obtain ⟨q, r, rfl, e', rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨l, c, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e'
  obtain ⟨d, rfl, m⟩ := R.move t
  exact ⟨l ++ d ++ r, by simp only [List.map_append], l, c, d, r, rfl, rfl, m⟩

theorem exposed (h : S.Exposed (a.map f)) : T.Exposed a := by
  obtain ⟨p, z, s, e, t⟩ := h
  obtain ⟨q, r, rfl, e', rfl⟩ := List.map_eq_append_iff.mp e
  obtain ⟨l, c, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e'
  exact ⟨l, c, r, rfl, R.zero t⟩

theorem reading {block : List A → B → Prop} {block' : List X → B → Prop}
    (h : Reading T U block (fun _ => True) tile)
    (seed : ∀ {x b}, block' x b → ∃ a, x = a.map f ∧ block a b) :
    Reading S U block' (fun _ => True) (tileMap f tile) where
  size t := by
    obtain ⟨a, rfl, ha⟩ := t
    simpa only [List.length_map] using h.size ha
  factor _ := trivial
  seed t _ := by
    obtain ⟨a, rfl, ha⟩ := seed t
    exact ⟨a, rfl, h.seed ha trivial⟩
  update t le e := by
    obtain ⟨a, rfl, ha⟩ := unpack t
    obtain ⟨b, rfl, eb⟩ := R.step e
    obtain ⟨v, hv, hb⟩ := h.update ha le eb
    exact ⟨v, hv, tiles f hb⟩
  guard t le e := by
    obtain ⟨a, rfl, ha⟩ := unpack t
    exact h.guard ha le (R.exposed e)

end Reflect

end ShortGroups.Relabel
