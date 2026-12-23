import ShortGroups.Raw

/-!
The block origin is fixed by the position printed in each idle letter.
In particular, a claimed first cell cannot occur strictly inside a block
even if all its free bits were chosen independently. The same canonical
packing recovers arbitrary marked letters after a unary format check.
-/

namespace ShortGroups.Raw
open Block Label Readout
noncomputable section

variable {h g : ℕ} (hh : 16 ≤ h)

def ofMutable (w : Window h) : Mutable h → Letter h
  | .idle i b => .idle (w,i,b)
  | .left a => .lock (.left (w,a))
  | .cursor a s => .cursor (w,a) s
  | .head a s q r => .lock (.head (w,a) s q r)
  | .right a => .lock (.right (w,a))

def recover (x : Cell h) := ofMutable x.1 ((alphabet hh).label x)

theorem recover_put (a : Letter h) : recover hh (put hh a) = a := by
  cases a with
  | idle | cursor => simp [recover,put,putIdle,Alphabet.tag,Alphabet.label,Alphabet.back,ofMutable]
  | lock x => cases x <;> simp [recover,put,Alphabet.label,Alphabet.back,ofMutable]

theorem put_injective : Function.Injective (put hh) :=
  Function.LeftInverse.injective (recover_put hh)

theorem put_ofMutable (w : Window h) (m : Mutable h) :
    put hh (ofMutable w m) = (w,(alphabet hh).pack m) := by
  cases m <;> rfl

theorem unpack {x : Block.Cell h} (ok : (alphabet hh).unaryOK x) :
    ∃ a, x = put hh a := by
  obtain ⟨m,e⟩ := Option.isSome_iff_exists.mp ok.1
  have eq : (alphabet hh).pack m = x.2 := (Label.decode_eq_some_iff _ _ _).mp e
  exact ⟨ofMutable x.1 m,by rw [put_ofMutable,eq]⟩

theorem origin_word {x : List (Block.Cell h)} {b : Block.Cell g}
    (e : spells (alphabet hh).tag x b) : ∃ w, x = w.map (putIdle hh) ∧ spell hh w b := by
  obtain ⟨d,rfl,good⟩ := e
  let w : List (Rest h) := List.ofFn fun i : Place h => (d i,i,slot b i.val)
  have he : w.map (putIdle hh) = List.ofFn (idle (alphabet hh).tag b d) := by
    unfold w
    rw [List.map_ofFn]
    rfl
  exact ⟨w,he.symm,d,he,good⟩

theorem spell_size {w : List (Rest h)} {b : Cell g} (e : spell hh w b) :
    w.length = 2^h+1 := by simpa using Block.size e

theorem spell_pos {p q : List (Rest h)} {a : Rest h} {b : Cell g}
    (e : spell hh (p ++ a :: q) b) : a.2.1.val = p.length := by
  obtain ⟨d,eq,_⟩ := e
  rw [List.map_append,List.map_cons] at eq
  have field := List.getElem_of_eq (i := (p.map (putIdle hh)).length) eq (by simp)
  rw [List.getElem_append_right le_rfl,List.getElem_ofFn] at field
  simp only [Nat.sub_self,List.getElem_cons_zero] at field
  have same := (alphabet hh).pack.injective (congrArg Prod.snd field)
  simpa using congrArg Fin.val (Mutable.idle.inj same).1

def geometry (Q : Scheme h) (spec : Positional Q) :
    Modes.Geometry (2^h+1) Q (spell hh (g := g)) where
  width := by have := Nat.two_pow_pos h; omega
  size := spell_size hh
  origin := by
    intro p a s q b e hf
    rw [spec.read_eq] at e
    have pos : a.2.pos.val = p.length := spell_pos hh e
    exact List.eq_nil_of_length_eq_zero (pos.symm.trans (spec.first a hf).2)
  rank := rank
  bound := by
    intro a
    unfold rank
    have := a.2.pos.isLt
    split <;> omega
  first := by
    intro a hf
    obtain ⟨block,pos⟩ := spec.first a hf
    simp [rank,block,pos]
  last := by
    intro a hl
    have pos := (spec.last a hl).1
    unfold rank
    split <;> omega
  rise := spec.rise _ _
  terminal := spec.terminal _ _

open Transfer

theorem origin_blocks {x : List (Cell h)} {u : List (Cell g)}
    (e : Blocks (spells (alphabet hh).tag) x u) :
    ∃ w, x = w.map (putIdle hh) ∧ Blocks (spell hh) w u := by
  induction e with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons h _ ih =>
    obtain ⟨p,rfl,hp⟩ := origin_word hh h
    obtain ⟨w,rfl,hw⟩ := ih
    exact ⟨p ++ w,(List.map_append).symm,.cons hp hw⟩

theorem map_blocks {w : List (Rest h)} {u : List (Cell g)}
    (e : Blocks (spell hh) w u) :
    Blocks (spells (alphabet hh).tag) (w.map (putIdle hh)) u := by
  induction e with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.map_append]
    exact .cons h ih

variable {Q : Scheme h} {U : Table (Cell g)} {x : List (Letter h)} {u : List (Cell g)}

/-- Erasing a mark or an active head preserves the length of the region
read by its controller. This uses no correctness assumption on the tests. -/
theorem piece_data (t : Crossing.Piece (2^h+1) Q U (Modes.region (spell hh)) x u) :
    ∃ w, Modes.region (spell hh) w u ∧ x.length = w.length := by
  cases t with
  | idle e _ => exact ⟨_,e,by simp [Cursor.plain]⟩
  | cursor e _ _ _ _ =>
    exact ⟨_,e,by simp [Cursor.view,Cursor.held,Cursor.wing,Cursor.plain]⟩
  | head c _ e =>
    obtain ⟨s,hx,rfl⟩ := e
    exact ⟨_,c.read s hx.2.2,by simpa only [List.length_map] using congrArg List.length hx.1.1⟩

theorem piece_length (t : Crossing.Piece (2^h+1) Q U (Modes.region (spell hh)) x u) :
    1 ≤ u.length ∧ u.length ≤ 2 ∧ x.length = (2^h+1) * u.length := by
  obtain ⟨w,⟨e,sz⟩,eq⟩ := piece_data hh t
  exact ⟨by omega,by omega,eq.trans (Blocks.length (spell_size hh) e)⟩

end
end ShortGroups.Raw
