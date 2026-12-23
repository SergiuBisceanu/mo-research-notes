import ShortGroups.Certificate
import ShortGroups.Relabel
import ShortGroups.Materialize
import ShortGroups.Slots

/-!
Pass from the finite verification and format predicates to the actual
raw table. The program and period do not occur in the hypotheses
of Local. They are handled by the window argument after this step.
-/

namespace ShortGroups.Raw
open Block Input Label Transfer Readout Acquire Locality
noncomputable section

structure Design (h : ℕ) where
  plan : Scheme h
  zero : Datum h → Prop
  test : Extra h

namespace Design

variable {h g : ℕ} (hh : 16 ≤ h) (D : Design h)

abbrev ambient := Modes.overlay D.zero D.test
abbrev rules := D.plan.table D.ambient
abbrev tests := materialize hh D.rules

structure Local (U : Table (Cell g)) : Prop where
  shape : Positional D.plan
  quiet : Quiet D.ambient
  faults : Faults hh D.ambient
  slots : Slots hh D.plan U D.zero
  complete : Modes.Complete D.plan U (spell hh) D.zero
  safe : Cursor.Safe D.plan U (Modes.region (spell hh)) D.test
  pair : ∀ {p a b q u v}, Crossing.Piece (2^h+1) D.plan U (Modes.region (spell hh)) (p ++ [a]) u →
      Crossing.Piece (2^h+1) D.plan U (Modes.region (spell hh)) (b :: q) v → ¬D.test.pair a b

variable {hh D} {M : Machine} {monitor : Prop} {U : Table (Cell g)}
    (z : Local hh D U) {x : List (Cell h)} {u v : List (Cell g)}

namespace Local

include z

theorem semantics : Modes.Semantics D.plan U (Modes.region (spell hh)) D.zero :=
  z.slots.semantics z.shape

theorem forward : Relabel.Forward D.rules (checked M hh (D.tests hh) monitor) (put hh) :=
  ⟨emit hh z.shape, emit_zero hh z.quiet⟩

omit z in
private theorem plain_map (w : List (Rest h)) :
    (Cursor.plain (I := Index h) (D := Datum h) w).map (put hh) = w.map (putIdle hh) := by
  simp only [Cursor.plain,List.map_map]
  rfl

theorem map_change (enc : Blocks (spells (alphabet hh).tag) x u) (e : U.replace u v) :
    ∃ y, Witness (checked M hh (D.tests hh) monitor) x (some y) ∧
      Blocks (spells (alphabet hh).tag) y v := by
  obtain ⟨w,rfl,hw⟩ := origin_blocks hh enc
  obtain ⟨R,j,ok,rfl,hv⟩ := z.complete.move hw e
  have f := z.forward (M := M) (monitor := monitor)
  have w := f.witness (Modes.witness_overlay (zero := D.zero)
    (Modes.witness_move z.semantics.switches R j ok) D.test)
  exact ⟨_,by simpa only [Option.map_some,plain_map] using w,map_blocks hh hv⟩

theorem map_zero (enc : Blocks (spells (alphabet hh).tag) x u) (e : U.zero u) :
    Witness (checked M hh (D.tests hh) monitor) x none := by
  obtain ⟨w,rfl,hw⟩ := origin_blocks hh enc
  obtain ⟨R,j,ok,rfl,hz⟩ := z.complete.kill hw e
  have f := z.forward (M := M) (monitor := monitor)
  have w := f.witness (Modes.witness_overlay (Modes.witness_kill z.semantics.switches R j ok hz) D.test)
  simpa only [Option.map_none,plain_map] using w

theorem read (T : Table (Cell h)) (r : Relabel.Reflect D.rules T (put hh)) :
    Reading T U (spells (alphabet hh).tag) (fun _ => True)
      (Relabel.tileMap (put hh) (Crossing.Piece (2^h+1) D.plan U (Modes.region (spell hh)))) := by
  let G := geometry (g := g) hh D.plan z.shape
  have a := G.read_overlay z.semantics (seedBlock := Cursor.single D.plan (Modes.region (spell hh)))
    (adm := fun _ => True) (fun _ => trivial) (fun h _ => h) z.safe z.pair
  apply r.reading a
  intro l b e
  obtain ⟨w,rfl,hw⟩ := origin_word hh e
  exact ⟨Cursor.plain w,(plain_map w).symm,w,rfl,by simpa using Blocks.cons hw Blocks.nil,Or.inl rfl⟩

end Local
end Design

variable {H : ℕ} (hH : 16 ≤ H) (d : ∀ h, Design h)

def tests (d : ∀ h, Design h) (h : ℕ) : Tests h :=
  if hh : 16 ≤ h then (d h).tests hh else ⟨fun _ _ => False, fun _ => False⟩

abbrev R := layers hH (tests d)

theorem realize_table (j : ℕ) : (R hH d).T j =
    checked Interpreter.U (wide hH j) ((d _).tests (wide hH j)) (j ≠ 0) := by
  change table _ _ (localTable (tests d) (width H j)) _ = _
  rw [localTable,dif_pos (wide hH j),tests,dif_pos (wide hH j)]
  rfl

abbrev Sound (j : ℕ) := Design.Local (wide hH j) (d _) ((R hH d).T (j+1))

variable {hH d} {j : ℕ} (s : Sound hH d j)
include s

theorem reflect : Relabel.Reflect (d _).rules ((R hH d).unchecked j) (put (wide hH j)) := by
  constructor
  · intro a y e
    change ((R hH d).T j).replace _ _ at e
    rw [realize_table] at e
    exact read_back (wide hH j) e
  · intro a e
    obtain ⟨t,no⟩ := e
    rw [realize_table] at t
    exact back_zero (wide hH j) (M := Interpreter.U) (monitor := j ≠ 0) s.faults t no

def reading : Rules.Plain (R hH d) j where
  tile := Relabel.tileMap (put (wide hH j))
    (Crossing.Piece (blockSize H j) (d _).plan ((R hH d).T (j+1))
      (Modes.region (spell (wide hH j))))
  size := by
    rintro x u ⟨a,rfl,t⟩
    rw [List.length_map]
    exact piece_length (wide hH j) t
  reading := s.read _ (reflect s)

theorem change {x u v} (enc : ((R hH d).code j).enc x u)
    (e : ((R hH d).T (j+1)).replace u v) :
    ∃ y, Witness ((R hH d).T j) x (some y) ∧ ((R hH d).code j).enc y v := by
  rw [realize_table]
  exact s.map_change enc e

theorem detect {x u} (enc : ((R hH d).code j).enc x u)
    (e : ((R hH d).T (j+1)).zero u) : Witness ((R hH d).T j) x none := by
  rw [realize_table]
  exact s.map_zero enc e

end
end ShortGroups.Raw
