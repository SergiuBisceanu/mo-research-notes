import ShortGroups.Block
import ShortGroups.Label
import ShortGroups.Comparison

/-! The positional and ownership tests on the raw alphabet. All tests are
unary or binary. These tests are separate from the deductions about a
given verification program. -/

namespace ShortGroups.Block
noncomputable section
open Transfer Ownership Label Input

variable {h : ℕ}

structure Alphabet (h : ℕ) where
  pack : Mutable h ↪ Bits h
  unpack : Bits h → Option (Mutable h)
  back : ∀ a, unpack (pack a) = some a

def part : Mutable h → Transfer.Part
  | .idle _ _ => .idle
  | .left a | .right a | .cursor a _ | .head a _ _ _ =>
    if a.block then .second else .first

namespace Alphabet

variable (A : Alphabet h)

def tag (i : Place h) (s : Bool) := A.pack (.idle i s)

theorem distinct (i : Place h) : Function.Injective (A.tag i) := by
  intro b c eq
  exact (Mutable.idle.inj (A.pack.injective eq)).2

def label (x : Cell h) := (A.unpack x.2).getD (.idle ⟨0,Nat.succ_pos _⟩ false)

def layout : Layout (Cell h) (2^h+1) where
  pos x := (A.label x).pos
  part x := part (A.label x)

def mark (x : Cell h) := (A.label x).mark

def pairOK (x y : Cell h) :=
  A.layout.Fits x y ∧
  (A.layout.cut y → A.mark x ≠ .left) ∧ (¬ A.layout.cut y → Inside (A.mark x) (A.mark y))

def unaryOK (x : Cell h) :=
  (A.unpack x.2).isSome ∧ (A.layout.cut x → A.mark x ≠ .right)

/-- Include boundary zeros, with the remaining tests in the same alphabet. -/
def enforce (d : Tests h) : Tests h where
  move := d.move
  bad x := d.bad x ∨ (∃ a, x = [a] ∧ ¬ A.unaryOK a) ∨ ∃ a b, x = [a,b] ∧ ¬ A.pairOK a b

theorem read_idle (i : Fin (2^h-1)) (v : ℕ → Sign) :
    A.label (fragment A.tag i v) = .idle (index i) false := by
  simp [label,fragment,tag,A.back]

theorem idle_valid (i : Fin (2^h-1)) (v : ℕ → Sign) :
    A.unaryOK (fragment A.tag i v) := by
  constructor
  · simp [fragment,tag,A.back]
  · intro _
    simp [mark,A.read_idle]

theorem adjacent {i j : Fin (2^h-1)} (v w : ℕ → Sign) (hj : j.val = i.val+1) :
    A.pairOK (fragment A.tag i v) (fragment A.tag j w) := by
  refine ⟨Or.inl ⟨?_,Or.inl ?_⟩,fun _ => ?_,fun _ => ?_⟩
  · simp [layout,A.read_idle,index,hj]
  · simp [layout,A.read_idle,part]
  · simp [mark,A.read_idle]
  · simp [mark,A.read_idle,Inside]

variable (M : Machine) (d : Tests h) (monitor : Prop)

theorem unary {a : Cell h} (e : ¬ A.unaryOK a) :
    (table M A.tag (A.enforce d) monitor).zero [a] := by
  refine Or.inl ⟨Or.inr (Or.inl ⟨_,rfl,e⟩),?_,by simp⟩
  rintro (⟨i,v,hv⟩|⟨_,_,_,_,_,he⟩)
  · obtain rfl := (List.cons.inj hv).1
    exact e (A.idle_valid _ _)
  · simp at he

theorem pair {a b : Cell h} (e : ¬ A.pairOK a b) :
    (table M A.tag (A.enforce d) monitor).zero [a,b] := by
  refine Or.inl ⟨Or.inr (Or.inr ⟨_,_,rfl,e⟩),?_,by simp⟩
  rintro (⟨_,_,he⟩|⟨i,j,v,w,hj,he⟩)
  · simp at he
  · simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl⟩ := he
    exact e (A.adjacent _ _ hj)

theorem grammar : Grammar (table M A.tag (A.enforce d) monitor) A.layout A.mark where
  position _ _ no := A.pair M d monitor fun h => no h.1
  first _ st e := A.unary M d monitor fun h => h.2 st e
  last _ _ en e := A.pair M d monitor fun h => h.2.1 en e
  joined _ _ no bad := A.pair M d monitor fun h => bad (h.2.2 no)

end Alphabet

end
end ShortGroups.Block
