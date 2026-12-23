import ShortGroups.Static

/-!
The immutable track and the raw bit alphabet. One cell higher up gets
its window from first signs and its mutable code from the idle bits of
the first 200 h cells. The fragment at positions 2 through 2^h is
protected from starts, including inverse starts.
-/

namespace ShortGroups.Block
open Input Sampling Transfer
noncomputable section

abbrev Bits (h : ℕ) := Fin (100*h) → Bool
abbrev Cell (h : ℕ) := (Fin h → Sign) × Bits h
abbrev Place (h : ℕ) := Fin (2^h+1)
abbrev Data (h : ℕ) := Place h → Fin h → Sign

variable {h g : ℕ}

def view (a : Cell h) (i : ℕ) : Sign :=
  if e : i < h then a.1 ⟨i,e⟩ else none

def slot (b : Cell g) (i : ℕ) := if e : i < 100*g then b.2 ⟨i,e⟩ else false

def idle (tag : Place h → Bool → Bits h) (b : Cell g) (d : Data h) (i : Place h) :
    Cell h := (d i, tag i (slot b i.val))

def spells (tag : Place h → Bool → Bits h) (x : List (Cell h)) (b : Cell g) :=
  ∃ d : Data h, x = List.ofFn (idle tag b d) ∧
    ∀ i, i < g → ∃ hi : i < 2^h+1, view b i = view (idle tag b d ⟨i,hi⟩) 0

variable {tag : Place h → Bool → Bits h} {x : List (Cell h)} {b : Cell g}

theorem size (e : spells tag x b) : x.length = 2^h + 1 := by
  obtain ⟨_,rfl,_⟩ := e
  exact List.length_ofFn

theorem read (e : spells tag x b) (i : ℕ) (hi : i < g) :
    ∃ hj : i < x.length, view b i = view x[i] 0 := by
  obtain ⟨d,rfl,eq⟩ := e
  obtain ⟨hv,hr⟩ := eq i hi
  refine ⟨by simpa,?_⟩
  rw [List.getElem_ofFn]
  exact hr

theorem space (hh : 16 ≤ h) : 200*h ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hu ih => rw [pow_succ]; omega

theorem write (tag : Place h → Bool → Bits h) (hh : 16 ≤ h) (gg : g = 2*h)
    (b : Cell g) (d : ℕ → ℕ → Sign) (eq : ∀ i, i < g → view b i = d i 0) :
    ∃ p, spells tag p b ∧
      ∀ i (hi : i < p.length) r, r < h → view p[i] r = d i r := by
  let w : Data h := fun i r => d i.val r.val
  refine ⟨List.ofFn (idle tag b w),⟨w,rfl,?_⟩,?_⟩
  · intro i hi
    have := space hh
    refine ⟨by omega,?_⟩
    rw [eq i hi]
    simp [view,idle,w,show 0 < h by omega]
  · intro i hi r hr
    rw [List.getElem_ofFn]
    simp [view,idle,w,hr]

theorem unique (tag : Place h → Bool → Bits h)
    (distinct : ∀ i, Function.Injective (tag i)) (hh : 16 ≤ h) (gg : g = 2*h)
    {b c : Cell g} (eb : spells tag x b) (ec : spells tag x c) : b = c := by
  have cap := space hh
  apply Prod.ext
  · funext i
    obtain ⟨_,he⟩ := read eb i i.isLt
    obtain ⟨_,hf⟩ := read ec i i.isLt
    simpa [view,i.isLt] using he.trans hf.symm
  · funext i
    obtain ⟨e,rfl,_⟩ := eb
    obtain ⟨f,eq,_⟩ := ec
    have lt : i.val < 2^h+1 := by omega
    have he := List.getElem_of_eq (i := i.val) eq (by simpa)
    rw [List.getElem_ofFn,List.getElem_ofFn] at he
    have he' := congrArg Prod.snd he
    have he'' := distinct ⟨i.val,lt⟩ he'
    simpa [slot,i.isLt] using he''

/-- The extra local predicates for each width. -/
structure Tests (h : ℕ) where
  move : List (Cell h) → List (Cell h) → Prop
  bad : List (Cell h) → Prop

def index (i : Fin (2^h - 1)) : Place h := ⟨i.val+1,by omega⟩

def fragment (tag : Place h → Bool → Bits h) (i : Fin (2^h-1)) (v : ℕ → Sign) :
    Cell h := (fun r => v r.val, tag (index i) false)

def mayStart (tag : Place h → Bool → Bits h) (x : List (Cell h)) :=
  ∀ i v tail, x ≠ fragment tag i v :: tail

def protectedWord (tag : Place h → Bool → Bits h) (x : List (Cell h)) :=
  (∃ i v, x = [fragment tag i v]) ∨
    ∃ i j v w, j.val = i.val+1 ∧ x = [fragment tag i v,fragment tag j w]

def table (M : Machine) (tag : Place h → Bool → Bits h) (test : Tests h)
    (monitor : Prop) : Table (Cell h) where
  replace x y := (test.move x y ∨ test.move y x) ∧ x.map view = y.map view ∧
    1 ≤ x.length ∧ x.length ≤ 2 ∧ mayStart tag x ∧ mayStart tag y
  reverse := by
    rintro x y ⟨mv,eq,le,lt,u,v⟩
    have e : x.length = y.length := by simpa using congrArg List.length eq
    exact ⟨mv.symm,eq.symm,e ▸ le,e ▸ lt,v,u⟩
  size := fun e => ⟨e.2.2.1,e.2.2.2.1,by simpa using congrArg List.length e.2.1⟩
  zero x := (test.bad x ∧ ¬ protectedWord tag x ∧ 1 ≤ x.length ∧ x.length ≤ 2) ∨
    ∃ a, x = [a] ∧ monitor ∧ Trigger (byTime (run M) h) none h (view a)
  zero_size := by
    rintro _ (h|⟨a,rfl,_⟩)
    · exact h.2.2
    · simp

theorem allowed (tag : Place h → Bool → Bits h) (i : Fin (2^h-1)) (v : ℕ → Sign)
    (r : ℕ) (hr : r < h) : view (fragment tag i v) r = v r := by
  simp [view,fragment,hr]

theorem wide {H : ℕ} (hH : 16 ≤ H) (j : ℕ) : 16 ≤ width H j :=
  hH.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j))

theorem slots_le {H : ℕ} (hH : 16 ≤ H) (j : ℕ) : Packet.slots H j ≤ width H j := by
  have := wide hH j
  unfold Packet.slots
  split <;> omega

/-- Underlying rule systems are now available for any family of local tests.
Realizing the simulation still requires LocalChecks and Readout. -/
def system (M : Machine) {H : ℕ} (hH : 16 ≤ H)
    (names : ∀ h, 16 ≤ h → Place h → Bool → Bits h)
    (tests : ∀ h, Tests h) : Rules M where
  H := H
  height := by omega
  cell j := Cell (width H j)
  finite _ := inferInstance
  T j := table M (names _ (wide hH j)) (tests _) (j ≠ 0)
  view _ := view
  immutable _ _ _ e := e.2.1
  kill _ a e := Or.inr ⟨a,rfl,Nat.succ_ne_zero _,e⟩
  idle j := fragment (names _ (wide hH j))
  fill j i v r hr := allowed _ i v r (hr.trans_le (slots_le hH j))
  stuck _ i v p _ e := e.2.2.2.2.1 i v p rfl
  clear := by
    rintro j i i' v v' hi (h | ⟨a,he,_⟩)
    · exact h.2.1 (.inr ⟨i,i',v,v',hi,rfl⟩)
    · simp at he
  safe := by
    rintro j i v (h | ⟨a,he,hj,hit⟩)
    · exact (h.2.1 (.inl ⟨i,v,rfl⟩)).elim
    · obtain rfl := List.cons.inj he |>.1
      exact ⟨hj,Packet.trigger_of_agree (fun r hr => (allowed _ _ _ r hr).symm) hit⟩
  block j := spells (names _ (wide hH j))
  size _ := size
  read _ := read
  write j b d eq := by
    obtain ⟨p,hp,h⟩ := write (names _ (wide hH j)) (wide hH j) (width_succ _ _) b d eq
    exact ⟨p,hp,fun i hi r hr => h _ hi _ (hr.trans_le (slots_le hH j))⟩

end
end ShortGroups.Block
