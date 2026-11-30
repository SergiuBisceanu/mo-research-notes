import Mathlib

/-! A nine-vertex graph, a straight-line drawing, and an endomorphism of its
categorical square. All closed computations reduce in Lean's kernel. -/
namespace MOResearchNotes.PlanarGraphSquare
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 0
abbrev V := Fin 9
-- In order: a, b, c, d, u, v, p, q, z. Row i is the bit mask of its neighbours.
def adj (x y : V) : Bool :=
  ([498, 197, 202, 500, 329, 393, 31, 47, 57] : List Nat)[x.val]!.testBit y.val

def Endo {α : Type} (edge : α → α → Bool) (f : α → α) : Prop :=
  ∀ x y, edge x y = true → edge (f x) (f y) = true

def SquareAdj (x y : V × V) : Bool := adj x.1 y.1 && adj x.2 y.2

theorem simple : (∀ x, adj x x = false) ∧ (∀ x y, adj x y = adj y x) := by decide

theorem diameter_at_most_two : ∀ i j, i = j ∨ adj i j = true ∨
    ∃ k, adj i k = true ∧ adj k j = true := by decide

-- Test images in an order that exposes edges early. Each implication discards
-- a non-edge of the target as soon as both image vertices have been selected.
private theorem impossible :
    ∀ p : V, p ≠ 6 →
    ∀ a : V, adj p a = true →
    ∀ b : V, adj p b = true → adj a b = true →
    ∀ c : V, adj p c = true → adj b c = true →
    ∀ u : V, adj p u = true → adj a u = true →
    ∀ q : V, q ≠ 7 → adj a q = true → adj b q = true → adj c q = true →
    ∀ d : V, adj p d = true → adj c d = true → adj u d = true → adj q d = true →
    ∀ v : V, adj a v = true → adj q v = true → adj d v = true →
    ∀ z : V, z ≠ 8 → adj a z = true → adj u z = true → adj d z = true → adj v z = true →
    False := by decide

theorem fixed_hub_or_center (f : V → V) (h : Endo adj f) :
    ∃ i : V, (i = 6 ∨ i = 7 ∨ i = 8) ∧ f i = i := by
  apply Classical.byContradiction
  intro h₀
  have hn : ∀ i : V, (i = 6 ∨ i = 7 ∨ i = 8) → f i ≠ i :=
    fun i hi e => h₀ ⟨i, hi, e⟩
  exact impossible
    (f 6) (hn 6 (by decide)) (f 0) (h 6 0 (by decide))
    (f 1) (h 6 1 (by decide)) (h 0 1 (by decide)) (f 2)
    (h 6 2 (by decide)) (h 1 2 (by decide)) (f 4) (h 6 4 (by decide))
    (h 0 4 (by decide)) (f 7) (hn 7 (by decide)) (h 0 7 (by decide))
    (h 1 7 (by decide)) (h 2 7 (by decide)) (f 3) (h 6 3 (by decide))
    (h 2 3 (by decide)) (h 4 3 (by decide)) (h 7 3 (by decide)) (f 5)
    (h 0 5 (by decide)) (h 7 5 (by decide)) (h 3 5 (by decide)) (f 8)
    (hn 8 (by decide)) (h 0 8 (by decide)) (h 4 8 (by decide)) (h 3 8 (by decide))
    (h 5 8 (by decide))

-- A fold onto the first wheel, and an involution exchanging the wheels.
def fold (x : V) : V := if x = 5 then 4 else if x = 7 then 6 else x
def swap (x : V) : V := ([3,2,1,0,5,4,7,6,8] : List V)[x.val]!
def witness (x : V × V) : V × V :=
  if x = (8,8) then (6,8) else (fold x.2, swap x.2)

theorem folds : Endo adj fold ∧ Endo adj swap := by unfold Endo; decide

theorem square_hom : Endo SquareAdj witness := by
  intro ⟨a,b⟩ ⟨c,d⟩
  revert a b c d
  decide

theorem square_no_fixed (x : V × V) : witness x ≠ x := by
  obtain ⟨a,b⟩ := x
  revert a b
  decide

theorem counterexample : (∀ f, Endo adj f → ∃ x, f x = x) ∧
    ∃ g, Endo SquareAdj g ∧ ∀ x, g x ≠ x := by
  constructor
  · intro f h
    obtain ⟨x, _, hx⟩ := fixed_hub_or_center f h
    exact ⟨x, hx⟩
  · exact ⟨witness, square_hom, square_no_fixed⟩

-- Coordinates for a planar straight-line realization. No three are collinear.
def point (x : V) : Int × Int :=
  ([(0, 0), (964, 1453), (1433, 1921), (2327, 2340), (52, 7252), (2825, 1021), (1049, 2777), (1638, 1643), (7400, 488)] : List (Int × Int))[x.val]!
def orient (i j k : V) : Int :=
  let a := point i; let b := point j; let c := point k
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

theorem general_position : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient i j k ≠ 0 := by decide

-- For disjoint edges, both endpoints lie in one open half-plane of the
-- other supporting line, in at least one of the two orders.
theorem noncrossing : ∀ i j k l, adj i j = true → adj k l = true →
    i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    0 < orient i j k * orient i j l ∨ 0 < orient k l i * orient k l j := by decide

theorem distinct_points : Function.Injective point := by
  intro i j
  revert i j
  decide

def along (i j : V) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*(point i).1+t*(point j).1, (1-t)*(point i).2+t*(point j).2)

private def side (i j : V) (v : ℝ × ℝ) : ℝ :=
  ((point j).1-(point i).1 : ℝ)*(v.2-(point i).2) -
  ((point j).2-(point i).2 : ℝ)*(v.1-(point i).1)

private theorem side_along (i j k l : V) (t : ℝ) :
    side i j (along k l t) = (1-t)*(orient i j k : ℝ)+t*(orient i j l : ℝ) := by
  simp [side,along,orient]; ring

@[simp] private theorem orient_at_first (i j : V) : orient i j i = 0 := by simp [orient]
@[simp] private theorem orient_at_second (i j : V) : orient i j j = 0 := by simp [orient]; ring

private theorem posMix {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < (1-t)*x+t*y := by
  rcases le_total x y with h|h
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h)]

private theorem separate {i j k l : V} (h : 0 < orient i j k * orient i j l)
    (s t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : along i j s ≠ along k l t := by
  intro he
  have hz := congrArg (side i j) he
  simp only [side_along,orient_at_first,orient_at_second,Int.cast_zero,mul_zero,add_zero] at hz
  have h' : (0 : ℝ) < (orient i j k : ℝ)*(orient i j l : ℝ) := by exact_mod_cast h
  rcases mul_pos_iff.mp h' with ⟨hl,hr⟩|⟨hl,hr⟩
  · linarith [posMix hl hr ht ht']
  · linarith [posMix (neg_pos.mpr hl) (neg_pos.mpr hr) ht ht']

/-- Straight closed segments of vertex-disjoint edges are disjoint in ℝ². -/
theorem drawing_disjoint {i j k l : V} (a : adj i j = true) (b : adj k l = true)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) : along i j s ≠ along k l t := by
  rcases noncrossing i j k l a b ik il jk jl with h|h
  · exact separate h s t ht ht'
  · exact Ne.symm (separate h t s hs hs')

/-- Two distinct edges incident with i meet only at their shared endpoint. -/
theorem drawing_incident {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (s t : ℝ)
    (h : along i j s = along i k t) : t = 0 ∧ s = 0 := by
  have one {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : ℝ)
      (he : along a b x = along a c y) : y = 0 := by
    have hz := congrArg (side a b) he
    simp only [side_along,orient_at_first,orient_at_second,Int.cast_zero,mul_zero,zero_add,add_zero] at hz
    have hn : (orient a b c : ℝ) ≠ 0 := by exact_mod_cast general_position a b c hab hac hbc
    exact (mul_eq_zero.mp hz.symm).resolve_right hn
  exact ⟨one ij ik jk s t h, one ik ij jk.symm t s h.symm⟩

end MOResearchNotes.PlanarGraphSquare
