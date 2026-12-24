import MOResearchNotes.PlanarGraphSquare

/-! A distinguished vertex in every categorical power. -/
namespace MOResearchNotes.PlanarPowerAutomorphisms
open PlanarGraphSquare
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Four (X : Type) := X × X × X × X

def closed {X : Type} (E : X → X → Prop) (x : X) (w : Four X) : Prop :=
  E x w.1 ∧ E w.1 w.2.1 ∧ E w.2.1 w.2.2.1 ∧ E w.2.2.1 w.2.2.2 ∧ E w.2.2.2 x

abbrev Loop {X : Type} (E : X → X → Prop) (x : X) := {w : Four X // closed E x w}

def powerEdge {I : Type} (x y : I → V) : Prop := ∀ i, adj (x i) (y i) = true
abbrev E (u v : V) := adj u v = true

private def loopsProduct {I : Type} (x : I → V) :
    Loop powerEdge x ≃ ((i : I) → Loop E (x i)) where
  toFun w i := ⟨(w.1.1 i,w.1.2.1 i,w.1.2.2.1 i,w.1.2.2.2 i),
    w.2.1 i,w.2.2.1 i,w.2.2.2.1 i,w.2.2.2.2.1 i,w.2.2.2.2.2 i⟩
  invFun v := ⟨(fun i => (v i).1.1,fun i => (v i).1.2.1,
      fun i => (v i).1.2.2.1,fun i => (v i).1.2.2.2),
    fun i => (v i).2.1,fun i => (v i).2.2.1,fun i => (v i).2.2.2.1,
    fun i => (v i).2.2.2.2.1,fun i => (v i).2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem loops_product {I : Type} [Fintype I] (x : I → V) :
    Nat.card (Loop powerEdge x) = ∏ i, Nat.card (Loop E (x i)) := by
  rw [Nat.card_congr (loopsProduct x),Nat.card_pi]

private def mapFour {X : Type} (f : X → X) (w : Four X) : Four X :=
  (f w.1,f w.2.1,f w.2.2.1,f w.2.2.2)

private theorem map_closed {X : Type} {F : X → X → Prop} (f : X → X)
    (h : ∀ a b, F a b → F (f a) (f b)) {x : X} {w : Four X} (hw : closed F x w) :
    closed F (f x) (mapFour f w) := ⟨h _ _ hw.1,h _ _ hw.2.1,
      h _ _ hw.2.2.1,h _ _ hw.2.2.2.1,h _ _ hw.2.2.2.2⟩

private def loopsAut {X : Type} {F : X → X → Prop} (e : Equiv.Perm X)
    (h : ∀ a b, F (e a) (e b) ↔ F a b) (x : X) : Loop F x ≃ Loop F (e x) where
  toFun w := ⟨_,map_closed e (fun a b => (h a b).mpr) w.property⟩
  invFun w := ⟨mapFour e.symm w.val, by
    have H (a b : X) : F a b → F (e.symm a) (e.symm b) := by
      simpa using (h (e.symm a) (e.symm b)).mp
    simpa using map_closed e.symm H w.property⟩
  left_inv w := by apply Subtype.ext; simp [mapFour]
  right_inv w := by apply Subtype.ext; simp [mapFour]

def fiveCounts : V → ℕ := ![358,206,206,358,216,216,284,284,202]

private instance (x : V) (w : Four V) : Decidable (closed E x w) := by
  unfold closed E; infer_instance

theorem base_counts (x : V) : Nat.card (Loop E x) = fiveCounts x := by
  rw [Nat.card_eq_fintype_card]
  revert x; decide

/-- Coordinate degrees multiply under the categorical product. -/
def degree : V → ℕ := ![6,4,4,6,4,4,5,5,4]

private lemma degree_card (x : V) : Nat.card {y // E x y} = degree x := by
  rw [Nat.card_eq_fintype_card]
  revert x; decide

private lemma power_degree {I : Type} [Fintype I] (x : I → V) :
    Nat.card {y // powerEdge x y} = ∏ i, degree (x i) := by
  let e : {y // powerEdge x y} ≃ ((i : I) → {y // E (x i) y}) :=
    { toFun := fun y i => ⟨y.1 i,y.2 i⟩
      invFun := fun y => ⟨fun i => (y i).1,fun i => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]
  simp only [degree_card]

private lemma degree_preserved {I : Type} [Fintype I] (e : Equiv.Perm (I → V))
    (h : ∀ x y, powerEdge (e x) (e y) ↔ powerEdge x y) (x : I → V) :
    ∏ i, degree (e x i) = ∏ i, degree (x i) := by
  rw [← power_degree,← power_degree]
  exact (Nat.card_congr (e.subtypeEquiv (fun y => (h x y).symm))).symm

/-- The centre is the only vertex whose closed neighbourhood avoids
all multiples of five among the degrees. The same test works in powers. -/
theorem center_fixed {I : Type} [Fintype I] (e : Equiv.Perm (I → V))
    (h : ∀ x y, powerEdge (e x) (e y) ↔ powerEdge x y) :
    e (fun _ => 8) = fun _ => 8 := by
  classical
  have avoid : ∀ v, v = 8 ∨ E 8 v → ¬ 5 ∣ degree v := by decide
  have witness5 : ∀ v, v ≠ 8 → 5 ∣ degree v ∨ ∃ w, E v w ∧ 5 ∣ degree w := by decide
  let z : I → V := fun _ => 8
  have clean (y : I → V) (hy : y = e z ∨ powerEdge (e z) y) (i : I) : ¬ 5 ∣ degree (y i) := by
    intro hi
    have H := dvd_trans hi (Finset.dvd_prod_of_mem (fun j => degree (y j)) (Finset.mem_univ i))
    obtain ⟨x,hx⟩ := e.surjective y
    rw [← hx, h, e.injective.eq_iff] at hy
    rw [← hx, degree_preserved e h] at H
    obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp (by decide : Nat.Prime 5)).dvd_finset_prod_iff _) |>.mp H
    exact avoid _ (hy.imp (fun he => congrFun he j) (fun ha => ha j)) hj
  funext i
  by_contra hn
  rcases witness5 _ hn with h5|⟨w,hw,h5⟩
  · exact clean _ (Or.inl rfl) i h5
  have someNeighbor : ∀ v, ∃ t, E v t := by decide
  choose t ht using someNeighbor
  let y (j : I) := if j = i then w else t (e z j)
  have he : powerEdge (e z) y := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [y,E] using hw
    · simpa [y,hj,E] using ht (e z j)
  exact clean y (Or.inr he) i (by simpa [y] using h5)

private theorem mirror : (∀ x, swap (swap x) = x) ∧ (∀ x, swap x = x ↔ x = 8) := by decide

/-- The diagonal reflection has the all-centre vertex as its sole fixed point. -/
def reflection {I : Type} : Equiv.Perm (I → V) where
  toFun x i := swap (x i)
  invFun x i := swap (x i)
  left_inv x := funext fun i => mirror.1 (x i)
  right_inv x := funext fun i => mirror.1 (x i)

theorem reflection_preserves {I : Type} (x y : I → V) :
    powerEdge (reflection x) (reflection y) ↔ powerEdge x y := by
  constructor
  · intro h i
    simpa [reflection,mirror.1] using folds.2 _ _ (h i)
  · intro h i; exact folds.2 _ _ (h i)

theorem universal_fixed_iff {I : Type} [Fintype I] (x : I → V) :
    (∀ e : Equiv.Perm (I → V), (∀ u v, powerEdge (e u) (e v) ↔ powerEdge u v) → e x = x) ↔
      x = fun _ => 8 := by
  constructor
  · intro h; funext i
    exact (mirror.2 (x i)).mp (congrFun (h reflection reflection_preserves) i)
  · rintro rfl e h; exact center_fixed e h

def extend (k : ℕ) (x : Fin (k+2) → V) (i : Fin (k+2)) : V :=
  if i = 0 then (witness (x 0,x 1)).1
  else if i = 1 then (witness (x 0,x 1)).2 else x i

theorem derangement (k : ℕ) :
    (∀ x y, powerEdge x y → powerEdge (extend k x) (extend k y)) ∧ ∀ x, extend k x ≠ x := by
  constructor
  · intro x y h i
    have lo := square_hom (x 0,x 1) (y 0,y 1) (by simpa [SquareAdj] using And.intro (h 0) (h 1))
    have hh : E (witness (x 0,x 1)).1 (witness (y 0,y 1)).1 ∧
        E (witness (x 0,x 1)).2 (witness (y 0,y 1)).2 := by simpa [SquareAdj] using lo
    by_cases hz : i = 0
    · simpa [extend,hz] using hh.1
    by_cases ho : i = 1
    · simpa [extend,hz,ho] using hh.2
    simpa [extend,hz,ho] using h i
  · intro x h
    apply square_no_fixed (x 0,x 1)
    apply Prod.ext
    · simpa [extend] using congrFun h 0
    · simpa [extend,show (1 : Fin (k+2)) ≠ 0 by intro hz; have hv := congrArg Fin.val hz; simp at hv] using congrFun h 1

end MOResearchNotes.PlanarPowerAutomorphisms
