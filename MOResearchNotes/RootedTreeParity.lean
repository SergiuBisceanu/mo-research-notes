import Mathlib

/-! Outward arborescences in a one-vertex union. `none` is the root; every
other vertex chooses one incoming edge, and its iterated parents reach the root.
In these examples there are no repeated arcs in the same direction. -/
namespace MOResearchNotes.RootedTreeParity
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Digraph (V : Type) := V → Option V → Prop

def climb {V : Type} (p : V → Option V) : Nat → Option V → Option V
  | 0, x => x
  | n+1, x => climb p n (x.bind p)

@[simp] theorem climb_root {V : Type} (p : V → Option V) (n : Nat) : climb p n none = none := by
  induction n with | zero => rfl | succ n ih => exact ih

def Valid {V : Type} (G : Digraph V) (p : V → Option V) : Prop :=
  (∀ x, G x (p x)) ∧ ∀ x, ∃ n, climb p n (some x) = none
abbrev Tree {V : Type} (G : Digraph V) := {p // Valid G p}

-- The root is shared, but every other edge stays within its own summand.
def wedge {A B : Type} (G : Digraph A) (H : Digraph B) : Digraph (A ⊕ B)
  | .inl a, none => G a none
  | .inr b, none => H b none
  | .inl a, some (.inl p) => G a (some p)
  | .inr b, some (.inr p) => H b (some p)
  | _, _ => False

def join {A B : Type} (p : A → Option A) (q : B → Option B) : A ⊕ B → Option (A ⊕ B)
  | .inl a => (p a).map .inl
  | .inr b => (q b).map .inr

theorem climb_map {A B : Type} (f : A → B) (p : A → Option A) (q : B → Option B)
    (h : ∀ a, q (f a) = (p a).map f) (n : Nat) (x : Option A) :
    climb q n (x.map f) = (climb p n x).map f := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => cases x with
    | none => simp
    | some a => simpa [climb,h] using ih (p a)

def leftPart {A B : Type} (t : A ⊕ B → Option (A ⊕ B)) (a : A) : Option A :=
  (t (.inl a)).bind Sum.getLeft?
def rightPart {A B : Type} (t : A ⊕ B → Option (A ⊕ B)) (b : B) : Option B :=
  (t (.inr b)).bind Sum.getRight?

private theorem join_parts {A B : Type} {G : Digraph A} {H : Digraph B}
    {t : A ⊕ B → Option (A ⊕ B)} (ok : ∀ v, wedge G H v (t v)) :
    join (leftPart t) (rightPart t) = t := by
  funext v
  cases v with
  | inl a =>
    have ha := ok (.inl a)
    cases e : t (.inl a) with
    | none => simp [join,leftPart,e]
    | some x => cases x with
      | inl u => simp [join,leftPart,e]
      | inr u => simp [e,wedge] at ha
  | inr b =>
    have hb := ok (.inr b)
    cases e : t (.inr b) with
    | none => simp [join,rightPart,e]
    | some x => cases x with
      | inr u => simp [join,rightPart,e]
      | inl u => simp [e,wedge] at hb

private theorem valid_join {A B : Type} {G : Digraph A} {H : Digraph B}
    (p : A → Option A) (q : B → Option B) :
    Valid (wedge G H) (join p q) ↔ Valid G p ∧ Valid H q := by
  have le (a : A) : wedge G H (.inl a) (join p q (.inl a)) ↔ G a (p a) := by
    change wedge G H (.inl a) ((p a).map .inl) ↔ _
    cases p a <;> rfl
  have re (b : B) : wedge G H (.inr b) (join p q (.inr b)) ↔ H b (q b) := by
    change wedge G H (.inr b) ((q b).map .inr) ↔ _
    cases q b <;> rfl
  have lr (a : A) (n : Nat) : climb (join p q) n (some (.inl a)) = none ↔
      climb p n (some a) = none := by
    rw [show climb (join p q) n (some (.inl a)) = _ from
      climb_map Sum.inl p (join p q) (fun _ => rfl) n (some a), Option.map_eq_none_iff]
  have rr (b : B) (n : Nat) : climb (join p q) n (some (.inr b)) = none ↔
      climb q n (some b) = none := by
    rw [show climb (join p q) n (some (.inr b)) = _ from
      climb_map Sum.inr q (join p q) (fun _ => rfl) n (some b), Option.map_eq_none_iff]
  constructor
  · rintro ⟨e, r⟩
    refine ⟨⟨fun a => (le a).mp (e _), ?_⟩, ⟨fun b => (re b).mp (e _), ?_⟩⟩
    · intro a; obtain ⟨n,h⟩ := r (.inl a); exact ⟨n,(lr a n).mp h⟩
    · intro b; obtain ⟨n,h⟩ := r (.inr b); exact ⟨n,(rr b n).mp h⟩
  · rintro ⟨⟨ep,rp⟩,⟨eq,rq⟩⟩
    constructor
    · rintro (a|b); exact (le a).mpr (ep a); exact (re b).mpr (eq b)
    · rintro (a|b)
      · obtain ⟨n,h⟩ := rp a; exact ⟨n,(lr a n).mpr h⟩
      · obtain ⟨n,h⟩ := rq b; exact ⟨n,(rr b n).mpr h⟩

def splitTrees {A B : Type} (G : Digraph A) (H : Digraph B) :
    Tree (wedge G H) ≃ Tree G × Tree H where
  toFun t :=
    let h := (valid_join (G:=G) (H:=H) (leftPart t.val) (rightPart t.val)).mp
      ((join_parts t.property.1).symm ▸ t.property)
    (⟨_,h.1⟩,⟨_,h.2⟩)
  invFun u := ⟨join u.1.val u.2.val, (valid_join _ _).mpr ⟨u.1.property,u.2.property⟩⟩
  left_inv t := Subtype.ext (join_parts t.property.1)
  right_inv u := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := u
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · change ((p x).map Sum.inl).bind Sum.getLeft? = p x
      cases p x <;> rfl
    · change ((q x).map Sum.inr).bind Sum.getRight? = q x
      cases q x <;> rfl

-- Codes 1,2,3,4 denote the four nonroot vertices in the face list of the paper.
def code {n : Nat} : Option (Fin n) → Nat
  | none => 0 | some v => v.val + 1

def baseEdge (x : Fin 4) (p : Option (Fin 4)) : Bool :=
  match x.val with
  | 0 => [2,3,4].contains (code p)
  | 1 => [0,1].contains (code p)
  | 2 => [0,4].contains (code p)
  | _ => [1,2,3].contains (code p)

def blockEdge (x : Fin 2) (p : Option (Fin 2)) : Bool := code p != x.val + 1

private theorem bounded_criterion {A : Type} (p : A → Option A) (m : Nat)
    (stop : ∀ x, climb p (m+1) x = none → climb p m x = none) (x : Option A) :
    (∃ n, climb p n x = none) ↔ climb p m x = none := by
  refine ⟨?_,fun h => ⟨m,h⟩⟩
  rintro ⟨n,h⟩
  induction n generalizing x with
  | zero => change x = none at h; simp [h]
  | succ n ih => exact stop x (ih (x.bind p) h)

private theorem base_stop : ∀ (p : Fin 4 → Option (Fin 4)) x,
    climb p 5 x = none → climb p 4 x = none := by decide
private theorem block_stop : ∀ (p : Fin 2 → Option (Fin 2)) x,
    climb p 3 x = none → climb p 2 x = none := by decide

private def boundedEquiv {n : Nat} (E : Fin n → Option (Fin n) → Bool)
    (stop : ∀ (p : Fin n → Option (Fin n)) x, climb p (n+1) x = none → climb p n x = none) :
    Tree (fun x p => E x p = true) ≃
    {p : Fin n → Option (Fin n) // (∀ x, E x (p x) = true) ∧ ∀ x, climb p n (some x) = none} :=
  Equiv.subtypeEquivRight fun p => and_congr_right fun _ => forall_congr' fun x =>
    bounded_criterion p n (stop p) (some x)

theorem base_count : Nat.card (Tree (fun x p => baseEdge x p = true)) = 16 := by
  rw [Nat.card_congr (boundedEquiv baseEdge base_stop), Nat.card_eq_fintype_card]
  decide

theorem block_count : Nat.card (Tree (fun x p => blockEdge x p = true)) = 3 := by
  rw [Nat.card_congr (boundedEquiv blockEdge block_stop), Nat.card_eq_fintype_card]
  decide

def vertices : Nat → Type | 0 => Fin 4 | n+1 => vertices n ⊕ Fin 2

def family : (k : Nat) → Digraph (vertices k)
  | 0 => fun x p => baseEdge x p = true
  | n+1 => wedge (family n) (fun x p => blockEdge x p = true)

theorem outward_trees (k : Nat) : Nat.card (Tree (family k)) = 16 * 3^k := by
  induction k with
  | zero => simpa [family] using base_count
  | succ k ih =>
    change Nat.card (Tree (wedge (family k) _)) = _
    rw [Nat.card_congr (splitTrees _ _), Nat.card_prod, ih, block_count, pow_succ, Nat.mul_assoc]


-- Each bounded black face is recorded in its clockwise cyclic order. Its three
-- distinct vertices are in the same block; consecutive entries give its arcs.
structure Triangle (A : Type) where
  x : Option A
  y : Option A
  z : Option A
  deriving DecidableEq, Inhabited

def Triangle.map {A B : Type} (f : A → B) (t : Triangle A) : Triangle B :=
  ⟨t.x.map f,t.y.map f,t.z.map f⟩

def Triangle.proper {A : Type} (t : Triangle A) : Prop :=
  t.x ≠ t.y ∧ t.y ≠ t.z ∧ t.z ≠ t.x

def Triangle.arc {A : Type} (t : Triangle A) (a b : Option A) : Prop :=
  (a = t.x ∧ b = t.y) ∨ (a = t.y ∧ b = t.z) ∨ (a = t.z ∧ b = t.x)

-- Index 0 on the finite nonroot type is vertex 1 of the printed graph.
def baseFace (i : Fin 4) : Triangle (Fin 4) :=
  [⟨none,some 1,some 0⟩, ⟨some 0,some 1,some 3⟩,
   ⟨some 0,some 3,some 2⟩, ⟨none,some 2,some 3⟩][i.val]!

def blockFace (i : Fin 2) : Triangle (Fin 2) :=
  if i = 0 then ⟨none,some 0,some 1⟩ else ⟨none,some 1,some 0⟩

-- There are equally many labels for nonroot vertices and black faces. Match
-- the four labels of the base and the two labels of each added block in order.
def blackFace : (k : Nat) → vertices k → Triangle (vertices k)
  | 0 => baseFace
  | n+1 => Sum.elim (fun i => (blackFace n i).map Sum.inl) (fun i => (blockFace i).map Sum.inr)

private theorem map_inj {A B : Type} {f : A → B} (hf : Function.Injective f)
    {x y : Option A} : x.map f = y.map f ↔ x = y := by
  cases x <;> cases y <;> simp [hf.eq_iff]

private theorem map_proper {A B : Type} {f : A → B} (hf : Function.Injective f) (t : Triangle A) :
    (t.map f).proper ↔ t.proper := by simp [Triangle.proper,Triangle.map,map_inj hf]

instance {A : Type} [DecidableEq A] (t : Triangle A) : Decidable t.proper := by
  unfold Triangle.proper; infer_instance
instance {A : Type} [DecidableEq A] (t : Triangle A) (a b : Option A) : Decidable (t.arc a b) := by
  unfold Triangle.arc; infer_instance

private theorem base_proper : ∀ i, (baseFace i).proper := by decide
private theorem block_proper : ∀ i, (blockFace i).proper := by decide

theorem nondegenerate_black_faces (k : Nat) (i : vertices k) : (blackFace k i).proper := by
  induction k with
  | zero => exact base_proper i
  | succ k ih =>
    cases i with
    | inl a => exact (map_proper Sum.inl_injective _).mpr (ih a)
    | inr b => exact (map_proper Sum.inr_injective _).mpr (block_proper b)

private theorem map_arc {A B : Type} {f : A → B} (hf : Function.Injective f) (t : Triangle A)
    (a b : Option A) : (t.map f).arc (a.map f) (b.map f) ↔ t.arc a b := by
  simp [Triangle.arc,Triangle.map,map_inj hf]

private theorem otherL {A B : Type} (t : Triangle B) (a : A) (p : Option (A ⊕ B)) :
    ¬ (t.map Sum.inr).arc p (some (.inl a)) := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [Triangle.arc,Triangle.map]

private theorem otherR {A B : Type} (t : Triangle A) (a : B) (p : Option (A ⊕ B)) :
    ¬ (t.map Sum.inl).arc p (some (.inr a)) := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [Triangle.arc,Triangle.map]

private theorem otherParentL {A B : Type} (t : Triangle B) (a : A) (p : Option (A ⊕ B)) :
    ¬ (t.map Sum.inr).arc (some (.inl a)) p := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [Triangle.arc,Triangle.map]

private theorem otherParentR {A B : Type} (t : Triangle A) (a : B) (p : Option (A ⊕ B)) :
    ¬ (t.map Sum.inl).arc (some (.inr a)) p := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [Triangle.arc,Triangle.map]

private theorem base_arcs : ∀ x p, baseEdge x p = true ↔ ∃ i, (baseFace i).arc p (some x) := by decide
private theorem block_arcs : ∀ x p, blockEdge x p = true ↔ ∃ i, (blockFace i).arc p (some x) := by decide

/-- The parent choices are exactly the directed edges supplied by the black faces. -/
theorem family_arcs (k : Nat) (x : vertices k) (p : Option (vertices k)) :
    family k x p ↔ ∃ i, (blackFace k i).arc p (some x) := by
  induction k with
  | zero => exact base_arcs x p
  | succ k ih =>
    have left (a : vertices k) (w : Option (vertices k)) :
        (∃ i, (blackFace (k+1) i).arc (w.map Sum.inl) (some (.inl a))) ↔
        ∃ i, (blackFace k i).arc w (some a) := by
      constructor
      · rintro ⟨i,h⟩; cases i with
        | inl i => exact ⟨i,(map_arc Sum.inl_injective _ w (some a)).mp h⟩
        | inr i => exact (otherL _ _ _ h).elim
      · rintro ⟨i,h⟩; exact ⟨.inl i,(map_arc Sum.inl_injective _ w (some a)).mpr h⟩
    have right (a : Fin 2) (w : Option (Fin 2)) :
        (∃ i, (blackFace (k+1) i).arc (w.map Sum.inr) (some (.inr a))) ↔
        ∃ i, (blockFace i).arc w (some a) := by
      constructor
      · rintro ⟨i,h⟩; cases i with
        | inl i => exact (otherR _ _ _ h).elim
        | inr i => exact ⟨i,(map_arc Sum.inr_injective _ w (some a)).mp h⟩
      · rintro ⟨i,h⟩; exact ⟨.inr i,(map_arc Sum.inr_injective _ w (some a)).mpr h⟩
    cases x with
    | inl a =>
      cases p with
      | none => exact (ih a none).trans (left a none).symm
      | some v => cases v with
        | inl b => exact (ih a (some b)).trans (left a (some b)).symm
        | inr b =>
          refine ⟨False.elim, ?_⟩; rintro ⟨i,h⟩; cases i with
          | inl i => exact otherParentR _ _ _ h
          | inr i => exact otherL _ _ _ h
    | inr a =>
      cases p with
      | none => exact (block_arcs a none).trans (right a none).symm
      | some v => cases v with
        | inr b => exact (block_arcs a (some b)).trans (right a (some b)).symm
        | inl b =>
          refine ⟨False.elim, ?_⟩; rintro ⟨i,h⟩; cases i with
          | inl i => exact otherR _ _ _ h
          | inr i => exact otherParentL _ _ _ h

instance vertexFintype (k : Nat) : Fintype (vertices k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 4))
  | succ k ih => exact inferInstanceAs (Fintype (vertices k ⊕ Fin 2))

theorem black_face_count (k : Nat) : Nat.card (vertices k) = 4+2*k := by
  induction k with
  | zero => exact Nat.card_fin 4
  | succ k ih => change Nat.card (vertices k ⊕ Fin 2) = _; rw [Nat.card_sum,ih,Nat.card_fin]; omega

theorem vertex_count (k : Nat) : Nat.card (Option (vertices k)) = 5+2*k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, black_face_count]; omega

end MOResearchNotes.RootedTreeParity
