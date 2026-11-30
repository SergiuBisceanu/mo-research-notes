import Mathlib
import MOResearchNotes.RootedTreeParity

/-! # The rotation systems for the checkerboard arborescence examples

An arc indexes one edge, directed with a black face on its right. The black
and white permutations send an arc to the next arc of its incident black or
white face, always following the arrow. Thus the cyclic order of the outgoing
arcs at a vertex is white times inverse black. Reversing the white walks
makes the two uses of each edge oppositely oriented.

Splicing two marked outer faces at the root swaps a single pair of successor
arcs. The same transposition joins the two rotations at the root.
-/
namespace MOResearchNotes.CheckerboardEmbedding
open Equiv
open MOResearchNotes.RootedTreeParity
set_option maxHeartbeats 0

/-- Labels are exactly the individual permutation cycles. -/
structure Cycles {E L : Type} (p : Perm E) (lab : E → L) : Prop where
  onto : Function.Surjective lab
  step : ∀ e, lab (p e) = lab e
  connected : ∀ (P : E → Prop), (∀ e, P (p e) ↔ P e) →
    ∀ x y, lab x = lab y → (P x ↔ P y)

private lemma inv_iter {E : Type} {p : Perm E} {P : E → Prop}
    (h : ∀ e, P (p e) ↔ P e) (n : ℕ) (e : E) : P ((p^n) e) ↔ P e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,h,ih]

theorem Cycles.sameCycle_iff {E L : Type} [Finite E] {p : Perm E} {lab : E → L}
    (h : Cycles p lab) (x y : E) : p.SameCycle x y ↔ lab x = lab y := by
  constructor
  · intro hs
    obtain ⟨i,rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',Perm.mul_apply,h.step]; exact ih
  · intro he
    exact (h.connected (fun z => p.SameCycle x z) (fun _ => Perm.sameCycle_apply_right) x y he).mp
      (Perm.SameCycle.refl p x)

private lemma of_walks {E L : Type} {p : Perm E} {lab : E → L} {n : ℕ}
    (cover : ∀ l, ∃ e, lab e = l) (step : ∀ e, lab (p e) = lab e)
    (walk : ∀ e f, lab e = lab f → ∃ j : Fin n, (p^j.val) e = f) : Cycles p lab := by
  refine ⟨cover,step,?_⟩
  intro P hp x y h
  obtain ⟨j,rfl⟩ := walk x y h
  exact (inv_iter hp _ _).symm

/-- On a finite cycle the last missing equality is forced by the others. -/
private lemma one_exception {E : Type} [Finite E] (p : Perm E) (a : E) (P : E → Prop)
    (h : ∀ e, p e ≠ a → (P (p e) ↔ P e)) : ∀ e, P (p e) ↔ P e := by
  intro e
  by_cases hh : p e = a
  · let S : Set E := {z | P z ↔ P a}
    have maps : Set.MapsTo p S S := by
      intro x hx
      by_cases he : p x = a
      · change P (p x) ↔ P a; rw [he]
      · exact (h x he).trans hx
    have bij := ((Set.toFinite S).injOn_iff_bijOn_of_mapsTo maps).mp p.injective.injOn
    obtain ⟨z,hz,he⟩ := bij.surjOn (show a ∈ S from Iff.rfl)
    have hze : z = e := p.injective (he.trans hh.symm)
    subst z
    rw [hh]
    exact hz.symm
  · exact h e hh

def jointLabel {E F V U : Type} (l : E → Option V) (r : F → Option U) :
    E ⊕ F → Option (V ⊕ U)
  | .inl x => (l x).map Sum.inl
  | .inr y => (r y).map Sum.inr

private lemma joint_swap {E F V U : Type} [DecidableEq E] [DecidableEq F]
    (l : E → Option V) (r : F → Option U) {a b} (ha : l a = none) (hb : r b = none)
    (x : E ⊕ F) : jointLabel l r (Equiv.swap (.inl a) (.inr b) x) = jointLabel l r x := by
  rcases x with x|x
  · by_cases hx : x=a
    · subst x; simp [jointLabel,ha,hb]
    · simp [Equiv.swap_apply_def,hx]
  · by_cases hx : x=b
    · subst x; simp [jointLabel,ha,hb]
    · simp [Equiv.swap_apply_def,hx]

def splice {E F : Type} [DecidableEq E] [DecidableEq F] (a : E) (b : F)
    (p : Perm E) (q : Perm F) : Perm (E ⊕ F) :=
  Equiv.swap (.inl a) (.inr b) * p.sumCongr q

private lemma map_left_inj {V U : Type} {u v : Option V} :
    u.map (Sum.inl : V → V ⊕ U) = v.map Sum.inl ↔ u = v := by
  cases u <;> cases v <;> simp

private lemma map_right_inj {V U : Type} {u v : Option U} :
    u.map (Sum.inr : U → V ⊕ U) = v.map Sum.inr ↔ u = v := by
  cases u <;> cases v <;> simp

/-- The two marked cycles become one. Every other cycle retains its label
in the relevant summand. -/
theorem splice_cycles {E F V U : Type} [Finite E] [Finite F] [DecidableEq E] [DecidableEq F]
    {l : E → Option V} {r : F → Option U} {p : Perm E} {q : Perm F}
    (hl : Cycles p l) (hr : Cycles q r) {a : E} {b : F} (ha : l a = none) (hb : r b = none) :
    Cycles (splice a b p q) (jointLabel l r) := by
  constructor
  · rintro (_|z)
    · exact ⟨.inl a,by simp [jointLabel,ha]⟩
    · rcases z with z|z
      · obtain ⟨x,hx⟩ := hl.onto (some z); exact ⟨.inl x,by simp [jointLabel,hx]⟩
      · obtain ⟨x,hx⟩ := hr.onto (some z); exact ⟨.inr x,by simp [jointLabel,hx]⟩
  · intro z
    rw [splice,Perm.mul_apply,joint_swap _ _ ha hb]
    cases z <;> simp [jointLabel,hl.step,hr.step]
  · intro P H
    have left := one_exception p a (fun x => P (.inl x)) (by
      intro x hx
      simpa [splice,Equiv.swap_apply_def,hx] using H (.inl x))
    have right := one_exception q b (fun x => P (.inr x)) (by
      intro x hx
      simpa [splice,Equiv.swap_apply_def,hx] using H (.inr x))
    have cross : P (.inl a) ↔ P (.inr b) := by
      have hh := H (.inl (p.symm a))
      have hs := left (p.symm a)
      simpa [splice] using hs.trans hh.symm
    have mixed (x : E) (y : F) (e : jointLabel l r (.inl x) = jointLabel l r (.inr y)) :
        P (.inl x) ↔ P (.inr y) := by
      have z : l x = none ∧ r y = none := by
        cases hx : l x <;> cases hy : r y <;> simp_all [jointLabel]
      exact (hl.connected (fun z => P (.inl z)) left x a (z.1.trans ha.symm)).trans
        (cross.trans (hr.connected (fun z => P (.inr z)) right b y (hb.trans z.2.symm)))
    rintro (x|x) (y|y) he
    · exact hl.connected (fun z => P (.inl z)) left x y (map_left_inj.mp he)
    · exact mixed x y he
    · exact (mixed y x he.symm).symm
    · exact hr.connected (fun z => P (.inr z)) right x y (map_right_inj.mp he)


private def corner {V : Type} (f : Triangle V) (j : Fin 3) : Option V :=
  if j=0 then f.x else if j=1 then f.y else f.z

private lemma map_corner {V U : Type} (g : V → U) (t : Triangle V) (i : Fin 3) :
    corner (t.map g) i = (corner t i).map g := by
  fin_cases i <;> rfl

/-- The bijection `slot` records every edge exactly once as a side of one
oriented black triangle. The rotation and white face labels name their
complete cycles, including a marked vertex and a marked outer white face. -/
structure Piece (E V : Type) (faces : V → Triangle V) where
  black : Perm E
  white : Perm E
  slot : E ≃ V × Fin 3
  source : E → Option V
  face : E → Option V
  mark : E
  mark_vertex : source mark = none
  mark_face : face mark = none
  slot_next : ∀ e, slot (black e) = ((slot e).1,(slot e).2+1)
  slot_source : ∀ e, source e = corner (faces (slot e).1) (slot e).2
  white_cycles : Cycles white face
  rotations : Cycles (white*black⁻¹) source

/-- Both face walks send each arc to another starting at the same endpoint. -/
theorem Piece.endpoint {E V : Type} {faces : V → Triangle V} (M : Piece E V faces) (e : E) :
    M.source (M.white e) = M.source (M.black e) := by
  simpa using M.rotations.step (M.black e)

private def joinFaces {V U : Type} (f : V → Triangle V) (g : U → Triangle U) :
    V ⊕ U → Triangle (V ⊕ U) :=
  Sum.elim (fun v => (f v).map Sum.inl) (fun u => (g u).map Sum.inr)

def Piece.wedge {E F V U : Type} [Finite E] [Finite F] [DecidableEq E] [DecidableEq F]
    {l : V → Triangle V} {r : U → Triangle U} (A : Piece E V l) (B : Piece F U r) :
    Piece (E ⊕ F) (V ⊕ U) (joinFaces l r) where
  black := A.black.sumCongr B.black
  white := splice A.mark B.mark A.white B.white
  slot := (A.slot.sumCongr B.slot).trans (Equiv.sumProdDistrib V U (Fin 3)).symm
  source := jointLabel A.source B.source
  face := jointLabel A.face B.face
  mark := .inl A.mark
  mark_vertex := by simp [jointLabel,A.mark_vertex]
  mark_face := by simp [jointLabel,A.mark_face]
  slot_next := by
    rintro (e|e)
    · change (Sum.inl (A.slot (A.black e)).1,(A.slot (A.black e)).2) = _
      rw [A.slot_next]; rfl
    · change (Sum.inr (B.slot (B.black e)).1,(B.slot (B.black e)).2) = _
      rw [B.slot_next]; rfl
  slot_source := by
    rintro (e|e)
    · change (A.source e).map Sum.inl = corner ((l (A.slot e).1).map Sum.inl) (A.slot e).2
      rw [A.slot_source,map_corner]
    · change (B.source e).map Sum.inr = corner ((r (B.slot e).1).map Sum.inr) (B.slot e).2
      rw [B.slot_source,map_corner]
  white_cycles := splice_cycles A.white_cycles B.white_cycles A.mark_face B.mark_face
  rotations := by
    have eq : splice A.mark B.mark A.white B.white * (A.black.sumCongr B.black)⁻¹ =
        splice A.mark B.mark (A.white*A.black⁻¹) (B.white*B.black⁻¹) := by
      simp only [splice,mul_assoc,Perm.sumCongr_inv,Perm.sumCongr_mul]
    rw [eq]
    exact splice_cycles A.rotations B.rotations A.mark_vertex B.mark_vertex

-- Each arc is an integer within its black triangle: 0,1,2 then 3,4,5, etc.
private def bb : Perm (Fin 12) :=
  [0,1,2].formPerm * [3,4,5].formPerm * [6,7,8].formPerm * [9,10,11].formPerm
private def bw : Perm (Fin 12) :=
  [0,4,11].formPerm * [9,8,2].formPerm * [1,3].formPerm *
    [5,6].formPerm * [7,10].formPerm

private def bs (e : Fin 12) : Option (Fin 4) :=
  [none,some 1,some 0,some 0,some 1,some 3,some 0,some 3,some 2,none,some 2,some 3][e.val]!

private def bf (e : Fin 12) : Option (Fin 4) :=
  [none,some 1,some 0,some 1,none,some 2,some 2,some 3,some 0,some 0,some 3,none][e.val]!

private def tb : Perm (Fin 6) := [0,1,2].formPerm * [3,4,5].formPerm
private def tw : Perm (Fin 6) := [0,5].formPerm * [1,4].formPerm * [2,3].formPerm
private def ts (e : Fin 6) : Option (Fin 2) := [none,some 0,some 1,none,some 1,some 0][e.val]!
private def tf (e : Fin 6) : Option (Fin 2) := [none,some 0,some 1,some 1,some 0,none][e.val]!

set_option maxRecDepth 100000 in
def baseMap : Piece (Fin 12) (Fin 4) baseFace where
  black := bb
  white := bw
  slot := (finProdFinEquiv (m := 4) (n := 3)).symm
  source := bs
  face := bf
  mark := 0
  mark_vertex := by decide
  mark_face := by decide
  slot_next := by decide
  slot_source := by decide
  white_cycles := of_walks (n := 4) (by decide) (by decide) (by decide)
  rotations := of_walks (n := 5) (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
def blockMap : Piece (Fin 6) (Fin 2) blockFace where
  black := tb
  white := tw
  slot := (finProdFinEquiv (m := 2) (n := 3)).symm
  source := ts
  face := tf
  mark := 0
  mark_vertex := by decide
  mark_face := by decide
  slot_next := by decide
  slot_source := by decide
  white_cycles := of_walks (n := 3) (by decide) (by decide) (by decide)
  rotations := of_walks (n := 3) (by decide) (by decide) (by decide)

def edges : ℕ → Type | 0 => Fin 12 | k+1 => edges k ⊕ Fin 6

instance (k : ℕ) : Fintype (edges k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 12))
  | succ k ih => exact inferInstanceAs (Fintype (edges k ⊕ Fin 6))

instance (k : ℕ) : DecidableEq (edges k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq (Fin 12))
  | succ k ih => exact inferInstanceAs (DecidableEq (edges k ⊕ Fin 6))

/-- The explicit cellular rotation system for every one-point union. -/
def surface : (k : ℕ) → Piece (edges k) (vertices k) (blackFace k)
  | 0 => baseMap
  | k+1 => (surface k).wedge blockMap

theorem edge_count (k : ℕ) : Nat.card (edges k) = 12+6*k := by
  induction k with
  | zero => exact Nat.card_fin 12
  | succ k ih =>
    change Nat.card (edges k ⊕ Fin 6) = _
    rw [Nat.card_sum,ih,Nat.card_fin]; omega

/-- The faces are indexed by black triangles and by white cycles. The latter
have the same count as the vertices, including the exterior face. -/
theorem euler_characteristic (k : ℕ) :
    (Nat.card (Option (vertices k)) : ℤ) - Nat.card (edges k) +
      (Nat.card (vertices k) + Nat.card (Option (vertices k)) : ℤ) = 2 := by
  rw [edge_count,black_face_count,vertex_count]
  push_cast
  ring


private theorem corner_arc {V : Type} (t : Triangle V) (x y : Option V) :
    t.arc x y ↔ ∃ j : Fin 3, corner t j = x ∧ corner t (j+1) = y := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,rfl,rfl⟩
  · rintro ⟨j,rfl,rfl⟩
    fin_cases j
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem Piece.triangle_arcs {E V : Type} {faces : V → Triangle V} (M : Piece E V faces)
    (i : V) (x y : Option V) : (faces i).arc x y ↔ ∃ e, (M.slot e).1 = i ∧
    M.source e = x ∧ M.source (M.black e) = y := by
  rw [corner_arc]
  constructor
  · rintro ⟨j,hj,hj'⟩
    refine ⟨M.slot.symm (i,j),by simp,?_,?_⟩
    · simpa [M.slot_source] using hj
    · simpa [M.slot_source,M.slot_next] using hj'
  · rintro ⟨e,he,hx,hy⟩
    refine ⟨(M.slot e).2,?_,?_⟩
    · simpa [M.slot_source,he] using hx
    · simpa [M.slot_source,M.slot_next,he] using hy

/-- The nonroot parent edges of the tree enumerator are exactly the edges
of this cellular map, with the same orientation. -/
theorem parent_arcs (k : ℕ) (x : vertices k) (p : Option (vertices k)) :
    family k x p ↔ ∃ e, (surface k).source e = p ∧
      (surface k).source ((surface k).black e) = some x := by
  rw [family_arcs]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨e,_,h⟩ := ((surface k).triangle_arcs _ _ _).mp hi
    exact ⟨e,h⟩
  · rintro ⟨e,he⟩
    exact ⟨_,((surface k).triangle_arcs _ _ _).mpr ⟨e,rfl,he⟩⟩

/-- Connectedness of the permutation map: a predicate invariant under both
face successors is constant on all edges. -/
def Connected {E : Type} (p q : Perm E) : Prop :=
  ∀ P : E → Prop, (∀ e, P (p e) ↔ P e) → (∀ e, P (q e) ↔ P e) →
    ∀ x y, P x ↔ P y

private def reachable {E : Type} [DecidableEq E] (p q : Perm E) :
    ℕ → E → E → Bool
  | 0, x, y => decide (x=y)
  | n+1, x, y => reachable p q n x y || reachable p q n (p x) y || reachable p q n (q x) y

private lemma reachable_related {E : Type} [DecidableEq E] {p q : Perm E} (P : E → Prop)
    (hp : ∀ e, P (p e) ↔ P e) (hq : ∀ e, P (q e) ↔ P e) (n : ℕ) (x y : E)
    (h : reachable p q n x y = true) : P x ↔ P y := by
  induction n generalizing x with
  | zero =>
    have eq : x=y := of_decide_eq_true h
    rw [eq]
  | succ n ih =>
    simp only [reachable,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ih _ h
    · exact (hp _).symm.trans (ih _ h)
    · exact (hq _).symm.trans (ih _ h)

private lemma base_connected : Connected bb bw := by
  have hit : ∀ y, reachable bb bw 5 0 y = true := by decide
  intro P pb pw x y
  exact (reachable_related P pb pw 5 0 x (hit x)).symm.trans (reachable_related P pb pw 5 0 y (hit y))

private lemma block_connected : Connected tb tw := by
  have hit : ∀ y, reachable tb tw 4 0 y = true := by decide
  intro P pb pw x y
  exact (reachable_related P pb pw 4 0 x (hit x)).symm.trans (reachable_related P pb pw 4 0 y (hit y))

private lemma connected_splice {E F : Type} [Finite E] [Finite F] [DecidableEq E] [DecidableEq F]
    {p w : Perm E} {q v : Perm F} (a : E) (b : F) (hp : Connected p w) (hq : Connected q v) :
    Connected (p.sumCongr q) (splice a b w v) := by
  intro P H K
  have left := one_exception w a (fun x => P (.inl x)) (by
    intro x hx; simpa [splice,Equiv.swap_apply_def,hx] using K (.inl x))
  have right := one_exception v b (fun x => P (.inr x)) (by
    intro x hx; simpa [splice,Equiv.swap_apply_def,hx] using K (.inr x))
  have l := hp (fun x => P (.inl x)) (fun e => H (.inl e)) left
  have r := hq (fun x => P (.inr x)) (fun e => H (.inr e)) right
  have cross : P (.inl a) ↔ P (.inr b) := by
    have hh := K (.inl (w.symm a))
    have hs := left (w.symm a)
    simpa [splice] using hs.trans hh.symm
  rintro (x|x) (y|y)
  · exact l x y
  · exact (l x a).trans (cross.trans (r b y))
  · exact (r x b).trans (cross.symm.trans (l a y))
  · exact r x y

theorem connected_family (k : ℕ) : Connected (surface k).black (surface k).white := by
  induction k with
  | zero => exact base_connected
  | succ k ih => exact connected_splice _ _ ih block_connected

/-- The cycles of the local rotation are individual vertices; the cycles of
the white permutation are individual white faces. Every arc belongs to one
of each, because the successors are permutations. -/
theorem family_cycles (k : ℕ) (x y : edges k) :
    (((surface k).white * (surface k).black⁻¹).SameCycle x y ↔
      (surface k).source x = (surface k).source y) ∧
    ((surface k).white.SameCycle x y ↔ (surface k).face x = (surface k).face y) :=
  ⟨(surface k).rotations.sameCycle_iff _ _,(surface k).white_cycles.sameCycle_iff _ _⟩


theorem Piece.black_cycles {E V : Type} {faces : V → Triangle V} (M : Piece E V faces) :
    Cycles M.black (fun e => (M.slot e).1) := by
  apply of_walks (n := 3)
  · intro l
    exact ⟨M.slot.symm (l,0),by simp⟩
  · intro e; rw [M.slot_next]
  · intro e f he
    have H (j : Fin 3) : M.slot ((M.black^j.val) e) = ((M.slot e).1,(M.slot e).2 + j) := by
      fin_cases j
      · change M.slot ((M.black^0) e) = ((M.slot e).1,(M.slot e).2+0)
        simp
      · change M.slot ((M.black^1) e) = ((M.slot e).1,(M.slot e).2+1)
        simpa using M.slot_next e
      · change M.slot ((M.black^2) e) = ((M.slot e).1,(M.slot e).2+2)
        rw [pow_two,Perm.mul_apply,M.slot_next,M.slot_next]
        simp [add_assoc]
    let d := (M.slot f).2 - (M.slot e).2
    refine ⟨d,M.slot.injective ?_⟩
    rw [H]
    apply Prod.ext
    · exact he
    · simp [d]

private def NoParallel {E V : Type} (p : Perm E) (s : E → Option V) : Prop :=
  ∀ e f, s e = s f → s (p e) = s (p f) → e=f

private lemma no_loop {E V : Type} {faces : V → Triangle V} (M : Piece E V faces)
    (proper : ∀ i, (faces i).proper) (e : E) : M.source e ≠ M.source (M.black e) := by
  rw [M.slot_source e,M.slot_source (M.black e),M.slot_next]
  have h := proper (M.slot e).1
  generalize (M.slot e).2 = j
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private lemma zero_cross {E F V U : Type} {l : E → Option V} {r : F → Option U} (x : E) (y : F)
    (h : jointLabel l r (.inl x) = jointLabel l r (.inr y)) : l x = none ∧ r y = none := by
  cases hx : l x <;> cases hy : r y <;> simp_all [jointLabel]

/-- In particular, arcs represented by a possible parent in the enumeration
carry no hidden multiplicity. Opposite arcs may bound a white bigon. -/
theorem directed_edges_unique (k : ℕ) :
    ∀ e f, (surface k).source e = (surface k).source f →
      (surface k).source ((surface k).black e) = (surface k).source ((surface k).black f) → e=f := by
  change NoParallel (surface k).black (surface k).source
  induction k with
  | zero => change NoParallel bb bs; unfold NoParallel; decide
  | succ k ih =>
    let A := surface k
    have block : NoParallel tb ts := by unfold NoParallel; decide
    have cross (e : edges k) (f : Fin 6)
        (hs : jointLabel A.source ts (.inl e) = jointLabel A.source ts (.inr f))
        (ht : jointLabel A.source ts (.inl (A.black e)) = jointLabel A.source ts (.inr (tb f))) :
        False := by
      exact no_loop A (nondegenerate_black_faces k) e
        ((zero_cross _ _ hs).1.trans (zero_cross _ _ ht).1.symm)
    rintro (e|e) (f|f) hs ht
    · exact congrArg Sum.inl (ih _ _ (map_left_inj.mp hs) (map_left_inj.mp ht))
    · exact (cross _ _ hs ht).elim
    · exact (cross _ _ hs.symm ht.symm).elim
    · exact congrArg Sum.inr (block _ _ (map_right_inj.mp hs) (map_right_inj.mp ht))

/-- All four cardinalities of the connected cellular maps, with the
arborescence count for the directed edges identified in `parent_arcs`. -/
theorem family_counts (k : ℕ) :
    Nat.card (Option (vertices k)) = 5+2*k ∧ Nat.card (edges k) = 12+6*k ∧
    Nat.card (vertices k) = 4+2*k ∧ Nat.card (Tree (family k)) = 16*3^k :=
  ⟨vertex_count k,edge_count k,black_face_count k,outward_trees k⟩

end MOResearchNotes.CheckerboardEmbedding
