import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Basic

/-!
# Ordering exits by their limiting heights

The pathwise part of the strip argument. No probability space is fixed here.
Horizontal and vertical path support are hypotheses, as are two precise forms of
planar separation. The order of heights is a conclusion.
-/

open Set Filter Topology

namespace BrownianGeometry

variable {X : Type*} [TopologicalSpace X]

/-- Every open band about the limiting height contains a tail ending at x.
The height at x need not be defined by continuity. -/
def Landing (Ω C : Set X) (v : X → ℝ) (x : X) (h : ℝ) : Prop :=
  x ∈ C ∧ ∀ J : Set ℝ, IsOpen J → h ∈ J →
    ∃ p ∈ Ω, v p ∈ J ∧ JoinedIn (insert x (Ω ∩ v ⁻¹' J)) x p

/-- A stopped path, parametrized backwards from its endpoint, supplies a landing. -/
theorem landing_of_limit {Ω C : Set X} {v : X → ℝ} {x : X} {h : ℝ}
    (hx : x ∈ C) {γ : ℝ → X} (hγ : ContinuousOn γ unitInterval)
    (h₀ : γ 0 = x) (hi : MapsTo γ (Ioc 0 1) Ω)
    (hv : Tendsto (v ∘ γ) (𝓝[>] 0) (𝓝 h)) : Landing Ω C v x h := by
  refine ⟨hx, fun J hJ hmem ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hv (hJ.mem_nhds hmem))
  have hd' : 0 < d := hd
  let b := min d 1
  have hb : 0 < b := lt_min hd' zero_lt_one
  have hb' : b ≤ 1 := min_le_right d 1
  refine ⟨γ b, hi ⟨hb, hb'⟩, he ⟨hb, min_le_left _ _⟩, ?_⟩
  have hbt : MapsTo (fun t ↦ b * t) unitInterval unitInterval :=
    fun _ ht ↦ ⟨mul_nonneg hb.le ht.1, (mul_le_of_le_one_right hb.le ht.2).trans hb'⟩
  apply JoinedIn.ofLine (hγ.comp (continuous_const.mul continuous_id).continuousOn hbt)
  · simpa only [Function.comp_apply, id_eq, mul_zero] using h₀
  · simp
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, h₀]
  exact mem_insert_of_mem _ ⟨hi ⟨mul_pos hb h, (hbt ht).2⟩,
    he ⟨mul_pos hb h, (mul_le_of_le_one_right hb.le ht.2).trans (min_le_left _ _)⟩⟩

/-- Reparametrize a forward path stopped at a finite positive exit time.
The sample path is continuous at the exit, but only a one-sided limit is
required for its height. -/
theorem landing_at_exit {Ω C : Set X} {v : X → ℝ} {γ : ℝ → X} {T h : ℝ}
    (ht : 0 < T) (hc : ContinuousOn γ (Icc 0 T)) (hi : MapsTo γ (Ico 0 T) Ω)
    (hx : γ T ∈ C) (hv : Tendsto (v ∘ γ) (𝓝[<] T) (𝓝 h)) :
    Landing Ω C v (γ T) h := by
  let r : ℝ → ℝ := fun t ↦ T - T * t
  have cr : Continuous r := continuous_const.sub (continuous_const.mul continuous_id)
  have h₀ : r 0 = T := by simp [r]
  have low {t : ℝ} (h : t ≤ 1) : 0 ≤ r t :=
    sub_nonneg.mpr (mul_le_of_le_one_right ht.le h)
  have high {t : ℝ} (h : 0 < t) : r t < T := sub_lt_self _ (mul_pos ht h)
  have sub : MapsTo r unitInterval (Icc 0 T) :=
    fun _ h ↦ ⟨low h.2, sub_le_self _ (mul_nonneg ht.le h.1)⟩
  have lim : Tendsto r (𝓝[>] 0) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [h₀] using (cr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · exact (eventually_mem_nhdsWithin).mono fun _ h ↦ high h
  exact landing_of_limit hx (hc.comp cr.continuousOn sub) (congrArg γ h₀)
    (fun _ h ↦ hi ⟨low h.2, high h.1⟩) (hv.comp lim)

/-- A fresh path can reach the specified wall inside any given open band.
The endpoint can be chosen to avoid a finite set. -/
def HorizontalSupport (Ω A : Set X) (v : X → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ J : Set ℝ, IsOpen J → v p ∈ J →
    ∀ F : Set X, F.Finite → ∃ a ∈ A, a ∉ F ∧ JoinedIn (insert a (Ω ∩ v ⁻¹' J)) p a

/-- A vertical tube from p can be followed to arbitrary finite heights. -/
def VerticalSupport (Ω : Set X) (u v : X → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ l r c M : ℝ, 0 < l → l < u p → u p < r → r < 1 → c < v p →
    ∃ q, M < v q ∧ JoinedIn {x | x ∈ Ω ∧ u x ∈ Icc l r ∧ c < v x} p q

/-- The body is a set in the open domain containing a crossing except at its ends.
This formulation does not require the sample path itself to be simple. -/
structure Bridge (Ω C A : Set X) where
  left : X
  right : X
  onLeft : left ∈ C
  onRight : right ∈ A
  body : Set X
  inside : body ⊆ Ω
  crosses : JoinedIn (insert left (insert right body)) left right

variable {Ω C A : Set X} {u v pos : X → ℝ}

/-- The two paths are disjoint in the domain and have distinct endpoints on each wall. -/
def Bridge.Apart (a b : Bridge Ω C A) : Prop :=
  a.left ≠ b.left ∧ a.right ≠ b.right ∧ Disjoint a.body b.body

theorem Bridge.Apart.symm {a b : Bridge Ω C A} (h : a.Apart b) : b.Apart a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The two outer crossings bound an open region containing a point of the middle
one. Its closure can meet the boundary only on the marked open arcs. -/
def Separates (Ω C A : Set X) (pos : X → ℝ) : Prop :=
  ∀ a b d : Bridge Ω C A, a.Apart b → a.Apart d → b.Apart d →
    pos a.left < pos b.left → pos b.left < pos d.left →
    ∃ R : Set X, IsOpen R ∧ IsCompact (closure R) ∧ closure R ⊆ Ω ∪ (C ∪ A) ∧
      frontier R ∩ Ω ⊆ a.body ∪ d.body ∧ (R ∩ b.body).Nonempty

/-- Coordinates on both walls increase from bottom to top. The induced boundary
orientations are therefore opposite. -/
def Aligned (Ω C A : Set X) (pos : X → ℝ) : Prop :=
  ∀ a b : Bridge Ω C A, a.Apart b →
    (pos a.left < pos b.left ↔ pos a.right < pos b.right)

/-- Inputs to the deterministic argument. The function u includes its wall values.
Only the values of v in Ω enter the hypotheses. -/
structure BandGeometry (Ω C A : Set X) (u v pos : X → ℝ) : Prop where
  strip : ∀ p ∈ Ω, u p ∈ Ioo (0 : ℝ) 1
  horizontal : ContinuousOn u (Ω ∪ (C ∪ A))
  leftWall : ∀ p ∈ C, u p = 0
  rightWall : ∀ p ∈ A, u p = 1
  height : ContinuousOn v Ω
  acrossC : HorizontalSupport Ω C v
  acrossA : HorizontalSupport Ω A v
  up : VerticalSupport Ω u v
  down : VerticalSupport Ω u (-v)
  separation : Separates Ω C A pos
  aligned : Aligned Ω C A pos
  leftPos : InjOn pos C

/-- An interior path from R avoiding the outer crossings stays in R. -/
theorem confined {R F D : Set X} {p q : X} (hR : IsOpen R) (hp : p ∈ R)
    (edge : frontier R ∩ Ω ⊆ F) (inside : D ⊆ Ω) (avoids : Disjoint D F)
    (path : JoinedIn D p q) : q ∈ R := by
  obtain ⟨γ, hγ⟩ := path
  have sub : range γ ⊆ R ∪ (closure R)ᶜ := by
    rintro _ ⟨t, rfl⟩
    by_cases h : γ t ∈ R
    · exact Or.inl h
    refine Or.inr fun hx ↦ disjoint_left.mp avoids (hγ t) (edge ⟨?_, inside (hγ t)⟩)
    rw [hR.frontier_eq]
    exact ⟨hx, h⟩
  exact (isPreconnected_range γ.continuous).subset_left_of_subset_union hR
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ h h' ↦ h' (subset_closure h))
    sub ⟨p, ⟨0, γ.source⟩, hp⟩ ⟨1, γ.target⟩

/-- The obstruction to the highest band. The two vertical walls are the only
places at which u could reach 0 or 1. Restricting its range cuts out a compact
set on which the possible heights are bounded. -/
theorem BandGeometry.no_escape (g : BandGeometry Ω C A u v pos)
    {R F : Set X} (hR : IsOpen R) (hK : IsCompact (closure R))
    (hsub : closure R ⊆ Ω ∪ (C ∪ A)) (edge : frontier R ∩ Ω ⊆ F)
    {p : X} (hp : p ∈ R) (hΩ : p ∈ Ω)
    {w : X → ℝ} (hc : ContinuousOn w Ω) (climb : VerticalSupport Ω u w)
    {c : ℝ} (above : c < w p) (below : ∀ x ∈ F, w x ≤ c) : False := by
  obtain ⟨l, hl, hpl⟩ := exists_between (g.strip p hΩ).1
  obtain ⟨r, hpr, hr⟩ := exists_between (g.strip p hΩ).2
  let K := closure R ∩ u ⁻¹' Icc l r
  have compact : IsCompact K := by
    refine hK.of_isClosed_subset ?_ inter_subset_left
    exact (g.horizontal.mono hsub).preimage_isClosed_of_isClosed isClosed_closure isClosed_Icc
  have sub : K ⊆ Ω := by
    rintro x ⟨hx, hI⟩
    rcases hsub hx with h | h | h
    · exact h
    · exact ((g.leftWall _ h).not_gt (hl.trans_le hI.1)).elim
    · exact ((g.rightWall _ h).not_lt (hI.2.trans_lt hr)).elim
  obtain ⟨z, _, hmax⟩ := compact.exists_isMaxOn
    ⟨p, subset_closure hp, hpl.le, hpr.le⟩ (hc.mono sub)
  obtain ⟨q, hq, path⟩ := climb p hΩ l r c (w z) hl hpl hpr hr above
  have hqR := confined hR hp edge (fun _ hx ↦ hx.1)
    (disjoint_left.mpr fun _ hx hx' ↦ (below _ hx').not_gt hx.2.2) path
  exact hq.not_ge (hmax (a := q) ⟨subset_closure hqR, path.target_mem.2.1⟩)

/-- For a finite set of observed heights, keep each point strictly closer to
its own height than to any of the others. -/
private def band (s : Set ℝ) (a : ℝ) :=
  ⋂ b ∈ s \ {a}, {z : ℝ | |z - a| < |z - b|}

private theorem band_open {s : Set ℝ} (hs : s.Finite) (a : ℝ) : IsOpen (band s a) :=
  hs.diff.isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_id.sub continuous_const).abs (continuous_id.sub continuous_const).abs

private theorem mem_band (s : Set ℝ) (a : ℝ) : a ∈ band s a := by
  refine mem_iInter₂.mpr fun b hb ↦ ?_
  change |a - a| < |a - b|
  simpa only [sub_self, abs_zero] using abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hb.2))

private def BandAt (s : Set ℝ) (v : X → ℝ) (a : ℝ) (P : Bridge Ω C A) : Prop :=
  a ∈ s ∧ MapsTo v P.body (band s a)

variable {s : Set ℝ} {a b c d : ℝ} {P Q R S : Bridge Ω C A}

private theorem BandAt.lt_mid (ha : BandAt s v a P) (hb : BandAt s v b Q)
    (hab : a < b) {p : X} (hp : p ∈ P.body) : v p < (a + b) / 2 := by
  have h : |v p - a| < |v p - b| := mem_iInter₂.mp (ha.2 hp) b ⟨hb.1, hab.ne'⟩
  rcases lt_abs.mp h with h | h <;> linarith [le_abs_self (v p - a)]

private theorem BandAt.mid_lt (ha : BandAt s v a P) (hb : BandAt s v b Q)
    (hab : a < b) {q : X} (hq : q ∈ Q.body) : (a + b) / 2 < v q := by
  have h : |v q - b| < |v q - a| := mem_iInter₂.mp (hb.2 hq) a ⟨ha.1, hab.ne⟩
  rcases lt_abs.mp h with h | h <;> linarith [neg_le_abs (v q - b)]

private theorem BandAt.apart (ha : BandAt s v a P) (hb : BandAt s v b Q)
    (hab : a ≠ b) (hL : P.left ≠ Q.left) (hR : P.right ≠ Q.right) : P.Apart Q := by
  refine ⟨hL, hR, disjoint_left.mpr fun p hp hq ↦ ?_⟩
  have h : |v p - a| < |v p - b| := mem_iInter₂.mp (ha.2 hp) b ⟨hb.1, hab.symm⟩
  exact h.not_gt (mem_iInter₂.mp (hb.2 hq) a ⟨ha.1, hab⟩)

/-- Extend the tail to the other wall, keeping it in its own open band.
Only the extension has to miss the previously chosen endpoints. -/
private theorem Landing.complete {x : X} (hx : Landing Ω C v x a)
    (crossing : HorizontalSupport Ω A v) (hs : s.Finite) (ha : a ∈ s)
    (F : Set X) (hF : F.Finite) :
    ∃ P : Bridge Ω C A, P.left = x ∧ P.right ∉ F ∧ BandAt s v a P := by
  obtain ⟨p, hp, hv, tail⟩ := hx.2 _ (band_open hs a) (mem_band s a)
  obtain ⟨y, hy, fresh, ext⟩ := crossing p hp _ (band_open hs a) hv F hF
  let body := Ω ∩ v ⁻¹' band s a
  have path : JoinedIn (insert x (insert y body)) x y :=
    (tail.mono (insert_subset_insert (subset_insert y body))).trans
      (ext.mono (subset_insert x _))
  exact ⟨⟨x, y, hx.1, hy, body, inter_subset_left, path⟩, rfl, fresh, ha, fun _ h ↦ h.2⟩

private theorem Landing.complete_right {x : X} (hx : Landing Ω A v x a)
    (crossing : HorizontalSupport Ω C v) (hs : s.Finite) (ha : a ∈ s)
    (F : Set X) (hF : F.Finite) :
    ∃ P : Bridge Ω C A, P.right = x ∧ P.left ∉ F ∧ BandAt s v a P := by
  obtain ⟨P, hx, hf, hb⟩ := hx.complete crossing hs ha F hF
  have path := P.crosses.symm
  rw [insert_comm] at path
  exact ⟨⟨P.right, P.left, P.onRight, P.onLeft, P.body, P.inside, path⟩, hx, hf, hb⟩

/-- The middle crossing cannot have the highest band, since we could then
escape upwards. A downward escape rules out the lowest band. -/
private theorem BandGeometry.bridge_between (g : BandGeometry Ω C A u v pos)
    (ha : BandAt s v a P) (hb : BandAt s v b Q) (hd : BandAt s v d R)
    (hPQ : P.Apart Q) (hPR : P.Apart R) (hQR : Q.Apart R)
    (hxy : pos P.left < pos Q.left) (hyz : pos Q.left < pos R.left)
    (hab : a ≠ b) (hbd : b ≠ d) :
    (a < b ∧ b < d) ∨ (d < b ∧ b < a) := by
  obtain ⟨U, hU, hK, hsub, hedge, p, hp, hQ⟩ := g.separation P Q R hPQ hPR hQR hxy hyz
  rcases lt_or_gt_of_ne hab with ab | ba <;> rcases lt_or_gt_of_ne hbd with bd | db
  · exact Or.inl ⟨ab, bd⟩
  · have high := max_lt (ha.mid_lt hb ab hQ) (hd.mid_lt hb db hQ)
    refine (g.no_escape hU hK hsub hedge hp (Q.inside hQ) g.height g.up high ?_).elim
    rintro x (h | h)
    · exact (ha.lt_mid hb ab h).le.trans (le_max_left _ _)
    · exact (hd.lt_mid hb db h).le.trans (le_max_right _ _)
  · have low := max_lt (neg_lt_neg (hb.lt_mid ha ba hQ)) (neg_lt_neg (hb.lt_mid hd bd hQ))
    refine (g.no_escape hU hK hsub hedge hp (Q.inside hQ) g.height.neg g.down low ?_).elim
    rintro x (h | h)
    · exact (neg_lt_neg (hb.mid_lt ha ba h)).le.trans (le_max_left _ _)
    · exact (neg_lt_neg (hb.mid_lt hd bd h)).le.trans (le_max_right _ _)
  · exact Or.inr ⟨db, ba⟩

/-- On one wall, three distinct limiting heights occur in boundary order or
in reverse boundary order. The order follows from separation and path support. -/
theorem BandGeometry.landing_between (g : BandGeometry Ω C A u v pos)
    {x y z : X} {a b d : ℝ}
    (hx : Landing Ω C v x a) (hy : Landing Ω C v y b) (hz : Landing Ω C v z d)
    (hxy : pos x < pos y) (hyz : pos y < pos z)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (a < b ∧ b < d) ∨ (d < b ∧ b < a) := by
  let s : Set ℝ := {a, b, d}
  have hs : s.Finite := ((finite_singleton d).insert b).insert a
  obtain ⟨P, rfl, _, ha⟩ := hx.complete g.acrossA hs (by simp [s]) ∅ finite_empty
  obtain ⟨Q, rfl, hf, hb⟩ := hy.complete g.acrossA hs (by simp [s])
    {P.right} (finite_singleton _)
  obtain ⟨R, rfl, hF, hd⟩ := hz.complete g.acrossA hs (by simp [s])
    {P.right, Q.right} ((finite_singleton _).insert _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hf hF
  exact g.bridge_between ha hb hd
    (ha.apart hb hab (ne_of_apply_ne pos hxy.ne) (Ne.symm hf))
    (ha.apart hd had (ne_of_apply_ne pos (hxy.trans hyz).ne) (Ne.symm hF.1))
    (hb.apart hd hbd (ne_of_apply_ne pos hyz.ne) (Ne.symm hF.2)) hxy hyz hab hbd

/-- Once an increasing pair is fixed, no disjoint pair can be decreasing.
In each case use the earlier of the two left endpoints as the first point
of two triples. -/
private theorem BandGeometry.compare_four (g : BandGeometry Ω C A u v pos)
    (ha : BandAt s v a P) (hb : BandAt s v b Q) (hc : BandAt s v c R) (hd : BandAt s v d S)
    (hPQ : P.Apart Q) (hPR : P.Apart R) (hPS : P.Apart S)
    (hQR : Q.Apart R) (hQS : Q.Apart S) (hRS : R.Apart S)
    (hxy : pos P.left < pos Q.left) (hab : a < b)
    (hzw : pos R.left < pos S.left) (hcd : c ≠ d)
    (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) : c < d := by
  have cmp : ∀ {U V : Bridge Ω C A}, U.Apart V →
      pos U.left < pos V.left ∨ pos V.left < pos U.left :=
    fun {U V} h ↦ lt_or_gt_of_ne fun e ↦ h.1 (g.leftPos U.onLeft V.onLeft e)
  refine (lt_or_gt_of_ne hcd).resolve_right fun hdc ↦ ?_
  rcases cmp hPR with xz | zx
  · have ca := ((g.bridge_between ha hc hd hPR hPS hRS xz hzw hac hcd).resolve_left
      fun h ↦ hdc.not_gt h.2).2
    rcases cmp hQR with yz | zy
    · rcases g.bridge_between ha hb hc hPQ hPR hQR hxy yz hab.ne hbc with h | h
      · exact ca.not_gt (hab.trans h.2)
      · exact hab.not_gt h.2
    · rcases g.bridge_between ha hc hb hPR hPQ hQR.symm xz zy hac hbc.symm with h | h
      · exact ca.not_gt h.1
      · exact hab.not_gt (h.1.trans h.2)
  · have ca := ((g.bridge_between hc ha hb hPR.symm hQR.symm hPQ zx hxy hac.symm hab.ne).resolve_right
      fun h ↦ hab.not_gt h.1).1
    have cb := ca.trans hab
    rcases cmp hQS with yw | wy
    · rcases g.bridge_between hc hb hd hQR.symm hRS hQS (zx.trans hxy) yw hbc.symm hbd with h | h
      · exact hdc.not_gt (h.1.trans h.2)
      · exact cb.not_gt h.2
    · rcases g.bridge_between hc hd hb hRS hQR.symm hQS.symm hzw wy hcd hbd.symm with h | h
      · exact hdc.not_gt h.1
      · exact cb.not_gt (h.1.trans h.2)

/-- Two ordered reference exits determine the order of every further pair
on the same wall, provided the four heights and four exits are distinct. -/
theorem BandGeometry.same_wall_order (g : BandGeometry Ω C A u v pos)
    {x y z w : X} {a b c d : ℝ}
    (hx : Landing Ω C v x a) (hy : Landing Ω C v y b)
    (hz : Landing Ω C v z c) (hw : Landing Ω C v w d)
    (hxy : pos x < pos y) (hab : a < b)
    (hzw : pos z < pos w) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) : c < d := by
  let s : Set ℝ := {a, b, c, d}
  have hs : s.Finite := (((finite_singleton d).insert c).insert b).insert a
  obtain ⟨P, rfl, _, ha⟩ := hx.complete g.acrossA hs (by simp [s]) ∅ finite_empty
  obtain ⟨Q, rfl, hQ, hb⟩ := hy.complete g.acrossA hs (by simp [s])
    {P.right} (finite_singleton _)
  obtain ⟨R, rfl, hR, hc⟩ := hz.complete g.acrossA hs (by simp [s])
    {P.right, Q.right} ((finite_singleton _).insert _)
  obtain ⟨S, rfl, hS, hd⟩ := hw.complete g.acrossA hs (by simp [s])
    {P.right, Q.right, R.right} (((finite_singleton _).insert _).insert _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hQ hR hS
  exact g.compare_four ha hb hc hd
    (ha.apart hb hab.ne (ne_of_apply_ne pos hxy.ne) (Ne.symm hQ))
    (ha.apart hc hac hxz (Ne.symm hR.1))
    (ha.apart hd had hxw (Ne.symm hS.1))
    (hb.apart hc hbc hyz (Ne.symm hR.2))
    (hb.apart hd hbd hyw (Ne.symm hS.2.1))
    (hc.apart hd hcd (ne_of_apply_ne pos hzw.ne) (Ne.symm hS.2.2))
    hxy hab hzw hcd hac hbc hbd

/-- Completing all four paths in disjoint bands transfers the same choice
of order to the opposite wall. -/
theorem BandGeometry.other_wall_order (g : BandGeometry Ω C A u v pos)
    {x y z w : X} {a b c d : ℝ}
    (hx : Landing Ω C v x a) (hy : Landing Ω C v y b)
    (hz : Landing Ω A v z c) (hw : Landing Ω A v w d)
    (hxy : pos x < pos y) (hab : a < b)
    (hzw : pos z < pos w) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : c < d := by
  let s : Set ℝ := {a, b, c, d}
  have hs : s.Finite := (((finite_singleton d).insert c).insert b).insert a
  obtain ⟨P, rfl, hP, ha⟩ := hx.complete g.acrossA hs (by simp [s])
    {z, w} ((finite_singleton _).insert _)
  obtain ⟨Q, rfl, hQ, hb⟩ := hy.complete g.acrossA hs (by simp [s])
    {z, w, P.right} (((finite_singleton _).insert _).insert _)
  obtain ⟨R, rfl, hR, hc⟩ := hz.complete_right g.acrossC hs (by simp [s])
    {P.left, Q.left} ((finite_singleton _).insert _)
  obtain ⟨S, rfl, hS, hd⟩ := hw.complete_right g.acrossC hs (by simp [s])
    {P.left, Q.left, R.left} (((finite_singleton _).insert _).insert _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hP hQ hR hS
  have hrs := hc.apart hd hcd (Ne.symm hS.2.2) (ne_of_apply_ne pos hzw.ne)
  exact g.compare_four ha hb hc hd
    (ha.apart hb hab.ne (ne_of_apply_ne pos hxy.ne) (Ne.symm hQ.2.2))
    (ha.apart hc hac (Ne.symm hR.1) hP.1)
    (ha.apart hd had (Ne.symm hS.1) hP.2)
    (hb.apart hc hbc (Ne.symm hR.2) hQ.1)
    (hb.apart hd hbd (Ne.symm hS.2.1) hQ.2.1)
    hrs hxy hab ((g.aligned R S hrs).mpr hzw) hcd hac hbc hbd

/-- The triple statement on the right wall uses the same separation lemma,
since disjoint bridges meet the two walls in corresponding orders. -/
theorem BandGeometry.landing_between_right (g : BandGeometry Ω C A u v pos)
    {x y z : X} {a b d : ℝ}
    (hx : Landing Ω A v x a) (hy : Landing Ω A v y b) (hz : Landing Ω A v z d)
    (hxy : pos x < pos y) (hyz : pos y < pos z)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    (a < b ∧ b < d) ∨ (d < b ∧ b < a) := by
  let s : Set ℝ := {a, b, d}
  have hs : s.Finite := ((finite_singleton d).insert b).insert a
  obtain ⟨P, rfl, _, ha⟩ := hx.complete_right g.acrossC hs (by simp [s]) ∅ finite_empty
  obtain ⟨Q, rfl, hf, hb⟩ := hy.complete_right g.acrossC hs (by simp [s])
    {P.left} (finite_singleton _)
  obtain ⟨R, rfl, hF, hd⟩ := hz.complete_right g.acrossC hs (by simp [s])
    {P.left, Q.left} ((finite_singleton _).insert _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hf hF
  have pq := ha.apart hb hab (Ne.symm hf) (ne_of_apply_ne pos hxy.ne)
  have pr := ha.apart hd had (Ne.symm hF.1) (ne_of_apply_ne pos (hxy.trans hyz).ne)
  have qr := hb.apart hd hbd (Ne.symm hF.2) (ne_of_apply_ne pos hyz.ne)
  exact g.bridge_between ha hb hd pq pr qr
    ((g.aligned P Q pq).mpr hxy) ((g.aligned Q R qr).mpr hyz) hab hbd

/-- The order comparison needed when one of the new paths is an independent
sample from a fixed base point. Both walls use the upward coordinate. -/
theorem BandGeometry.order_iff (g : BandGeometry Ω C A u v pos)
    {x y z w : X} {a b c d : ℝ} {D : Set X} (wall : D = C ∨ D = A)
    (hx : Landing Ω C v x a) (hy : Landing Ω C v y b)
    (hz : Landing Ω D v z c) (hw : Landing Ω D v w d)
    (hxy : pos x < pos y) (hab : a < b)
    (hzw : pos z ≠ pos w) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    pos z < pos w ↔ c < d := by
  constructor
  · intro zw
    rcases wall with rfl | rfl
    · exact g.same_wall_order hx hy hz hw hxy hab zw hcd hac had hbc hbd hxz hxw hyz hyw
    · exact g.other_wall_order hx hy hz hw hxy hab zw hcd hac had hbc hbd
  · intro cd
    refine (lt_or_gt_of_ne hzw).resolve_right fun wz ↦ cd.not_gt ?_
    rcases wall with rfl | rfl
    · exact g.same_wall_order hx hy hw hz hxy hab wz hcd.symm had hac hbd hbc hxw hxz hyw hyz
    · exact g.other_wall_order hx hy hw hz hxy hab wz hcd.symm had hac hbd hbc

/-- Reflection of heights does not change the admissible paths. -/
theorem Landing.reflect {x : X} (hx : Landing Ω C v x a) : Landing Ω C (-v) x (-a) := by
  refine ⟨hx.1, fun J hJ ha ↦ ?_⟩
  exact hx.2 _ (hJ.preimage continuous_neg) ha

theorem HorizontalSupport.reflect (h : HorizontalSupport Ω A v) : HorizontalSupport Ω A (-v) :=
  fun p hp _ hJ ha ↦ h p hp _ (hJ.preimage continuous_neg) ha

theorem BandGeometry.reflect (g : BandGeometry Ω C A u v pos) : BandGeometry Ω C A u (-v) pos :=
  { g with
    height := g.height.neg
    acrossC := g.acrossC.reflect
    acrossA := g.acrossA.reflect
    up := g.down
    down := by simpa only [neg_neg] using g.up }

end BrownianGeometry
