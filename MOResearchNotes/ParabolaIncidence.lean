import MOResearchNotes.ParabolaIntersections
import Mathlib

/-! Incidence bounds for the actual rational crossings of the parabola polygon.
We charge a repeated crossing pair to one of the three pairs in a concurrent
triple. This gives a factor three without an identity for fiber multiplicities. -/
namespace MOResearchNotes.ParabolaIncidence
open MOResearchNotes.ParabolaIntersections
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev Point := ℚ × ℚ
abbrev Chord := ℕ × ℕ

def On (c : Chord) (p : Point) : Prop :=
  (c.1 : ℚ) < p.1 ∧ p.1 < (c.2 : ℚ) ∧ chord (R := ℚ) c.1 c.2 p.1 = p.2

/-- The open segments (a,c) and (b,d) meet at this rational point. -/
def crossing (a b c d : Nat) : Point :=
  let x : ℚ := ((b:ℚ)*d-a*c)/((b:ℚ)+d-a-c)
  (x,chord (R := ℚ) a c x)

theorem crossing_on {a b c d : Nat} (ab : a < b) (bc : b < c) (cd : c < d) :
    On (a,c) (crossing a b c d) ∧ On (b,d) (crossing a b c d) := by
  have h₁ : (a:ℚ) < b := by exact_mod_cast ab
  have h₂ : (b:ℚ) < c := by exact_mod_cast bc
  have h₃ : (c:ℚ) < d := by exact_mod_cast cd
  have hden : 0 < (b:ℚ)+d-a-c := by linarith
  have hleft : (b:ℚ) < ((b:ℚ)*d-a*c)/(b+d-a-c) := by
    apply (lt_div_iff₀ hden).mpr; nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  have hright : ((b:ℚ)*d-a*c)/(b+d-a-c) < c := by
    apply (div_lt_iff₀ hden).mpr; nlinarith [mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₂)]
  simp only [On,crossing]
  refine ⟨⟨lt_trans h₁ hleft, hright,True.intro⟩,⟨hleft,lt_trans hright h₃,?_⟩⟩
  unfold chord; field_simp [ne_of_gt hden]; ring

private theorem product_on {p : Point} {c : Chord} (h : On c p) :
    (p.1-(c.1:ℚ))*((c.2:ℚ)-p.1) = p.2-p.1^2 := by
  rw [← h.2.2]; unfold chord; ring

private theorem right_order {p : Point} {c d : Chord} (hc : On c p) (hd : On d p)
    (h : c.1 < d.1) : c.2 < d.2 := by
  have e := (product_on hc).trans (product_on hd).symm
  have hl : (c.1:ℚ) < d.1 := by exact_mod_cast h
  by_contra! h'
  have hr : (d.2:ℚ) ≤ c.2 := by exact_mod_cast h'
  nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hd.2.1),
    mul_nonneg (sub_nonneg.mpr (le_of_lt hc.1)) (sub_nonneg.mpr hr)]

private theorem left_unique {p : Point} {c d : Chord} (hc : On c p) (hd : On d p)
    (h : c.1 = d.1) : c = d := by
  apply Prod.ext h
  have eq := (product_on hc).trans (product_on hd).symm
  rw [← h] at eq
  have hn : p.1 - (c.1:ℚ) ≠ 0 := ne_of_gt (sub_pos.mpr hc.1)
  have h' := (mul_left_cancel₀ hn eq)
  exact_mod_cast (show (c.2:ℚ) = d.2 by linarith)

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def Four.first (q : Four) : Chord := (q.a,q.c)
def Four.second (q : Four) : Chord := (q.b,q.d)
def Four.point (q : Four) : Point := crossing q.a q.b q.c q.d
def Four.ordered (q : Four) : Prop := q.a < q.b ∧ q.b < q.c ∧ q.c < q.d
def Four.support (q : Four) : Finset ℕ := {q.a,q.b,q.c,q.d}

def ofSet (s : Finset ℕ) (h : s.card = 4) : Four :=
  let e := s.orderEmbOfFin h
  ⟨e 0,e 1,e 2,e 3⟩

theorem sorted_ofSet {s : Finset ℕ} (h : s.card = 4) : (ofSet s h).ordered := by
  let e := s.orderEmbOfFin h
  exact ⟨e.strictMono (show (0:Fin 4)<1 by decide),e.strictMono (show (1:Fin 4)<2 by decide),
    e.strictMono (show (2:Fin 4)<3 by decide)⟩

theorem support_ofSet {s : Finset ℕ} (h : s.card = 4) : (ofSet s h).support = s := by
  apply Eq.trans _ (Finset.image_orderEmbOfFin_univ s h)
  let e := s.orderEmbOfFin h
  change {e 0,e 1,e 2,e 3} = Finset.image e Finset.univ
  have hall : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp [hall]

theorem overlap {q r : Four} (hq : q.ordered) (hr : r.ordered) (hp : r.point=q.point)
    (diff : r ≠ q) : ∃ t, (t = r.first ∨ t = r.second) ∧ t ≠ q.first ∧ t ≠ q.second ∧ On t q.point := by
  obtain ⟨h₁,h₂⟩ := crossing_on hr.1 hr.2.1 hr.2.2
  change On r.first r.point at h₁; change On r.second r.point at h₂
  rw [hp] at h₁ h₂
  by_cases firsts : r.first = q.first ∨ r.first = q.second
  · by_cases seconds : r.second = q.first ∨ r.second = q.second
    · exfalso; apply diff
      obtain ⟨a,b,c,d⟩ := q; obtain ⟨u,v,w,x⟩ := r
      simp only [Four.first,Four.second,Prod.mk.injEq,Four.ordered] at *
      rcases firsts with h|h <;> rcases seconds with e|e <;> rcases h with ⟨h,h'⟩ <;> rcases e with ⟨e,e'⟩ <;> congr 1 <;> omega
    · exact ⟨r.second,Or.inr rfl,fun e => seconds (.inl e),fun e => seconds (.inr e),h₂⟩
  · exact ⟨r.first,Or.inl rfl,fun e => firsts (.inl e),fun e => firsts (.inr e),h₁⟩

private def mkSix (u v w : Chord) : Endpoints := ⟨u.1,v.1,w.1,u.2,v.2,w.2⟩
private theorem validSix {p : Point} {u v w : Chord} (hu : On u p) (hv : On v p) (hw : On w p)
    (uv : u.1 < v.1) (vw : v.1 < w.1) : (mkSix u v w).Ordered ∧ (mkSix u v w).Concurrent := by
  have hgap : w.1 < u.2 := by exact_mod_cast (lt_trans hw.1 hu.2.1)
  exact ⟨⟨uv,vw,hgap,right_order hu hv uv,right_order hv hw vw⟩,
    ⟨p.1,hu.2.2.trans hv.2.2.symm, hu.2.2.trans hw.2.2.symm⟩⟩

def endpointPairs (s : Endpoints) : Finset (Finset ℕ) :=
  {{s.x₀,s.x₁,s.x₃,s.x₄},{s.x₀,s.x₂,s.x₃,s.x₅},{s.x₁,s.x₂,s.x₄,s.x₅}}

theorem repeated_has_six {n : ℕ} {q r : Four} (hq : q.ordered) (hr : r.ordered)
    (hn : q.d < n) (hm : r.d < n) (hp : r.point=q.point) (diff : r ≠ q) :
    ∃ s, s.Ordered ∧ s.Concurrent ∧ s.x₅ < n ∧ q.support ∈ endpointPairs s := by
  obtain ⟨t,ht,ha,hb,hon⟩ := overlap hq hr hp diff
  obtain ⟨u,v⟩ := crossing_on hq.1 hq.2.1 hq.2.2
  change On q.first q.point at u; change On q.second q.point at v
  have htend : t.2 < n := by rcases ht with rfl|rfl; exact lt_trans hr.2.2 hm; exact hm
  have a : t.1 ≠ q.first.1 := fun e => ha (left_unique hon u e)
  have b : t.1 ≠ q.second.1 := fun e => hb (left_unique hon v e)
  have hab : q.first.1 < q.second.1 := hq.1
  rcases lt_or_gt_of_ne a with h|h
  · obtain ⟨ho,hc⟩ := validSix hon u v h hab
    exact ⟨_,ho,hc,hn,by simp [endpointPairs,mkSix,Four.support,Four.first,Four.second]⟩
  · rcases lt_or_gt_of_ne b with h'|h'
    · obtain ⟨ho,hc⟩ := validSix u hon v h h'
      exact ⟨_,ho,hc,hn,by simp [endpointPairs,mkSix,Four.support,Four.first,Four.second]⟩
    · obtain ⟨ho,hc⟩ := validSix u v hon hab h'
      exact ⟨_,ho,hc,htend,by simp [endpointPairs,mkSix,Four.support,Four.first,Four.second]⟩


def quadruples (n : ℕ) := (Finset.range n).powersetCard 4

def hit (s : Finset ℕ) : Point := if h : s.card = 4 then (ofSet s h).point else (0,0)

/-- One point for each distinct proper crossing; finite-set image removes repetitions. -/
def points (n : ℕ) : Finset Point := (quadruples n).image hit

private def boundedSix (n : ℕ) : Finset Endpoints :=
  Finset.univ.image fun f : Fin 6 → Fin n => ⟨f 0,f 1,f 2,f 3,f 4,f 5⟩

private noncomputable def goodSix (n : ℕ) : Finset Endpoints := by
  classical
  exact (boundedSix n).filter (fun s => s.Ordered ∧ s.Concurrent ∧ s.x₅ < n)

private theorem mem_goodSix {n : ℕ} {s : Endpoints} (ho : s.Ordered) (hc : s.Concurrent)
    (hn : s.x₅ < n) : s ∈ goodSix n := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_,ho,hc,hn⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ho
  let f : Fin 6 → Fin n := ![⟨s.x₀,by omega⟩,⟨s.x₁,by omega⟩,⟨s.x₂,by omega⟩,
    ⟨s.x₃,by omega⟩,⟨s.x₄,by omega⟩,⟨s.x₅,hn⟩]
  exact ⟨f,Finset.mem_univ _,rfl⟩

private theorem covered {n : ℕ} {s t : Finset ℕ} (hs : s ∈ quadruples n) (ht : t ∈ quadruples n)
    (same : hit t = hit s) (ne : t ≠ s) : s ∈ (goodSix n).biUnion endpointPairs := by
  classical
  obtain ⟨hsn,hsc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htn,htc⟩ := Finset.mem_powersetCard.mp ht
  rw [hit, dif_pos htc, hit, dif_pos hsc] at same
  have different : ofSet t htc ≠ ofSet s hsc := by
    intro eq
    apply ne
    simpa only [support_ofSet] using congrArg Four.support eq
  have sn : (ofSet s hsc).d < n := Finset.mem_range.mp (hsn (s.orderEmbOfFin_mem hsc 3))
  have tn : (ofSet t htc).d < n := Finset.mem_range.mp (htn (t.orderEmbOfFin_mem htc 3))
  obtain ⟨w,how,hcw,hwn,mem⟩ := repeated_has_six (sorted_ofSet hsc) (sorted_ofSet htc)
    sn tn same different
  exact Finset.mem_biUnion.mpr ⟨w,mem_goodSix how hcw hwn,support_ofSet hsc ▸ mem⟩

/-- No geometric hypotheses or multiplicity identities are assumed. The only
input is a box containing the integral solutions to the Segre equations. -/
theorem actual_deficit (n : ℕ) (box : Finset (Triple × Triple))
    (hbox : ∀ w, admissible n w → w ∈ box) :
    n.choose 4 - (points n).card ≤ 3*n*box.card := by
  classical
  let Q := quadruples n
  let G := Q.filter (fun s => ∀ t ∈ Q, hit t = hit s → t=s)
  have hcov : Q ⊆ G ∪ (goodSix n).biUnion endpointPairs := by
    intro s hs
    by_cases h : ∀ t ∈ Q, hit t = hit s → t=s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,h⟩)
    · push_neg at h
      obtain ⟨t,ht,eq,ne⟩ := h
      exact Finset.mem_union_right _ (covered hs ht eq ne)
  have hg : G.card ≤ (points n).card := by
    have hinj : Set.InjOn hit G := by
      intro s hs t ht eq
      exact ((Finset.mem_filter.mp hs).2 t (Finset.mem_filter.mp ht).1 eq.symm).symm
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have hb : ((goodSix n).biUnion endpointPairs).card ≤ (goodSix n).card*3 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_le_three)
  have hx : (goodSix n).card ≤ n*box.card := six_point_count n _ box
    (fun s hs => (Finset.mem_filter.mp hs).2) hbox
  have h := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hq : Q.card = n.choose 4 := by simp [Q,quadruples]
  rw [hq] at h
  have h' := Nat.mul_le_mul_right 3 hx
  rw [Nat.mul_comm (n*box.card) 3, ← Nat.mul_assoc] at h'
  omega

/-- The ordinary real embedding of a rational point. -/
def toReal (p : Point) : ℝ × ℝ := ((p.1 : ℝ),(p.2 : ℝ))

def RealOn (c : Chord) (p : ℝ × ℝ) : Prop :=
  (c.1 : ℝ) < p.1 ∧ p.1 < (c.2 : ℝ) ∧ chord (R := ℝ) c.1 c.2 p.1 = p.2

/-- `RealOn` is parametrization by the open line segment between the two parabola vertices. -/
theorem real_on_segment {c : Chord} (ord : c.1 < c.2) (p : ℝ × ℝ) :
    RealOn c p ↔ ∃ t : ℝ, 0<t ∧ t<1 ∧
      p.1 = (1-t)*(c.1:ℝ)+t*c.2 ∧ p.2 = (1-t)*(c.1:ℝ)^2+t*(c.2:ℝ)^2 := by
  have h : (c.1:ℝ)<c.2 := by exact_mod_cast ord
  have hd := sub_pos.mpr h
  constructor
  · rintro ⟨hl,hr,he⟩
    refine ⟨(p.1-(c.1:ℝ))/((c.2:ℝ)-c.1),div_pos (sub_pos.mpr hl) hd,?_,?_,?_⟩
    · apply (div_lt_iff₀ hd).mpr; linarith
    · field_simp [hd.ne']; ring
    · rw [← he]; unfold chord; field_simp [hd.ne']; ring
  · rintro ⟨t,ht,ht',hx,hy⟩
    refine ⟨?_,?_,?_⟩
    · rw [hx]; nlinarith [mul_pos ht hd]
    · rw [hx]; nlinarith [mul_pos (sub_pos.mpr ht') hd]
    · rw [hx,hy]; unfold chord; ring

private theorem cast_on {c : Chord} {p : Point} (h : On c p) : RealOn c (toReal p) := by
  rcases h with ⟨hl,hr,he⟩
  simp only [RealOn,toReal,chord]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr,by unfold chord at he; exact_mod_cast he⟩

private theorem real_product {c : Chord} {p : ℝ × ℝ} (h : RealOn c p) :
    (p.1-(c.1:ℝ))*((c.2:ℝ)-p.1) = p.2-p.1^2 := by
  rw [← h.2.2]; unfold chord; ring

private theorem real_right_order {c d : Chord} {p : ℝ × ℝ} (hc : RealOn c p) (hd : RealOn d p)
    (h : c.1 < d.1) : c.2 < d.2 := by
  have e := (real_product hc).trans (real_product hd).symm
  have hl : (c.1:ℝ)<d.1 := by exact_mod_cast h
  by_contra! h'
  have hr : (d.2:ℝ)≤c.2 := by exact_mod_cast h'
  nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hd.2.1),
    mul_nonneg (sub_nonneg.mpr (le_of_lt hc.1)) (sub_nonneg.mpr hr)]

theorem support_injective {q r : Four} (hq : q.ordered) (hr : r.ordered)
    (e : q.support = r.support) : q = r := by
  obtain ⟨a,b,c,d⟩ := q; obtain ⟨u,v,w,x⟩ := r
  simp only [Four.ordered,Four.support] at *
  have members (j : ℕ) := Finset.ext_iff.mp e j
  simp only [Finset.mem_insert,Finset.mem_singleton] at members
  have A := members a; have B := members b; have C := members c; have D := members d
  have U := members u; have V := members v; have W := members w; have X := members x
  congr 1 <;> omega

private theorem recover {n : ℕ} {a b : Chord} {p : ℝ × ℝ}
    (ha : RealOn a p) (hb : RealOn b p) (hl : a.1 < b.1) (bound : b.2 < n) :
    ∃ r ∈ points n, toReal r = p := by
  have hmid : b.1 < a.2 := by exact_mod_cast (lt_trans hb.1 ha.2.1)
  have hright := real_right_order ha hb hl
  let q : Four := ⟨a.1,b.1,a.2,b.2⟩
  have hq : q.ordered := ⟨hl,hmid,hright⟩
  have hcard : q.support.card = 4 := by
    change ({a.1,b.1,a.2,b.2} : Finset ℕ).card = 4
    simp [Finset.card_insert_of_notMem, ne_of_lt hl,ne_of_lt hmid,ne_of_lt hright,
      ne_of_lt (hl.trans hmid),ne_of_lt (hmid.trans hright),ne_of_lt (hl.trans (hmid.trans hright))]
  have hmem : q.support ∈ quadruples n := by
    refine Finset.mem_powersetCard.mpr ⟨?_,hcard⟩
    intro i hi; simp only [Four.support,q,Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by rcases hi with rfl|rfl|rfl|rfl <;> omega)
  have hdecode : ofSet q.support hcard = q := support_injective (sorted_ofSet hcard) hq (support_ofSet hcard)
  have hx : hit q.support = q.point := by rw [hit,dif_pos hcard,hdecode]
  refine ⟨q.point,Finset.mem_image.mpr ⟨q.support,hmem,hx⟩,?_⟩
  obtain ⟨h₁,h₂⟩ := crossing_on hq.1 hq.2.1 hq.2.2
  have ra : RealOn a (toReal q.point) := cast_on h₁
  have rb : RealOn b (toReal q.point) := cast_on h₂
  have e₁ := ha.2.2.trans hb.2.2.symm
  have e₂ := ra.2.2.trans rb.2.2.symm
  unfold chord at e₁ e₂
  have lhs : (a.1:ℝ)<b.1 := by exact_mod_cast hl
  have rhs : (a.2:ℝ)<b.2 := by exact_mod_cast hright
  have hn : (b.1:ℝ)+b.2-a.1-a.2 ≠ 0 := by linarith
  have heq : ((b.1:ℝ)+b.2-a.1-a.2)*((toReal q.point).1-p.1)=0 := by linear_combination e₁-e₂
  have first := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hn)
  exact Prod.ext first (by rw [←ra.2.2,←ha.2.2,first])

/-- The finite rational image is exactly the set of real points in the interiors
of two distinct chords with endpoints among the first n parabola vertices. -/
theorem actual_crossings (n : ℕ) (p : ℝ × ℝ) :
    (∃ r ∈ points n, toReal r = p) ↔
    ∃ a b : Chord, a ≠ b ∧ a.2 < n ∧ b.2 < n ∧ RealOn a p ∧ RealOn b p := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hs
    let q := ofSet s card
    have ho := sorted_ofSet card
    obtain ⟨a,b⟩ := crossing_on ho.1 ho.2.1 ho.2.2
    rw [hit,dif_pos card]
    refine ⟨q.first,q.second,?_,Finset.mem_range.mp (sub (s.orderEmbOfFin_mem card 2)),
      Finset.mem_range.mp (sub (s.orderEmbOfFin_mem card 3)),cast_on a,cast_on b⟩
    intro e; exact (ne_of_lt ho.1) (congrArg Prod.fst e)
  · rintro ⟨a,b,ne,ha,hb,ua,ub⟩
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact recover ua ub h hb
    · exfalso; apply ne; apply Prod.ext h
      have eq := (real_product ua).trans (real_product ub).symm
      rw [← h] at eq
      have hh := mul_left_cancel₀ (ne_of_gt (sub_pos.mpr ua.1)) eq
      exact_mod_cast (show (a.2:ℝ)=b.2 by linarith)
    · exact recover ub ua h ha

open Filter Asymptotics
open scoped Asymptotics

/-- The nonzero, off-diagonal integral sextuples in the signed Segre box. -/
noncomputable def segreBox (n : ℕ) : Finset (Triple × Triple) := by
  classical
  let r := Finset.Icc (-(n:ℤ)) (n:ℤ)
  let tr := r ×ˢ (r ×ˢ r)
  exact (tr ×ˢ tr).filter (admissible n)

theorem mem_segreBox (n : ℕ) (w : Triple × Triple) : w ∈ segreBox n ↔ admissible n w := by
  classical
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    obtain ⟨⟨a,b,c⟩,d,e,f⟩ := w
    obtain ⟨_,_,hh,_⟩ := h
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨abs_le.mp (hh a (by simp)).2,abs_le.mp (hh b (by simp)).2,abs_le.mp (hh c (by simp)).2⟩,
      abs_le.mp (hh d (by simp)).2,abs_le.mp (hh e (by simp)).2,abs_le.mp (hh f (by simp)).2⟩

/-- The external arithmetic result, de la Bretèche, Corollary 1.4 for model
(1.7)–(1.8). Its combinatorial and asymptotic consequences below are proved. -/
def BretecheEstimate : Prop :=
  (fun n : ℕ => ((segreBox n).card : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^2*Real.log n^5)

theorem count_le (n : ℕ) : (points n).card ≤ n.choose 4 := by
  simpa [points,quadruples] using (Finset.card_image_le (s:=quadruples n) (f:=hit))

theorem actual_error (hB : BretecheEstimate) :
    (fun n : ℕ => (n.choose 4 : ℝ)-(points n).card) =O[atTop]
      (fun n : ℕ => (n:ℝ)^3*Real.log n^5) := by
  have h₁ : (fun n : ℕ => (n.choose 4 : ℝ)-(points n).card) =O[atTop]
      (fun n : ℕ => (n:ℝ)*(segreBox n).card) := by
    apply IsBigO.of_bound 3
    apply Filter.Eventually.of_forall
    intro n
    have hl := count_le n
    have hu := actual_deficit n (segreBox n) (fun w h => (mem_segreBox n w).mpr h)
    have hreal : (n.choose 4:ℝ) ≤ ((points n).card:ℝ) + 3*(n:ℝ)*(segreBox n).card := by
      exact_mod_cast (show n.choose 4 ≤ (points n).card + 3*n*(segreBox n).card by omega)
    have hpos : (0:ℝ) ≤ (n.choose 4:ℝ) - (points n).card := sub_nonneg.mpr (by exact_mod_cast hl)
    have hrpos : (0:ℝ) ≤ (n:ℝ)*(segreBox n).card := by positivity
    simp only [Real.norm_eq_abs,abs_of_nonneg hpos,abs_of_nonneg hrpos]
    linarith
  have h₂ := (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul hB
  apply h₁.trans
  exact h₂.congr_right (fun n => by ring)

theorem intersection_equivalent (hB : BretecheEstimate) :
    (fun n : ℕ => ((points n).card:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)^4 / 24) := by
  have hl : (fun n : ℕ => Real.log (n:ℝ)^5) =o[atTop] (fun n : ℕ => (n:ℝ)) :=
    Real.isLittleO_pow_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hm := (isBigO_refl (fun n : ℕ => (n:ℝ)^3) atTop).mul_isLittleO hl
  have hs : (fun n : ℕ => (n.choose 4:ℝ)-(points n).card) =o[atTop] (fun n : ℕ => (n:ℝ)^4) :=
    (actual_error hB).trans_isLittleO (hm.congr_right (fun n => by ring))
  have hf : (fun n : ℕ => (n.choose 4:ℝ)-(points n).card) =o[atTop] (fun n : ℕ => (n:ℝ)^4/24) :=
    (hs.const_mul_right (c:=(24:ℝ)⁻¹) (by norm_num)).congr_right (fun n => by ring)
  have hc : (fun n : ℕ => (n.choose 4:ℝ)) ~[atTop] (fun n : ℕ => (n:ℝ)^4/24) := by
    simpa only [show (4:ℕ).factorial=24 by decide, Nat.cast_ofNat] using isEquivalent_choose 4
  have h := hc.sub_isLittleO hf
  convert h using 1
  ext n; simp

/-- Removing a family of quadruples without losing any image gives a lower
bound on the difference between the two cardinalities. -/
theorem removable_lower {n : ℕ} (R : Finset (Finset ℕ)) (sub : R ⊆ quadruples n)
    (replace : ∀ s ∈ R, ∃ t ∈ quadruples n, t ∉ R ∧ hit t = hit s) :
    R.card ≤ n.choose 4-(points n).card := by
  have himg : points n ⊆ ((quadruples n) \ R).image hit := by
    intro p hp; obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    by_cases h : s ∈ R
    · obtain ⟨t,ht,hn,he⟩ := replace s h
      exact Finset.mem_image.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,hn⟩,he⟩
    · exact Finset.mem_image.mpr ⟨s,Finset.mem_sdiff.mpr ⟨hs,h⟩,rfl⟩
  have h := (Finset.card_le_card himg).trans Finset.card_image_le
  have hsum := Finset.card_sdiff_add_card_eq_card sub
  have hall : (quadruples n).card = n.choose 4 := by simp [quadruples]
  omega

theorem finset_of_four {n : ℕ} (q : Four) (ho : q.ordered) (hn : q.d < n) :
    q.support ∈ quadruples n ∧ hit q.support = q.point := by
  obtain ⟨ab,bc,cd⟩ := ho
  have card : q.support.card=4 := by
    simp [Four.support,Finset.card_insert_of_notMem,ab.ne,bc.ne,cd.ne,
      (ab.trans bc).ne,(bc.trans cd).ne,(ab.trans (bc.trans cd)).ne]
  have mem : q.support ∈ quadruples n := by
    refine Finset.mem_powersetCard.mpr ⟨?_,card⟩
    intro i hi; simp only [Four.support,Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by rcases hi with rfl|rfl|rfl|rfl <;> omega)
  have eq := support_injective (sorted_ofSet card) ⟨ab,bc,cd⟩ (support_ofSet card)
  exact ⟨mem,by rw [hit,dif_pos card,eq]⟩

-- Draw chords at the common ordinate m²+6uv. The first quadruple uses offsets
-- (2u,3v),(u,6v); the replacement uses (3u,2v),(u,6v).
private def pairA (m u v : Nat) : Four := ⟨m-2*u,m-u,m+3*v,m+6*v⟩
private def pairB (m u v : Nat) : Four := ⟨m-3*u,m-u,m+2*v,m+6*v⟩
private def common (m u v : Nat) : Point := (m,(m:ℚ)^2+6*u*v)

private theorem pair_geometry (m u v : Nat) (hu : 0<u) (hv : 0<v) (bound : 3*u ≤ m) :
    (pairA m u v).ordered ∧ (pairB m u v).ordered ∧
    (pairA m u v).point = common m u v ∧ (pairB m u v).point = common m u v := by
  have U : (0:ℚ)<u := by exact_mod_cast hu
  have V : (0:ℚ)<v := by exact_mod_cast hv
  have h₁ : u ≤ m := by omega
  have h₂ : 2*u ≤ m := by omega
  have h₃ : 3*u ≤ m := bound
  have aa : (pairA m u v).ordered := by simp only [pairA,Four.ordered]; omega
  have bb : (pairB m u v).ordered := by simp only [pairB,Four.ordered]; omega
  refine ⟨aa,bb,?_,?_⟩ <;>
    apply Prod.ext <;> simp only [pairA,pairB,Four.point,crossing,common,chord,Nat.cast_add,
      Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_mul,Nat.cast_ofNat]
  all_goals
    ring_nf
    field_simp [show (u:ℚ)+v*3 ≠ 0 by linarith,
      show (u:ℚ)*2+v*4 ≠ 0 by linarith] <;> ring

private abbrev Indices (N : Nat) := Fin N × Fin N × Fin N
private def qA {N : Nat} (i : Indices N) := pairA (3*N+i.1) (i.2.1+1) (i.2.2+1)
private def qB {N : Nat} (i : Indices N) := pairB (3*N+i.1) (i.2.1+1) (i.2.2+1)
private def commonAt {N : Nat} (i : Indices N) := common (3*N+i.1) (i.2.1+1) (i.2.2+1)

private theorem qfacts {n N : Nat} (hn : 10*N ≤ n) (i : Indices N) :
    (qA i).ordered ∧ (qB i).ordered ∧ (qA i).support ∈ quadruples n ∧
    (qB i).support ∈ quadruples n ∧ hit (qA i).support = commonAt i ∧
    hit (qB i).support = commonAt i := by
  have hi := i.1.isLt; have hj := i.2.1.isLt; have hk := i.2.2.isLt
  have h := pair_geometry (3*N+i.1) (i.2.1+1) (i.2.2+1) (by omega) (by omega) (by omega)
  have last : 3*N+i.1+6*(i.2.2.val+1)<n := by omega
  have a := finset_of_four (qA i) h.1 last
  have b := finset_of_four (qB i) h.2.1 last
  exact ⟨h.1,h.2.1,a.1,b.1,a.2.trans h.2.2.1,b.2.trans h.2.2.2⟩

private theorem same_middle {N : Nat} {i j : Indices N} (e : commonAt i = commonAt j) : i.1=j.1 := by
  have eq := congrArg Prod.fst e
  change ((3*N+i.1:Nat):ℚ)=((3*N+j.1:Nat):ℚ) at eq
  exact Fin.ext (by exact_mod_cast Nat.add_left_cancel (by exact_mod_cast eq : 3*N+i.1.val=3*N+j.1.val))

/-- A fully explicit, unconditional lower bound on the loss from coincident crossings. -/
theorem cubic_lower (n : ℕ) : (n/10)^3 ≤ n.choose 4-(points n).card := by
  let N := n/10
  have hn : 10*N ≤ n := by dsimp [N]; omega
  let f : Indices N → Finset ℕ := fun i => (qA i).support
  let R := Finset.univ.image f
  have fi : Function.Injective f := by
    intro i j e
    have I := qfacts hn i; have J := qfacts hn j
    have m := same_middle (I.2.2.2.2.1.symm.trans ((congrArg hit e).trans J.2.2.2.2.1))
    have w := support_injective I.1 J.1 e
    have bw := congrArg Four.b w; have dw := congrArg Four.d w
    simp only [qA,pairA] at bw dw
    have il := i.2.1.isLt; have jl := j.2.1.isLt
    rw [m] at bw dw
    exact Prod.ext m (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have bound : R.card ≤ n.choose 4-(points n).card := by
    apply removable_lower R
    · intro s hs; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs; exact (qfacts hn i).2.2.1
    · intro s hs; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      have I := qfacts hn i
      refine ⟨(qB i).support,I.2.2.2.1,?_,I.2.2.2.2.2.trans I.2.2.2.2.1.symm⟩
      intro mem; obtain ⟨j,_,e⟩ := Finset.mem_image.mp mem
      have J := qfacts hn j
      have m := same_middle (J.2.2.2.2.1.symm.trans ((congrArg hit e).trans I.2.2.2.2.2))
      have w := support_injective J.1 I.2.1 e
      have aw := congrArg Four.a w; have bw := congrArg Four.b w
      simp only [qA,qB,pairA,pairB] at aw bw
      rw [m] at aw bw
      have il := i.2.1.isLt; have jl := j.2.1.isLt
      omega
  have card : R.card = N^3 := by
    rw [show R=Finset.univ.image f from rfl,Finset.card_image_of_injective _ fi]
    simp [Indices]; ring
  exact card ▸ bound

end MOResearchNotes.ParabolaIncidence
