import MOResearchNotes.ParabolaIncidence

/-! Primitive product ratios at a rational abscissa and the exact charge from
any finite set of vertical slices to the deficit in distinct crossings. -/
namespace MOResearchNotes.ParabolaRationalSlices
open Finset MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaIntersections
open scoped Classical

/-- The oriented coprime ratios in the arithmetic progressions of a slice. -/
def ratioPairs (N q : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 (N/2)) ×ˢ (Ioc 0 (N/2))).filter (fun z =>
    z.1 < z.2 ∧ z.1 % q = z.2 % q ∧ z.1.Coprime z.2 ∧ z.1.Coprime q)

def ratioWeight (N q : ℕ) : ℕ := ∑ z ∈ ratioPairs N q, (N/z.2)^2

structure Ratio where
  u : ℕ
  v : ℕ
  k : ℕ
  l : ℕ
  deriving DecidableEq

def Ratio.draw (z : Ratio) (M q : ℕ) : Four :=
  ⟨(M-z.k*z.v)/q,(M-z.k*z.u)/q,(M+z.l*z.u)/q,(M+z.l*z.v)/q⟩

/-- All four rational offsets land at vertices in the finite polygon. -/
structure Fits (n M q : ℕ) (z : Ratio) : Prop where
  qpos : 0 < q
  upos : 0 < z.u
  uv : z.u < z.v
  kpos : 0 < z.k
  lpos : 0 < z.l
  primitive : z.u.Coprime z.v
  left : z.k*z.v ≤ M
  right : M+z.l*z.v < q*n
  a : q ∣ M-z.k*z.v
  b : q ∣ M-z.k*z.u
  c : q ∣ M+z.l*z.u
  d : q ∣ M+z.l*z.v

private theorem multiples {n M q : ℕ} {z : Ratio} (h : Fits n M q z) :
    q*(z.draw M q).a+z.k*z.v=M ∧ q*(z.draw M q).b+z.k*z.u=M ∧
    q*(z.draw M q).c=M+z.l*z.u ∧ q*(z.draw M q).d=M+z.l*z.v := by
  dsimp [Ratio.draw]
  rw [Nat.mul_div_cancel' h.a,Nat.mul_div_cancel' h.b,Nat.mul_div_cancel' h.c,Nat.mul_div_cancel' h.d]
  exact ⟨Nat.sub_add_cancel h.left,Nat.sub_add_cancel ((Nat.mul_le_mul_left _ h.uv.le).trans h.left),rfl,rfl⟩

/-- The drawing produces an actual crossing, with its precise rational height. -/
theorem hit_ratio {n M q : ℕ} {z : Ratio} (h : Fits n M q z) :
    (z.draw M q).ordered ∧ (z.draw M q).support ∈ quadruples n ∧
    hit (z.draw M q).support = ((M:ℚ)/q, ((M:ℚ)/q)^2+(z.k*z.l*z.u*z.v:ℕ)/(q:ℚ)^2) := by
  obtain ⟨ha,hb,hc,hd⟩ := multiples h
  let f := z.draw M q
  have a : q*f.a+z.k*z.v=M := ha
  have b : q*f.b+z.k*z.u=M := hb
  have c : q*f.c=M+z.l*z.u := hc
  have d : q*f.d=M+z.l*z.v := hd
  have klt := Nat.mul_lt_mul_of_pos_left h.uv h.kpos
  have llt := Nat.mul_lt_mul_of_pos_left h.uv h.lpos
  have ol : f.ordered := by
    refine ⟨lt_of_mul_lt_mul_left' (a:=q) ?_,lt_of_mul_lt_mul_left' (a:=q) ?_,lt_of_mul_lt_mul_left' (a:=q) ?_⟩
    all_goals have := Nat.mul_pos h.lpos h.upos;omega
  have last : f.d<n := lt_of_mul_lt_mul_left' (a:=q) (d ▸ h.right)
  obtain ⟨hm,he⟩ := finset_of_four f ol last
  refine ⟨ol,hm,he.trans ?_⟩
  have hq : (q:ℚ)≠0 := by exact_mod_cast h.qpos.ne'
  have qa : (q:ℚ)*f.a+z.k*z.v=M := by exact_mod_cast a
  have qb : (q:ℚ)*f.b+z.k*z.u=M := by exact_mod_cast b
  have qc : (q:ℚ)*f.c=M+z.l*z.u := by exact_mod_cast c
  have qd : (q:ℚ)*f.d=M+z.l*z.v := by exact_mod_cast d
  have A : (f.a:ℚ)=(M-z.k*z.v)/q := by apply (eq_div_iff hq).mpr;linear_combination qa
  have B : (f.b:ℚ)=(M-z.k*z.u)/q := by apply (eq_div_iff hq).mpr;linear_combination qb
  have C : (f.c:ℚ)=(M+z.l*z.u)/q := by apply (eq_div_iff hq).mpr;linear_combination qc
  have D : (f.d:ℚ)=(M+z.l*z.v)/q := by apply (eq_div_iff hq).mpr;linear_combination qd
  have hn : (f.b:ℚ)+f.d-f.a-f.c≠0 := by
    have H₁ : (f.a:ℚ)<f.b := by exact_mod_cast ol.1
    have H₂ : (f.c:ℚ)<f.d := by exact_mod_cast ol.2.2
    linarith
  have x : ((f.b:ℚ)*f.d-f.a*f.c)/(f.b+f.d-f.a-f.c)=(M:ℚ)/q := by
    apply (div_eq_iff hn).mpr
    rw [A,B,C,D]
    ring
  change crossing f.a f.b f.c f.d = _
  simp only [crossing,x,Prod.mk.injEq,true_and,chord,Nat.cast_mul]
  rw [A,C]
  field_simp
  ring

/-- Distinct primitive ratios and scales cannot encode the same unordered
crossing pair. Sorting the four vertices fixes the choice of orientation. -/
theorem drawing_injective {n M q : ℕ} {z w : Ratio} (h : Fits n M q z) (h' : Fits n M q w)
    (e : (z.draw M q).support=(w.draw M q).support) : z=w := by
  have ef := support_injective (hit_ratio h).1 (hit_ratio h').1 e
  obtain ⟨a,b,c,d⟩ := multiples h
  obtain ⟨a',b',c',d'⟩ := multiples h'
  rw [ef] at a b c d
  have E₁ : z.k*z.u=w.k*w.u := by omega
  have E₂ : z.k*z.v=w.k*w.v := by omega
  have E₃ : z.l*z.u=w.l*w.u := by omega
  have H := congrArg₂ Nat.gcd E₁ E₂
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,h.primitive.gcd_eq_one,h'.primitive.gcd_eq_one,
    mul_one,mul_one] at H
  rw [←H] at E₁ E₂
  have U := Nat.eq_of_mul_eq_mul_left h.kpos E₁
  have V := Nat.eq_of_mul_eq_mul_left h.kpos E₂
  rw [←U] at E₃
  have L := Nat.eq_of_mul_eq_mul_right h.upos E₃
  cases z;cases w;simp_all

def slice (n : ℕ) (x : ℚ) := (quadruples n).filter (fun s => (hit s).1=x)

theorem slice_patterns {n M q : ℕ} (S : Finset Ratio) (hS : ∀ z ∈ S, Fits n M q z) :
    S.card ≤ (slice n ((M:ℚ)/q)).card := by
  let d := fun z : Ratio => (z.draw M q).support
  calc S.card = (S.image d).card := (card_image_of_injOn (fun a ha b hb he => drawing_injective (hS _ ha) (hS _ hb) he)).symm
       _ ≤ _ := card_le_card (by
        intro s hs
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
        obtain ⟨_,h,hp⟩ := hit_ratio (hS _ hz)
        exact mem_filter.mpr ⟨h,congrArg Prod.fst hp⟩)

/-- Counting all pairs on a vertical costs at most n² points on that line;
distinct verticals can be charged simultaneously. -/
theorem slice_defect (n : ℕ) (X : Finset ℚ) :
    ∑ x ∈ X, (slice n x).card ≤ n.choose 4-(points n).card+X.card*n^2 := by
  let S := X.biUnion (slice n)
  have hs : S ⊆ quadruples n := by
    intro w hw
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hx).1
  have dis : (X:Set ℚ).PairwiseDisjoint (slice n) := by
    intro x _ y _ hxy
    exact Finset.disjoint_left.mpr fun s hx hy => hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have cS : S.card=∑ x ∈ X, (slice n x).card := card_biUnion dis
  let height := fun x : ℚ => ((range n) ×ˢ (range n)).image fun a : ℕ × ℕ =>
    (x,chord (R:=ℚ) a.1 a.2 x)
  have hheight : S.image hit ⊆ X.biUnion height := by
    intro w hw
    obtain ⟨s,hS,rfl⟩ := mem_image.mp hw
    obtain ⟨x,hx,hsx⟩ := mem_biUnion.mp hS
    obtain ⟨hq,hx'⟩ := mem_filter.mp hsx
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hq
    let f := ofSet s card
    have he : hit s=f.point := by simp [hit,card,f]
    have eq : f.support=s := support_ofSet card
    have fa : f.a∈range n := sub (eq ▸ (by simp [Four.support] : f.a∈f.support))
    have fc : f.c∈range n := sub (eq ▸ (by simp [Four.support] : f.c∈f.support))
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(f.a,f.c),mem_product.mpr ⟨fa,fc⟩,?_⟩⟩
    rw [←hx',he];rfl
  have hcap : (S.image hit).card ≤ X.card*n^2 := (card_le_card hheight).trans
    (card_biUnion_le_card_mul X height _ (fun x _ => by
      exact card_image_le.trans (by simp [pow_two])))
  have sub : points n ⊆ S.image hit ∪ ((quadruples n) \ S).image hit := by
    intro w hw
    obtain ⟨s,hq,rfl⟩ := mem_image.mp hw
    by_cases h : s∈S
    · exact mem_union_left _ (mem_image.mpr ⟨s,h,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨s,mem_sdiff.mpr ⟨hq,h⟩,rfl⟩)
  have hcount := (card_le_card sub).trans (card_union_le _ _)
  have hrest := card_image_le (s:=(quadruples n) \ S) (f:=hit)
  have hsplit := card_sdiff_add_card_eq_card hs
  have hquad : (quadruples n).card=n.choose 4 := by simp [quadruples]
  omega

end MOResearchNotes.ParabolaRationalSlices
