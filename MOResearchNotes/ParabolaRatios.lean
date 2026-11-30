import MOResearchNotes.ParabolaSieve

/-! # A rational slope parameter for repeated parabola crossings -/
namespace MOResearchNotes.ParabolaRatios
open MOResearchNotes.ParabolaIntersections MOResearchNotes.ParabolaIncidence
open Finset
open scoped Classical
set_option maxHeartbeats 0

def height (L : ℕ) := 4*(2*L^3)*(L^2+2*L^3)
def choices (L : ℕ) := (4*L^3+1)*(L^2+1)
def gaps (q : Four) : ℕ × ℕ × ℕ := (q.b-q.a,q.c-q.b,q.d-q.c)

private theorem third_chord {n : ℕ} {q r : Four} (hq : q.ordered) (hr : r.ordered)
    (hn : q.d<n) (hm : r.d<n) (hp : r.point=q.point) (diff : r≠q)
    {a b c : ℕ} (g : gaps q = (a,b,c)) :
    ∃ S u v : ℤ, S≠0 ∧ S≠(a+c:ℕ) ∧ S.natAbs ≤ 2*n ∧
      u+v=(a:ℤ)+b+S ∧ ((a:ℤ)+c)*(u*v)=S*a*(a+b+c) := by
  obtain ⟨t,ht,tf,ts,hon⟩ := overlap hq hr hp diff
  obtain ⟨f,s⟩ := crossing_on hq.1 hq.2.1 hq.2.2
  obtain ⟨ab,bc,cd⟩ := hq
  obtain ⟨ra,rb,rc⟩ := hr
  have htend : t.2 < n := by rcases ht with rfl|rfl; exact lt_trans rc hm;exact hm
  have htord : t.1<t.2 := by exact_mod_cast (lt_trans hon.1 hon.2.1)
  obtain ⟨ga,gb,gc⟩ := Prod.mk.inj g |>.imp_right Prod.mk.inj
  change q.b-q.a=a at ga; change q.c-q.b=b at gb;change q.d-q.c=c at gc
  have e₁ : (q.b:ℤ)=q.a+a := by omega
  have e₂ : (q.c:ℤ)=q.a+a+b := by omega
  have e₃ : (q.d:ℤ)=q.a+a+b+c := by omega
  let u : ℤ := t.1-q.a
  let v : ℤ := t.2-q.a
  let S : ℤ := u+v-(a+b)
  have he : u+v=(a:ℤ)+b+S := by dsimp [S];ring
  have su : u<v := by dsimp [u,v];omega
  have e₄ : (t.1:ℤ)=q.a+u := by dsimp [u];ring
  have e₅ : (t.2:ℤ)=q.a+v := by dsimp [v];ring
  let X := q.point.1-(q.a:ℚ)
  have E₁ : (q.b:ℚ)=q.a+a := by exact_mod_cast e₁
  have E₂ : (q.c:ℚ)=q.a+a+b := by exact_mod_cast e₂
  have E₃ : (q.d:ℚ)=q.a+a+b+c := by exact_mod_cast e₃
  have E₄ : (t.1:ℚ)=q.a+u := by exact_mod_cast e₄
  have E₅ : (t.2:ℚ)=q.a+v := by exact_mod_cast e₅
  have eF := f.2.2; have eS := s.2.2; have eT := hon.2.2
  change chord (q.a:ℚ) q.c q.point.1=q.point.2 at eF
  change chord (q.b:ℚ) q.d q.point.1=q.point.2 at eS
  change chord (t.1:ℚ) t.2 q.point.1=q.point.2 at eT
  simp only [chord,E₁,E₂,E₃,E₄,E₅] at eF eS eT
  have hx : ((a:ℚ)+c)*X=a*(a+b+c) := by dsimp [X];linear_combination eS-eF
  have hy : (S:ℚ)*X=u*v := by dsimp [X,S];push_cast;linear_combination eT-eF
  have prod : ((a:ℤ)+c)*(u*v)=S*a*(a+b+c) := by
    exact_mod_cast (show ((a:ℚ)+c)*(u*v)=S*a*(a+b+c) by
      linear_combination ((a:ℚ)+c)*(-hy)+(S:ℚ)*hx)
  have pos : 0<(a:ℤ)+c := by omega
  refine ⟨S,u,v,?_,?_,?_,he,prod⟩
  · intro hs
    rw [hs] at prod he
    have hz : u*v=0 := by apply (mul_eq_zero.mp (show ((a:ℤ)+c)*(u*v)=0 by simpa using prod)).resolve_left pos.ne'
    rcases mul_eq_zero.mp hz with h|h
    · apply tf; apply Prod.ext <;> dsimp [Four.first] <;> omega
    · omega
  · intro hs
    have hs' : S=(a:ℤ)+c := by exact_mod_cast hs
    rw [hs'] at prod he
    have hz : (u-a)*(v-a)=0 := by
      have hh : u*v=(a:ℤ)*(a+b+c) :=
        mul_left_cancel₀ pos.ne' (by convert prod using 1;ring)
      linear_combination hh-(a:ℤ)*he
    rcases mul_eq_zero.mp hz with h|h
    · apply ts; apply Prod.ext <;> dsimp [Four.second] <;> omega
    · omega
  · have H : -(2*(n:ℤ))≤S ∧ S≤2*(n:ℤ) := by dsimp [S,u,v];omega
    omega

def factor (A : ℤ) (B a c : ℕ) : ℤ := 4*A*((B:ℤ)-A)*a*c

/-- The factor recovers the middle gap once the other gaps and slope ratio are known. -/
def Recognizes (A : ℤ) (B a b c : ℕ) (f : ℤ) : Prop :=
  f ∣ factor A B a c ∧
  2*((B:ℤ)*b+((B:ℤ)-A)*a+A*c)=f+factor A B a c/f

theorem repeat_factor {n L a b c : ℕ} {q r : Four} (hq : q.ordered) (hr : r.ordered)
    (hn : q.d<n) (hm : r.d<n) (hp : r.point=q.point) (diff : r≠q)
    (g : gaps q = (a,b,c)) (ha : 0<a) (hc : 0<c) (large : n≤(a+c)*L)
    (cop : Nat.gcd (a+c) (a*b) ≤ L^2) :
    ∃ (A : ℤ) (B : ℕ) (f : ℤ), A.natAbs ≤ 2*L^3 ∧ 0<B ∧ B≤L^2 ∧
      factor A B a c ≠ 0 ∧ Recognizes A B a b c f := by
  obtain ⟨S,u,v,h₀,h₁,hS,eqs,eqp⟩ := third_chord hq hr hn hm hp diff g
  let D := a+c
  let N := a*(a+b+c)
  have dn : 0<D := by dsimp [D];omega
  have nn : 0<N := by dsimp [N];positivity
  let R := Rat.divInt S D
  let A := R.num
  let B := R.den
  have bn : 0<B := R.den_pos
  have rep : (A:ℚ)/B=(S:ℚ)/D := R.num_div_den.trans (Rat.divInt_eq_div _ _)
  have mult : A*D=S*B := by
    exact_mod_cast (div_eq_div_iff (by positivity : (B:ℚ)≠0) (by positivity : (D:ℚ)≠0)).mp rep
  have dD : B ∣ D := Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have alt : R=Rat.divInt (u*v) N := by
    dsimp [R];rw [Rat.divInt_eq_div,Rat.divInt_eq_div]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    have eq : S*N = u*v*D := by dsimp [D,N];linear_combination -eqp
    exact_mod_cast eq
  have dN : B ∣ N := by
    apply Int.natCast_dvd_natCast.mp
    change (↑R.den:ℤ) ∣ (N:ℤ)
    rw [alt];exact Rat.den_dvd _ _
  have dab : B ∣ a*b := by
    have hsub := Nat.dvd_sub dN (dvd_mul_of_dvd_right dD a)
    have hN : N=a*D+a*b := by dsimp [N,D];ring
    rwa [hN,Nat.add_sub_cancel_left] at hsub
  have BD := Nat.dvd_gcd dD dab
  have hB := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ dn) BD).trans cop
  have hA : A.natAbs ≤ 2*L^3 := by
    have eq := congrArg Int.natAbs mult
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at eq
    apply Nat.le_of_mul_le_mul_left (c := D) _ dn
    calc D*A.natAbs = S.natAbs*B := by simpa [Nat.mul_comm] using eq
         _ ≤ (2*n)*L^2 := Nat.mul_le_mul hS hB
         _ ≤ (2*(D*L))*L^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 large)
         _ = D*(2*L^3) := by ring
  have eN : (B:ℤ)*(u*v)=A*N := by
    have r' : (A:ℚ)/B=((u*v:ℤ):ℚ)/N := by
      change ((R.num:ℤ):ℚ)/R.den=_
      rw [R.num_div_den,alt,Rat.divInt_eq_div]
      norm_cast
    have e := (div_eq_div_iff (by positivity : (B:ℚ)≠0) (by positivity : (N:ℚ)≠0)).mp r'
    exact_mod_cast (show (B:ℚ)*(u*v)=A*N by push_cast at e;linear_combination -e)
  have eSum : (B:ℤ)*(u+v)=B*(a+b)+(A:ℤ)*(a+c) := by
    dsimp [D] at mult;rw [eqs];linear_combination -mult
  let T : ℤ := B*b+((B:ℤ)-A)*a+A*c
  let W : ℤ := B*(v-u)
  have target : (T-W)*(T+W)=factor A B a c := by
    calc
      _ = T^2-((B:ℤ)*(u+v))^2+4*B*(B*(u*v)) := by dsimp [W];ring
      _ = _ := by rw [eSum,eN];dsimp [N,T,factor];ring
  have An : A≠0 := by
    intro h;rw [h,zero_mul] at mult
    exact h₀ ((mul_eq_zero.mp mult.symm).resolve_right (by positivity))
  have BA : (B:ℤ)-A≠0 := by
    intro h
    have eq : (B:ℤ)=A := sub_eq_zero.mp h
    rw [←eq] at mult
    have eq' : (D:ℤ)=S := mul_left_cancel₀ (by positivity : (B:ℤ)≠0) (by linear_combination mult)
    exact h₁ eq'.symm
  have nz : factor A B a c ≠ 0 := by dsimp [factor];exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by decide) An) BA) (by positivity)) (by positivity)
  have nzf : T-W≠0 := by intro h;rw [h,zero_mul] at target;exact nz target.symm
  refine ⟨A,B,T-W,hA,bn,hB,nz,⟨T+W,target.symm⟩,?_⟩
  rw [←target,Int.mul_ediv_cancel_left _ nzf]
  dsimp [T];ring

open MOResearchNotes.ParabolaSieve

private def drawing (t : ℕ) (g : Gap) : Finset ℕ :=
  Four.support ⟨t,t+g.1,t+g.1+g.2.1,t+g.1+g.2.1+g.2.2⟩

private abbrev Core := ℕ × ℕ × ℕ × ℤ × ℕ

private def cores (n L : ℕ) : Finset Core :=
  range n ×ˢ (range n ×ˢ (range n ×ˢ
    (Icc (-((2*L^3:ℕ):ℤ)) ((2*L^3:ℕ):ℤ) ×ˢ range (L^2+1))))

private def heightAt (z : Core) : ℤ := factor z.2.2.2.1 z.2.2.2.2 z.2.1 z.2.2.1
private def active (n L : ℕ) := (cores n L).filter (fun z => heightAt z≠0)

private def recoverGap (a c : ℕ) (A : ℤ) (B : ℕ) (f : ℤ) : ℕ :=
  ((f + factor A B a c / f - 2*(((B:ℤ)-A)*a+A*c))/(2*B)).toNat

private def redraw (z : Core) (f : ℤ) : Finset ℕ :=
  let (t,a,c,A,B) := z
  drawing t (a,recoverGap a c A B f,c)

private theorem recovers {a b c B : ℕ} {A f : ℤ} (hB : 0<B)
    (h : Recognizes A B a b c f) : recoverGap a c A B f=b := by
  dsimp [recoverGap]
  rw [← h.2,show 2*((B:ℤ)*b+((B:ℤ)-A)*a+A*c)-2*(((B:ℤ)-A)*a+A*c)=(2*B)*b by ring,
    Int.mul_ediv_cancel_left _ (by positivity),Int.toNat_natCast]

private theorem cores_card (n L : ℕ) : (cores n L).card = choices L*n^3 := by
  simp only [cores,card_product,card_range,Int.card_Icc]
  have h : (((2*L^3:ℕ):ℤ)+1-(-((2*L^3:ℕ):ℤ))).toNat=4*L^3+1 := by omega
  rw [h];dsimp [choices];ring

private theorem height_bound {n L : ℕ} {z : Core} (h : z∈cores n L) :
    (heightAt z).natAbs ≤ height L*n^2 := by
  obtain ⟨t,a,c,A,B⟩ := z
  simp only [cores,mem_product,mem_Icc,mem_range] at h
  obtain ⟨_,ha,hc,⟨la,ua⟩,hb⟩ := h
  have ab : A.natAbs≤2*L^3 := by omega
  have Bbound : B≤L^2 := by omega
  have diff : ((B:ℤ)-A).natAbs≤L^2+2*L^3 := by
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add Bbound ab)
  change (4*A*((B:ℤ)-A)*a*c).natAbs ≤ _
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  change 4*A.natAbs*((B:ℤ)-A).natAbs*a*c ≤ _
  calc
    _ ≤ 4*(2*L^3)*(L^2+2*L^3)*n*n := by gcongr
    _ = _ := by dsimp [height];ring

private def badDrawings (n L : ℕ) : Finset (Finset ℕ) :=
  ((range n) ×ˢ (badGaps n L)).image fun w => drawing w.1 w.2

private def goodDrawings (n L : ℕ) (divs : ℤ → Finset ℤ) : Finset (Finset ℕ) :=
  (active n L).biUnion (fun z => (divs (heightAt z)).image (redraw z))

private theorem repeat_draws {n L : ℕ} {q r : Four} (hq : q.ordered) (hr : r.ordered)
    (hn : q.d<n) (hm : r.d<n) (hp : r.point=q.point) (diff : r≠q)
    (divs : ℤ → Finset ℤ) (cover : ∀ m f : ℤ,m ≠ 0 → f ∣ m → f ∈ divs m) :
    q.support ∈ badDrawings n L ∪ goodDrawings n L divs := by
  let a := q.b-q.a
  let b := q.c-q.b
  let c := q.d-q.c
  obtain ⟨ab,bc,cd⟩ := hq
  have ga : q.a+a=q.b := by dsimp [a];omega
  have gb : q.a+a+b=q.c := by dsimp [a,b];omega
  have gc : q.a+a+b+c=q.d := by dsimp [a,b,c];omega
  have smallA : a<n := by dsimp [a];omega
  have smallB : b<n := by dsimp [b];omega
  have smallC : c<n := by dsimp [c];omega
  have posA : 0<a := by dsimp [a];omega
  have posB : 0<b := by dsimp [b];omega
  have posC : 0<c := by dsimp [c];omega
  have placed : drawing q.a (a,b,c)=q.support := by
    dsimp [drawing,Four.support];rw [gc,gb,ga]
  have inside : (a,b,c)∈ParabolaSieve.box n := by simp only [ParabolaSieve.box,mem_product,mem_Icc];omega
  by_cases bad : Bad n L (a,b,c)
  · apply mem_union_left
    exact mem_image.mpr ⟨(q.a,(a,b,c)), mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_filter.mpr ⟨inside,bad⟩⟩,placed⟩
  · apply mem_union_right
    have cp := (good_denominator inside bad).1
    have bound : n≤(a+c)*L := by
      by_contra! h
      exact bad (.inl h)
    obtain ⟨A,B,f,ha,hb,hb',nz,rec⟩ := repeat_factor ⟨ab,bc,cd⟩ hr hn hm hp diff
      (show gaps q = (a,b,c) from rfl) posA posC bound cp
    let z : Core := (q.a,a,c,A,B)
    have zmem : z ∈ cores n L := by
      simp only [z,cores,mem_product,mem_Icc,mem_range];omega
    refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨zmem,nz⟩,mem_image.mpr ⟨f,cover _ _ nz rec.1,?_⟩⟩
    change drawing q.a (a,recoverGap a c A B f,c)=_
    rwa [recovers hb rec]

private theorem actual_covered {n L : ℕ} {s t : Finset ℕ} (hs : s ∈ quadruples n)
    (ht : t ∈ quadruples n) (same : hit t = hit s) (ne : t≠s)
    (divs : ℤ → Finset ℤ) (cover : ∀ m f : ℤ,m ≠ 0 → f ∣ m → f ∈ divs m) :
    s ∈ badDrawings n L ∪ goodDrawings n L divs := by
  obtain ⟨hsn,hsc⟩ := mem_powersetCard.mp hs
  obtain ⟨htn,htc⟩ := mem_powersetCard.mp ht
  rw [hit,dif_pos htc,hit,dif_pos hsc] at same
  have different : ofSet t htc ≠ ofSet s hsc := by
    intro eq; apply ne
    simpa only [support_ofSet] using congrArg Four.support eq
  have sn : (ofSet s hsc).d<n := mem_range.mp (hsn (s.orderEmbOfFin_mem hsc 3))
  have tn : (ofSet t htc).d<n := mem_range.mp (htn (t.orderEmbOfFin_mem htc 3))
  simpa only [support_ofSet] using (repeat_draws (L:=L) (sorted_ofSet hsc) (sorted_ofSet htc)
    sn tn same different divs cover)

/-- An elementary finite bound for the actual deficit. Each good quadruple
is specified by a placement, two outer gaps, a bounded rational parameter,
and a signed divisor of an integer of size at most `height L * n²`. -/
theorem finite_bound (n L M : ℕ) (divs : ℤ → Finset ℤ)
    (cover : ∀ m f : ℤ, m ≠ 0 → f ∣ m → f ∈ divs m)
    (small : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ height L*n^2 → (divs m).card ≤ M) :
    n.choose 4-(points n).card ≤ n*(badGaps n L).card + choices L*n^3*M := by
  let Q := quadruples n
  let U := Q.filter (fun s => ∀ t∈Q, hit t=hit s → t=s)
  have incl : Q ⊆ U ∪ (badDrawings n L ∪ goodDrawings n L divs) := by
    intro s hs
    by_cases h : ∀ t∈Q, hit t=hit s → t=s
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    · push_neg at h
      obtain ⟨t,ht,eq,ne⟩ := h
      exact mem_union_right _ (actual_covered hs ht eq ne divs cover)
  have hu : U.card ≤ (points n).card := by
    have inj : Set.InjOn hit U := by
      intro s hs t ht eq
      exact ((mem_filter.mp hs).2 t (mem_filter.mp ht).1 eq.symm).symm
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  have hbad : (badDrawings n L).card ≤ n*(badGaps n L).card := by
    simpa only [card_product,card_range] using
      (card_image_le (s:=range n ×ˢ badGaps n L) (f:=fun w=>drawing w.1 w.2))
  have hgood : (goodDrawings n L divs).card ≤ choices L*n^3*M := by
    have hx : (active n L).card ≤ choices L*n^3 :=
      (card_le_card (filter_subset _ _)).trans (cores_card n L).le
    apply (card_biUnion_le_card_mul _ _ M _).trans (Nat.mul_le_mul_right M hx)
    intro z hz
    obtain ⟨hz,nz⟩ := mem_filter.mp hz
    exact card_image_le.trans (small _ nz (height_bound hz))
  have e := (card_le_card incl).trans (card_union_le _ _)
  have f := card_union_le (badDrawings n L) (goodDrawings n L divs)
  have tot : Q.card=n.choose 4 := by simp [Q,quadruples]
  omega

end MOResearchNotes.ParabolaRatios
