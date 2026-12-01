import MOResearchNotes.ParabolaDenominators
import MOResearchNotes.ParabolaRationalSlices

/-! Dyadic blocks of primitive chord ratios on a rational vertical.  Aligning a
block with the denominator gives an exact count of the reduced residues. -/
namespace MOResearchNotes.ParabolaDyadicSlices
open Finset MOResearchNotes.ParabolaDenominators MOResearchNotes.ParabolaRationalSlices
open scoped Classical

/-- Coprime pairs `(v,a)` produce the ratio `(v-qa)/v`. -/
def window (V : ℕ) := Ioc V (2*V)
def candidates (q V H : ℕ) := ((window V).filter (Nat.Coprime q)) ×ˢ Ioc 0 H
def primitive (q V H : ℕ) := (candidates q V H).filter fun z => z.1.Coprime z.2

private theorem period_count (q A K : ℕ) :
    ((Ico A (A+K*q)).filter (Nat.Coprime q)).card = K*q.totient := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←add_assoc,←Ico_union_Ico_eq_Ico (show A ≤ A+k*q by omega)
      (show A+k*q ≤ A+k*q+q by omega),filter_union,card_union_of_disjoint,ih,
        Nat.filter_coprime_Ico_eq_totient,Nat.succ_mul]
    exact disjoint_filter_filter (disjoint_left.mpr (fun x hx hy =>
      (mem_Ico.mp hx).2.not_ge (mem_Ico.mp hy).1))

private theorem window_count (q K : ℕ) :
    ((window (K*q)).filter (Nat.Coprime q)).card = K*q.totient := by
  have hw : window (K*q) = Ico (K*q+1) (K*q+1+K*q) := by
    ext x; simp only [window,mem_Ioc,mem_Ico]; omega
  rw [hw,period_count]

private def vd (V p : ℕ) := (window V).filter (fun v => p∣v)
private def ad (H p : ℕ) := (Ioc 0 H).filter (fun a => p∣a)

private theorem count_vd (V p : ℕ) (hp : 0 < p) : ((vd V p).card:ℚ) ≤ V/(p:ℚ)+1 := by
  have e := Ioc_union_Ioc_eq_Ioc (a:=0) (b:=V) (c:=2*V) (by omega) (by omega)
  have dis := Ioc_disjoint_Ioc_of_le (a:=0) (b:=V) (c:=V) (d:=2*V) le_rfl
  have eq : V/p + (vd V p).card = (2*V)/p := by
    rw [←Nat.Ioc_filter_dvd_card_eq_div V p,←Nat.Ioc_filter_dvd_card_eq_div (2*V) p]
    unfold vd window
    rw [←card_union_of_disjoint (disjoint_filter_filter dis),←filter_union,e]
  have h₁ := Nat.div_add_mod V p
  have h₂ := Nat.mod_lt V hp
  have h₃ := Nat.div_mul_le_self (2*V) p
  have h₄ : (vd V p).card*p ≤ V+p := by
    have E := congrArg (·*p) eq
    dsimp only at E
    rw [add_mul] at E
    rw [mul_comm p] at h₁
    omega
  have H : ((vd V p).card:ℚ)*p ≤ V+p := by exact_mod_cast h₄
  have hpos : (0:ℚ)<p := by exact_mod_cast hp
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hpos).mpr
  linarith

private theorem prime_bad (V H : ℕ) (p : ℕ) (hp : p.Prime) :
    (((vd V p) ×ˢ (ad H p)).card:ℚ) ≤ (V:ℚ)*H*(1/(p:ℚ)^2)+H := by
  rw [card_product,Nat.cast_mul]
  have hpos : (0:ℚ)<p := by exact_mod_cast hp.pos
  have ha : ((ad H p).card:ℚ) ≤ H/(p:ℚ) := by
    rw [ad,Nat.Ioc_filter_dvd_card_eq_div,le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self H p
  have hh := mul_le_mul (count_vd V p hp.pos) ha (Nat.cast_nonneg _) (by positivity)
  apply hh.trans
  have ha' : (H:ℚ)/p ≤ H := div_le_self (by positivity) (by exact_mod_cast hp.one_le)
  calc _ = (V:ℚ)*H*(1/(p:ℚ)^2)+H/p := by ring
       _ ≤ _ := by linarith

/-- At least a fixed proportion of a complete aligned rectangle survives the common-prime sieve. -/
theorem block_count (q H : ℕ) (hq : 0 < q) (hφ : q ≤ 2*q.totient) :
    (400*H*q)*H ≤ 200*(primitive q (400*H*q) H).card := by
  let V := 400*H*q
  let C := candidates q V H
  let G := primitive q V H
  let P := (Ioc 0 H).filter Nat.Prime
  let F := fun p => vd V p ×ˢ ad H p
  have cover : C ⊆ G ∪ P.biUnion F := by
    intro z hz
    by_cases hc : z.1.Coprime z.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hc⟩)
    obtain ⟨p,hp,pv,pa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨hv,ha⟩ := mem_product.mp hz
    have ha' := mem_Ioc.mp ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hp.pos,(Nat.le_of_dvd ha'.1 pa).trans ha'.2⟩,hp⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1,pv⟩,mem_filter.mpr ⟨ha,pa⟩⟩⟩)
  have ccard : C.card=400*H*q.totient*H := by simp [C,candidates,V,window_count]
  have hsum : (C.card:ℚ) ≤ G.card+∑ p ∈ P, ((F p).card:ℚ) := by
    exact_mod_cast (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le) _))
  have hs : ∑ p ∈ P, ((F p).card:ℚ) ≤ (V:ℚ)*H*(49/100)+H^2 := by
    calc _ ≤ ∑ p ∈ P, ((V:ℚ)*H*(1/(p:ℚ)^2)+H) :=
             sum_le_sum fun p hp => prime_bad V H p (mem_filter.mp hp).2
         _ = (V:ℚ)*H*(∑ p ∈ P, 1/(p:ℚ)^2) + P.card*H := by
               rw [sum_add_distrib,←mul_sum];simp
         _ ≤ _ := by
           have hP : P.card ≤ H := (card_le_card (filter_subset _ _)).trans (by simp)
           have hP' : (P.card:ℚ) ≤ H := by exact_mod_cast hP
           have h₁ := mul_le_mul_of_nonneg_left (prime_square_sum H) (show 0 ≤ (V:ℚ)*H by positivity)
           have h₂ := mul_le_mul_of_nonneg_right hP' (show (0:ℚ)≤H by positivity)
           change (V:ℚ)*H*(∑ p ∈ P, 1/(p:ℚ)^2) ≤ _ at h₁
           linarith
  change V*H ≤ 200*G.card
  have dens : V*H ≤ 2*C.card := by rw [ccard]; dsimp [V];nlinarith [Nat.mul_le_mul_right (400*H*H) hφ]
  have hr : H*H*400 ≤ V*H := by dsimp [V];nlinarith [Nat.mul_le_mul_right (400*H*H) hq]
  have D : (V:ℚ)*H ≤ 2*C.card := by exact_mod_cast dens
  have R : (H:ℚ)*H*400 ≤ V*H := by exact_mod_cast hr
  exact_mod_cast (show (V:ℚ)*H ≤ 200*G.card by nlinarith)

/-- The portion of the target ratio sum with second coordinate in one dyadic interval. -/
def band (N q V : ℕ) := (ratioPairs N q).filter (fun z => z.2 ∈ window V)

private def ratio (q : ℕ) (z : ℕ × ℕ) := (z.1-q*z.2,z.1)

private lemma primitive_spec {q H : ℕ} {z : ℕ × ℕ} (h : z ∈ primitive q (400*H*q) H) :
    z.1 ∈ window (400*H*q) ∧ q.Coprime z.1 ∧ z.2 ∈ Ioc 0 H ∧ z.1.Coprime z.2 := by
  obtain ⟨hc,ha⟩ := mem_filter.mp h
  obtain ⟨hv,hh⟩ := mem_product.mp hc
  exact ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2,hh,ha⟩

private theorem ratio_subset {q H N : ℕ} (hq : 0<q) (hV : 4*(400*H*q) ≤ N) :
    (primitive q (400*H*q) H).image (ratio q) ⊆ band N q (400*H*q) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hv,hc,ha,hcop⟩ := primitive_spec hw
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hv
  obtain ⟨a₁,a₂⟩ := mem_Ioc.mp ha
  have qa : q*w.2 < w.1 := by
    have H := Nat.mul_le_mul_left q a₂
    nlinarith
  let u := w.1-q*w.2
  have eq : u+q*w.2 = w.1 := Nat.sub_add_cancel qa.le
  have hn : w.1 ≤ N/2 := by omega
  have hu : u < w.1 := by dsimp [u];have := Nat.mul_pos hq a₁;omega
  have hq' := hc.symm.mul_right hcop
  have hred : u.Coprime (q*w.2) := (Nat.coprime_sub_self_left qa.le).mpr hq'
  have huv : u.Coprime w.1 := by
    rw [←eq];exact Nat.coprime_self_add_right.mpr hred
  have hmod : u%q = w.1%q := by simpa using congrArg (·%q) eq
  have huc : u.Coprime q := (Nat.coprime_mul_iff_right.mp hred).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.sub_pos_of_lt qa,hu.le.trans hn⟩,
    mem_Ioc.mpr ⟨Nat.zero_lt_of_lt lo,hn⟩⟩,hu,hmod,huv,huc⟩,hv⟩

private theorem ratio_inj {q H : ℕ} (hq : 0<q) : Set.InjOn (ratio q) ↑(primitive q (400*H*q) H) := by
  intro a ha b hb he
  have v := congrArg Prod.snd he
  have u := congrArg Prod.fst he
  change a.1=b.1 at v
  change a.1-q*a.2=b.1-q*b.2 at u
  have bound (z : ℕ × ℕ) (hz : z ∈ primitive q (400*H*q) H) : q*z.2 ≤ z.1 := by
    obtain ⟨hv,_,ha,_⟩ := primitive_spec hz
    have h₁ := (mem_Ioc.mp hv).1
    have h₂ := Nat.mul_le_mul_left q (mem_Ioc.mp ha).2
    nlinarith
  have a₀ := bound a ha
  have b₀ := bound b hb
  exact Prod.ext v (Nat.eq_of_mul_eq_mul_left hq (by omega))

/-- One complete block contributes a uniform multiple of `N²/q`, including integer rounding. -/
theorem block_weight (q H N : ℕ) (hq : 0<q) (hH : 0<H) (hφ : q ≤ 2*q.totient)
    (hV : 4*(400*H*q) ≤ N) :
    N^2 ≤ 1280000*q*∑ z ∈ band N q (400*H*q), (N/z.2)^2 := by
  let V := 400*H*q
  let G := primitive q V H
  let S := band N q V
  let B := N/(2*V)
  have vp : 0 < V := by dsimp [V]; positivity
  have bp : 0 < B := Nat.div_pos (by dsimp [V] at *;omega) (by omega)
  have ceil : N ≤ 4*V*B := by
    have h₁ := Nat.div_add_mod N (2*V)
    have h₂ := Nat.mod_lt N (show 0<2*V by omega)
    change N ≤ 4*V*(N/(2*V))
    change 0<N/(2*V) at bp
    nlinarith [Nat.mul_le_mul_left (2*V) bp]
  have cl := block_count q H hq hφ
  change V*H ≤ 200*G.card at cl
  have volume : V^2 ≤ 80000*q*G.card := by
    have hh := Nat.mul_le_mul_left (400*q) cl
    dsimp [V] at hh ⊢; nlinarith
  have cards : G.card ≤ S.card := by
    rw [←card_image_of_injOn (ratio_inj hq)];exact card_le_card (ratio_subset hq hV)
  have total : G.card*B^2 ≤ ∑ z ∈ S, (N/z.2)^2 := by
    calc _ ≤ S.card*B^2 := Nat.mul_le_mul_right _ cards
         _ = ∑ _z ∈ S, B^2 := by simp
         _ ≤ _ := sum_le_sum fun z hz => by
           have zv := (mem_filter.mp hz).2
           have h₁ := (mem_Ioc.mp zv).1
           have h₂ := (mem_Ioc.mp zv).2
           exact Nat.pow_le_pow_left (Nat.div_le_div_left h₂ (by omega)) 2
  calc N^2 ≤ (4*V*B)^2 := Nat.pow_le_pow_left ceil _
       _ = 16*V^2*B^2 := by ring
       _ ≤ 16*(80000*q*G.card)*B^2 := by gcongr
       _ = 1280000*q*(G.card*B^2) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ total

/-- Sum over `J` complete, pairwise disjoint dyadic windows. -/
theorem finite_dyadic (N q J : ℕ) (hq : 0<q) (hφ : q ≤ 2*q.totient)
    (hfit : 1600*2^J*q ≤ N) :
    J*N^2 ≤ 1280000*q*ratioWeight N q := by
  let V (j : ℕ) := 400*2^j*q
  let S (j : ℕ) := band N q (V j)
  have sep {a b : ℕ} (h : a<b) : 2*V a ≤ V b := by
    have hh : 2^(a+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) h
    rw [pow_succ] at hh
    dsimp [V];nlinarith [Nat.mul_le_mul_right (400*q) hh]
  have dis : (range J:Set ℕ).PairwiseDisjoint S := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro z za zb
    have ha := mem_Ioc.mp (mem_filter.mp za).2
    have hb := mem_Ioc.mp (mem_filter.mp zb).2
    rcases lt_or_gt_of_ne hab with h|h
    · have h' := sep h;omega
    · have h' := sep h;omega
  have sub : (range J).biUnion S ⊆ ratioPairs N q := by
    intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hj).1
  calc J*N^2 = ∑ _j ∈ range J, N^2 := by simp
       _ ≤ ∑ j ∈ range J, 1280000*q*(∑ z ∈ S j, (N/z.2)^2) := by
          apply sum_le_sum;intro j hj
          apply block_weight q (2^j) N hq (by positivity) hφ
          have hh := Nat.pow_le_pow_right (show 0<2 by decide) (mem_range.mp hj).le
          nlinarith [Nat.mul_le_mul_right (1600*q) hh]
       _ = 1280000*q*∑ z ∈ (range J).biUnion S, (N/z.2)^2 := by rw [←mul_sum,sum_biUnion dis]
       _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

private lemma room (j : ℕ) (hj : 20 ≤ j) : 1600*(2*j+2) ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ];omega

/-- A numerical lower bound for all good denominators up to `log N`, at the same explicit cutoff. -/
theorem logarithmic_weight {N q : ℕ} (hN : 2^40 ≤ N) (hq : 0<q)
    (hlog : (q:ℝ) ≤ Real.log N) (hφ : q≤2*q.totient) :
    (1/5120000:ℝ)*N^2*Real.log N ≤ q*(ratioWeight N q:ℝ) := by
  let M := Nat.log 2 N
  let J := M/2
  have hM : 40 ≤ M := Nat.le_log_of_pow_le (by decide) hN
  have hp : N ≠ 0 := by omega
  have hnt := Nat.lt_pow_succ_log_self (show 1<2 by decide) N
  have hnR : (N:ℝ) < (2:ℝ)^(M+1) := by exact_mod_cast hnt
  have hr := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hp) hnR.le
  rw [Real.log_pow] at hr
  have hl₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl : Real.log N ≤ (M+1:ℕ) := hr.trans (by nlinarith [mul_le_mul_of_nonneg_left hl₂ (Nat.cast_nonneg (α:=ℝ) (M+1))])
  have qm : q ≤ M+1 := by exact_mod_cast hlog.trans hl
  have ht : 1600*q ≤ 2^J := (Nat.mul_le_mul_left _ (show q ≤ 2*J+2 by dsimp [J];omega)).trans
    (room J (by dsimp [J];omega))
  have fit : 1600*2^J*q ≤ N := by
    calc _ = 1600*q*2^J := by ring
         _ ≤ 2^J*2^J := Nat.mul_le_mul_right _ ht
         _ = 2^(J+J) := (pow_add _ _ _).symm
         _ ≤ 2^M := Nat.pow_le_pow_right (by decide) (by dsimp [J];omega)
         _ ≤ _ := Nat.pow_log_le_self _ hp
  have hf := finite_dyadic N q J hq hφ fit
  have F : (J:ℝ)*N^2 ≤ 1280000*q*(ratioWeight N q:ℝ) := by exact_mod_cast hf
  have jl : (M+1:ℕ) ≤ 4*J := by dsimp [J];omega
  have p := mul_le_mul_of_nonneg_right (hl.trans (by exact_mod_cast jl : ((M+1:ℕ):ℝ) ≤ 4*J))
    (show (0:ℝ) ≤ N^2 by positivity)
  nlinarith

/-- The reciprocal-square sum over primitive ratios is uniformly at least a constant times `log N / q`. -/
theorem reciprocal_square_lower {N q : ℕ} (hN : 2^40 ≤ N) (hq : 0<q)
    (hlog : (q:ℝ) ≤ Real.log N) (hφ : q≤2*q.totient) :
    (1/5120000:ℝ)*Real.log N/q ≤ ∑ z ∈ ratioPairs N q, 1/(z.2:ℝ)^2 := by
  have W := logarithmic_weight hN hq hlog hφ
  have hW : (ratioWeight N q:ℝ) ≤ (N:ℝ)^2 * ∑ z ∈ ratioPairs N q, 1/(z.2:ℝ)^2 := by
    rw [ratioWeight,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro z hz
    have hv := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hz).1).2).1
    have hz' : (0:ℝ)<z.2 := by exact_mod_cast hv
    have div : ((N/z.2:ℕ):ℝ) ≤ (N:ℝ)/z.2 := by
      rw [le_div_iff₀ hz'];exact_mod_cast Nat.div_mul_le_self N z.2
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) div 2).trans_eq (by ring)
  have Np : (0:ℝ)<N^2 := pow_pos (by exact_mod_cast (show 0<N by omega)) 2
  rw [div_le_iff₀ (by exact_mod_cast hq)]
  apply le_of_mul_le_mul_right (a := (N:ℝ)^2) _ Np
  have h := W.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  linarith

/-- The uniform estimate in the form used for the rational-slice deficit. -/
theorem uniform_ratio_weight : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ q ∈ Icc 2 ⌊Real.log (N:ℝ)⌋₊, q≤2*q.totient →
      c*N^2*Real.log N ≤ q*(ratioWeight N q:ℝ) := by
  refine ⟨1/5120000,by norm_num,Filter.eventually_atTop.mpr ⟨2^40,?_⟩⟩
  intro N hN q hq hφ
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  apply logarithmic_weight hN (by omega) _ hφ
  exact (by exact_mod_cast h₂ : (q:ℝ) ≤ ⌊Real.log (N:ℝ)⌋₊).trans
    (Nat.floor_le (Real.log_natCast_nonneg N))

end MOResearchNotes.ParabolaDyadicSlices
