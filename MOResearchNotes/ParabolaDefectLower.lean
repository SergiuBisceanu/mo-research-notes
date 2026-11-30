import MOResearchNotes.ParabolaIncidence

/-! A logarithmic lower bound from crossings on vertical integer slices. -/
namespace MOResearchNotes.ParabolaDefectLower
open Finset Filter MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaIntersections
open scoped BigOperators Topology Classical

noncomputable def zetaBound : ℝ := ∑' j : ℕ, 1/(j:ℝ)^2

private theorem zeta_positive : 0<zetaBound := by
  apply lt_of_lt_of_le (b := 1) zero_lt_one
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).sum_le_tsum ({1} : Finset ℕ)
    (fun i _ => by positivity)
  simpa [zetaBound] using h

/-- Summing the divisor identity for the totient gives the required harmonic
mass, uniformly in the cutoff and without a prime number theorem. -/
theorem harmonic_totient (N : ℕ) :
    Real.log (N+1) ≤ (∑ d ∈ Icc 1 N, (d.totient:ℝ)/(d:ℝ)^2)*zetaBound := by
  classical
  let S := (Icc 1 N).sigma Nat.divisors
  let T := Icc 1 N ×ˢ Icc 1 N
  let split : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,x.1/x.2)
  let W := fun x : ℕ × ℕ => ((x.1.totient:ℝ)/(x.1:ℝ)^2)*(1/(x.2:ℝ)^2)
  have spec (x) (hx : x ∈ S) : (split x).1 ∣ x.1 ∧ 0 < x.1 ∧
      0 < (split x).1 ∧ (split x).1 ≤ x.1 ∧ x.1 ≤ N := by
    obtain ⟨hm,hd⟩ := Finset.mem_sigma.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hdv,_⟩ := Nat.mem_divisors.mp hd
    exact ⟨hdv,h₁,Nat.pos_of_dvd_of_pos hdv h₁,Nat.le_of_dvd h₁ hdv,h₂⟩
  have hinj : Set.InjOn split ↑S := by
    intro x hx y hy he
    have H₁ := congrArg Prod.fst he
    have H₂ := congrArg Prod.snd he
    change x.2 = y.2 at H₁
    change x.1/x.2=y.1/y.2 at H₂
    have eq := congrArg₂ (·*·) H₂ H₁
    dsimp only at eq
    rw [Nat.div_mul_cancel (show x.2 ∣ x.1 from (spec x hx).1),
      Nat.div_mul_cancel (show y.2 ∣ y.1 from (spec y hy).1)] at eq
    cases x; cases y; simp_all
  have hsub : S.image split ⊆ T := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨_,_,hd,hle,hN⟩ := spec x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hle.trans hN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hle hd,(Nat.div_le_self _ _).trans hN⟩⟩
  have he (m : ℕ) (hm : m ∈ Icc 1 N) :
      (m:ℝ)⁻¹ = ∑ d ∈ m.divisors, W (split ⟨m,d⟩) := by
    have hm₀ : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 by have := (mem_Icc.mp hm).1;omega)
    calc (m:ℝ)⁻¹ = (∑ d ∈ m.divisors, (d.totient:ℝ))/(m:ℝ)^2 := by
             rw [← Nat.cast_sum,Nat.sum_totient];field_simp
         _ = _ := by
           rw [Finset.sum_div]
           apply sum_congr rfl
           intro d hd
           have h := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
           have H : ((m/d : ℕ):ℝ)*d=m := by exact_mod_cast h
           change _ = (d.totient:ℝ)/(d:ℝ)^2*(1/((m/d : ℕ):ℝ)^2)
           rw [←H,mul_pow]
           ring
  calc Real.log (N+1) ≤ (harmonic N:ℝ) := by simpa using log_add_one_le_harmonic N
       _ = ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
       _ = ∑ x ∈ S.image split, W x := by
             rw [Finset.sum_image hinj]
             change _ = ∑ x ∈ (Icc 1 N).sigma Nat.divisors, W (split x)
             rw [Finset.sum_sigma];exact sum_congr rfl he
       _ ≤ ∑ x ∈ T, W x := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [W]; positivity)
       _ = (∑ d ∈ Icc 1 N, (d.totient:ℝ)/(d:ℝ)^2)*(∑ j ∈ Icc 1 N, 1/(j:ℝ)^2) := by
             simp only [T,W,Finset.sum_product,Finset.sum_mul,Finset.mul_sum]
             rw [Finset.sum_comm]
       _ ≤ _ := by
             apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => by positivity)
             exact (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).sum_le_tsum _
               (fun j _ => by positivity)

def energy (N : ℕ) : ℕ := ∑ d ∈ Icc 2 N, d.totient*(N/d)^2

private theorem floor_half {N d : ℕ} (h₁ : 0<d) (h₂ : d≤N) : N ≤ 2*(N/d)*d := by
  have hmod := Nat.mod_lt N h₁
  have hsum := Nat.mod_add_div N d
  have hdiv := Nat.div_pos h₂ h₁
  nlinarith [Nat.mul_le_mul_right d hdiv]

theorem energy_lower (N : ℕ) (hN : 0<N) :
    (N:ℝ)^2*Real.log (N+1) ≤ 4*((N:ℝ)^2+energy N)*zetaBound := by
  have floorTerm (d : ℕ) (hd : d ∈ Icc 1 N) :
      (N:ℝ)^2*((d.totient:ℝ)/(d:ℝ)^2) ≤ 4*(d.totient*(N/d)^2:ℕ) := by
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
    have H : (N:ℝ) ≤ 2*(↑(N/d):ℝ)*d := by exact_mod_cast floor_half hd₁ hd₂
    have H' := pow_le_pow_left₀ (by positivity) H 2
    have hdpos : (0:ℝ)<d := by exact_mod_cast hd₁
    push_cast
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hdpos)]
    nlinarith [mul_le_mul_of_nonneg_left H' (by positivity : 0 ≤ (d.totient:ℝ))]
  have hsum := Finset.sum_le_sum floorTerm
  rw [←Finset.mul_sum, ←Finset.mul_sum,←Nat.cast_sum] at hsum
  have hi : Icc 1 N=insert 1 (Icc 2 N) := by ext i; simp;omega
  have ht : (∑ d ∈ Icc 1 N, d.totient*(N/d)^2) = N^2+energy N := by
    rw [hi,Finset.sum_insert (by simp)]
    simp [energy]
  rw [ht] at hsum
  calc (N:ℝ)^2*Real.log (N+1) ≤ (N:ℝ)^2*((∑ d ∈ Icc 1 N, (d.totient:ℝ)/(d:ℝ)^2)*zetaBound) :=
             mul_le_mul_of_nonneg_left (harmonic_totient N) (sq_nonneg _)
       _ = _ := (mul_assoc _ _ _).symm
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ zeta_positive.le
         simpa [energy] using hsum

abbrev Pattern := Σ _ : ℕ, ℕ × ℕ × ℕ

def families (N : ℕ) : Finset Pattern :=
  (Icc 2 N).sigma fun v =>
    ((range v).filter (Nat.Coprime v)) ×ˢ (Icc 1 (N/v) ×ˢ Icc 1 (N/v))

private theorem families_card (N : ℕ) : (families N).card = energy N := by
  simp [families,energy,Finset.card_sigma,← Nat.totient_eq_card_coprime,pow_two]

private theorem family_spec {N v u a b : ℕ} (h : (⟨v,u,a,b⟩ : Pattern) ∈ families N) :
    0<u ∧ u<v ∧ v.Coprime u ∧ 0<a ∧ 0<b ∧ a*v≤N ∧ b*v≤N := by
  obtain ⟨hv,hr⟩ := Finset.mem_sigma.mp h
  obtain ⟨hv₂,hvN⟩ := mem_Icc.mp hv
  obtain ⟨hu,hab⟩ := Finset.mem_product.mp hr
  obtain ⟨hu',hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨ha₀,haN⟩ := mem_Icc.mp ha
  obtain ⟨hb₀,hbN⟩ := mem_Icc.mp hb
  have huv := mem_range.mp hu'
  dsimp only at hv₂ hvN huv hcop ha₀ haN hb₀ hbN
  have hu₀ : 0<u := by
    by_contra! h'
    have e : u=0 := by omega
    rw [e,Nat.coprime_zero_right] at hcop
    omega
  exact ⟨hu₀,huv,hcop,ha₀,hb₀,(Nat.le_div_iff_mul_le (by omega)).mp haN,
    (Nat.le_div_iff_mul_le (by omega)).mp hbN⟩

private def drawing (m v u a b : ℕ) : Four := ⟨m-a*v,m-a*u,m+b*u,m+b*v⟩
private def height (m h : ℕ) : Point := (m,(m:ℚ)^2+h)

private theorem geometric_facts {N n m v u a b : ℕ} (h : (⟨v,u,a,b⟩ : Pattern) ∈ families N)
    (hm : N ≤ m) (ht : m + N < n) :
    (drawing m v u a b).ordered ∧ (drawing m v u a b).support ∈ quadruples n ∧
    hit (drawing m v u a b).support=height m ((a*v)*(b*u)) := by
  obtain ⟨hu,huv,_,ha,hb,hav,hbv⟩ := family_spec h
  have auv := Nat.mul_lt_mul_of_pos_left huv ha
  have buv := Nat.mul_lt_mul_of_pos_left huv hb
  have qord : (drawing m v u a b).ordered := by
    simp only [drawing,Four.ordered]
    have := Nat.mul_pos hb hu
    omega
  have qlast : (drawing m v u a b).d < n := by dsimp [drawing];omega
  obtain ⟨qmem,qhit⟩ := finset_of_four _ qord qlast
  refine ⟨qord,qmem,qhit.trans ?_⟩
  have hdiv : 0 < (b:ℚ)*v+(a:ℚ)*v-b*u-a*u := by
    have H₁ : (a:ℚ)*u<a*v := by exact_mod_cast auv
    have H₂ : (b:ℚ)*u<b*v := by exact_mod_cast buv
    linarith
  have hloc : (((m:ℚ)-a*u)*(m+b*v)-((m:ℚ)-a*v)*(m+b*u)) /
      (((m:ℚ)-a*u)+(m+b*v)-((m:ℚ)-a*v)-(m+b*u)) = (m:ℚ) := by
    apply (div_eq_iff (by linarith : ((m:ℚ)-a*u)+(m+b*v)-((m:ℚ)-a*v)-(m+b*u)≠0)).mpr
    ring
  have avm : a*v ≤ m := by omega
  have aum : a*u ≤ m := by omega
  simp only [Four.point,drawing,crossing,height,Nat.cast_sub avm,Nat.cast_sub aum,Nat.cast_add,Nat.cast_mul,hloc,chord,Prod.mk.injEq,true_and]
  ring

private theorem scale_unique {v u a b w t c d : ℕ} (hcop : v.Coprime u)
    (hcop' : w.Coprime t) (ha : 0<a) (hv : 0<v)
    (h₁ : a*v=c*w) (h₂ : a*u=c*t) (h₃ : b*v=d*w) :
    v=w ∧ u=t ∧ a=c ∧ b=d := by
  have h := congrArg₂ Nat.gcd h₁ h₂
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,hcop.gcd_eq_one,hcop'.gcd_eq_one,mul_one,mul_one] at h
  subst c
  have vw := Nat.eq_of_mul_eq_mul_left ha h₁
  subst w
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha h₂,rfl,Nat.eq_of_mul_eq_mul_right hv h₃⟩

private def familySupport (x : ℕ × Pattern) :=
  (drawing x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).support

private theorem image_loss {n : ℕ} (S : Finset (Finset ℕ)) (h : S⊆quadruples n) :
    S.card ≤ n.choose 4-(points n).card+(S.image hit).card := by
  have sub : points n ⊆ (S.image hit) ∪ (((quadruples n) \ S).image hit) := by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
    by_cases h' : s∈S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,h',rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,Finset.mem_sdiff.mpr ⟨hs,h'⟩,rfl⟩)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hi : (((quadruples n) \ S).image hit).card ≤ ((quadruples n) \ S).card := Finset.card_image_le
  have hs := Finset.card_sdiff_add_card_eq_card h
  have hall : (quadruples n).card=n.choose 4 := by simp [quadruples]
  omega

/-- All reduced-ratio chords in N independent vertical slices. Their images
lie at N² heights per slice, irrespective of how many chords meet there. -/
theorem finite_defect (N n : ℕ) (hn : 3*N≤n) :
    N*energy N ≤ n.choose 4-(points n).card+N*N^2 := by
  let centers := Ico N (2*N)
  let J := centers ×ˢ families N
  let S := J.image familySupport
  have localfacts {m v u a b : ℕ} (hx : (m,⟨v,u,a,b⟩) ∈ J) :=
    geometric_facts (n := n) (Finset.mem_product.mp hx).2 (Finset.mem_Ico.mp (Finset.mem_product.mp hx).1).1
      (by have := (Finset.mem_Ico.mp (Finset.mem_product.mp hx).1).2;omega)
  have hi : Set.InjOn familySupport ↑J := by
    rintro ⟨m,v,u,a,b⟩ hm ⟨l,w,t,c,d⟩ hl he
    have M := localfacts hm
    have L := localfacts hl
    have pts := M.2.2.symm.trans ((congrArg hit he).trans L.2.2)
    have ml := congrArg Prod.fst pts
    change (m:ℚ)=(l:ℚ) at ml
    have e : m=l := by exact_mod_cast ml
    subst l
    have q := support_injective M.1 L.1 he
    obtain ⟨hu,huv,hcop,ha,hb,hav,hbv⟩ := family_spec (Finset.mem_product.mp hm).2
    obtain ⟨ht,htw,hcop',hc,hd,hcw,hdw⟩ := family_spec (Finset.mem_product.mp hl).2
    have q₁ := congrArg Four.a q;have q₂ := congrArg Four.b q;have q₃ := congrArg Four.d q
    simp only [drawing] at q₁ q₂ q₃
    have mN : N ≤ m := (Finset.mem_Ico.mp (Finset.mem_product.mp hm).1).1
    have h₁ : a*v=c*w := by omega
    have au := Nat.mul_le_mul_left a huv.le; have ct := Nat.mul_le_mul_left c htw.le
    have h₂ : a*u=c*t := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := scale_unique (b:=b) (d:=d) hcop hcop' ha (by omega) h₁ h₂ (by omega)
    rfl
  have hcard : S.card=N*energy N := by
    rw [show S=J.image familySupport from rfl,Finset.card_image_of_injOn hi]
    simp [J,centers,families_card];omega
  have hsub : S ⊆ quadruples n := by
    intro s hs
    obtain ⟨⟨m,v,u,a,b⟩,hx,rfl⟩ := Finset.mem_image.mp hs
    exact (localfacts hx).2.1
  let grid := centers ×ˢ Icc 1 (N^2)
  have hgrid : S.image hit ⊆ grid.image (fun x => height x.1 x.2) := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨m,v,u,a,b⟩,hx,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,hpat⟩ := Finset.mem_product.mp hx
    obtain ⟨hu,huv,_,ha,hb,hav,hbv⟩ := family_spec hpat
    apply Finset.mem_image.mpr
    refine ⟨(m,(a*v)*(b*u)),Finset.mem_product.mpr ⟨hm,Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha (lt_trans hu huv)) (Nat.mul_pos hb hu),?_⟩⟩,
      (localfacts hx).2.2.symm⟩
    rw [pow_two]
    exact Nat.mul_le_mul hav ((Nat.mul_le_mul_left b huv.le).trans hbv)
  have hg := (Finset.card_le_card hgrid).trans (Finset.card_image_le)
  have hgcard : grid.card=N*N^2 := by simp [grid,centers];omega
  have h := image_loss S hsub
  omega

/-- The actual number of distinct rational (equivalently, real) interior
intersections has a deficit of order at least n³ log n. -/
theorem logarithmic_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^3*Real.log n ≤ ((n.choose 4-(points n).card : ℕ):ℝ) := by
  refine ⟨(8192*zetaBound)⁻¹, inv_pos.mpr (mul_pos (by norm_num) zeta_positive), ?_⟩
  let B := ⌈Real.exp (16*zetaBound)⌉₊
  filter_upwards [eventually_ge_atTop (4*B+16)] with n hn
  let N := n/4
  have hN : 4≤N := by dsimp [N];omega
  have hn' : 3*N≤n := by dsimp [N];omega
  have hscale : n ≤ 8*N := by dsimp [N];omega
  have hsq : n ≤ (N+1)^2 := by
    have H := Nat.mul_le_mul_right N hN
    have ht : n ≤ 4*N+3 := by dsimp [N];omega
    nlinarith
  have expbound : Real.exp (16*zetaBound) ≤ (N:ℝ)+1 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show B≤N+1 by dsimp [N];omega))
  have hl := (Real.le_log_iff_exp_le (by positivity : 0<(N:ℝ)+1)).mpr expbound
  have hlog' := Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by
    exact_mod_cast hsq : (n:ℝ) ≤ ((N:ℝ)+1)^2)
  rw [Real.log_pow] at hlog'
  have hlog₀ : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  let D := n.choose 4-(points n).card
  have hE := energy_lower N (by omega)
  have hgeo : (N:ℝ)*energy N ≤ (D:ℝ)+(N:ℝ)^3 := by
    exact_mod_cast (show N*energy N ≤ D+N^3 by simpa [D,pow_succ,Nat.mul_comm] using finite_defect N n hn')
  have H := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ)≤N)
  have G := mul_le_mul_of_nonneg_left hgeo (mul_nonneg (by norm_num : (0:ℝ)≤4) zeta_positive.le)
  have M := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ)≤(N:ℝ)^3)
  have Q : (N:ℝ)^3*Real.log ((N:ℝ)+1) ≤ 8*zetaBound*D := by nlinarith only [H,G,M]
  have hsc : (n:ℝ)^3≤(8*(N:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hscale) 3
  have J := mul_le_mul_of_nonneg_right hsc hlog₀
  have L := mul_le_mul_of_nonneg_left hlog' (by positivity : 0≤(N:ℝ)^3)
  change _ ≤ (D:ℝ)
  rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (mul_pos (by norm_num) zeta_positive)]
  norm_num at L
  linear_combination J + 512*L + 1024*Q

end MOResearchNotes.ParabolaDefectLower
