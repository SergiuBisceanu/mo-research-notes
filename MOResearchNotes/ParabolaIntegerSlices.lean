import MOResearchNotes.ParabolaRationalSlices

/-! All crossing pairs on an integral vertical, parameterized by primitive
ratios in their rectangular box of offsets. -/
namespace MOResearchNotes.ParabolaIntegerSlices
open Finset MOResearchNotes.ParabolaRationalSlices MOResearchNotes.ParabolaIncidence
open MOResearchNotes.ParabolaIntersections
open scoped Classical

private abbrev Parameters := Σ _ : ℕ, ℕ × ℕ × ℕ

private def rectangle (a b : ℕ) : Finset Parameters :=
  (Icc 2 (min a b)).sigma fun v =>
    ((range v).filter (Nat.Coprime v)) ×ˢ (Icc 1 (a/v) ×ˢ Icc 1 (b/v))

private def ratio (t : Parameters) : Ratio := ⟨t.2.1,t.1,t.2.2.1,t.2.2.2⟩

private theorem ratio_inj : Function.Injective ratio := by
  rintro ⟨v,u,k,l⟩ ⟨V,U,K,L⟩ h
  simp [ratio] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

private theorem rect_mem {a b v u k l : ℕ} :
    (⟨v,u,k,l⟩ : Parameters) ∈ rectangle a b ↔
    0<u ∧ u<v ∧ u.Coprime v ∧ 0<k ∧ 0<l ∧ k*v≤a ∧ l*v≤b := by
  simp only [rectangle,mem_sigma,mem_Icc,le_min_iff,mem_product,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨h₂,-⟩,⟨hu,hc⟩,⟨hk,hk'⟩,hl,hl'⟩
    have hp : 0<u := by
      by_contra! h
      have hz : u=0 := Nat.eq_zero_of_le_zero h
      rw [hz,Nat.coprime_zero_right] at hc
      omega
    exact ⟨hp,hu,hc.symm,hk,hl,(Nat.le_div_iff_mul_le (by omega)).mp hk',
      (Nat.le_div_iff_mul_le (by omega)).mp hl'⟩
  · rintro ⟨hu,hv,hc,hk,hl,hA,hB⟩
    have h₁ := Nat.mul_le_mul_right v (show 1≤k from hk)
    have h₂ := Nat.mul_le_mul_right v (show 1≤l from hl)
    simp only [one_mul] at h₁ h₂
    exact ⟨⟨by omega,h₁.trans hA,h₂.trans hB⟩,⟨hv,hc.symm⟩,
      ⟨hk,(Nat.le_div_iff_mul_le (by omega)).mpr hA⟩,hl,(Nat.le_div_iff_mul_le (by omega)).mpr hB⟩

private theorem fits {m n : ℕ} (hm : m<n) (t : Parameters) (ht : t∈rectangle m (n-1-m)) :
    Fits n m 1 (ratio t) := by
  obtain ⟨v,u,k,l⟩ := t
  obtain ⟨hu,huv,hcop,hk,hl,hL,hR⟩ := rect_mem.mp ht
  exact ⟨zero_lt_one,hu,huv,hk,hl,hcop,hL,by dsimp [ratio];omega,
    one_dvd _,one_dvd _,one_dvd _,one_dvd _⟩

/-- Factor an equality between two unequal products, orienting the two left
offsets increasingly. The larger primitive coordinate bounds both scales. -/
private theorem factor_offsets {A B C D : ℕ} (ha : 0<A) (hab : A<B) (hc : 0<C)
    (e : B*C=A*D) : ∃ v u k l : ℕ, 0<u ∧ u<v ∧ u.Coprime v ∧ 0<k ∧ 0<l ∧
    k*u=A ∧ k*v=B ∧ l*u=C ∧ l*v=D := by
  let k := A.gcd B
  let u := A/k
  let v := B/k
  have hk : 0<k := Nat.gcd_pos_of_pos_left B ha
  have A' : k*u=A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have B' : k*v=B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hu : 0<u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at A'
    omega
  have hv : u<v := lt_of_mul_lt_mul_left' (a:=k) (A' ▸ B' ▸ hab)
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hk
  have e' : v*C=u*D := Nat.eq_of_mul_eq_mul_left hk (by simpa only [← mul_assoc,A',B'] using e)
  have dv : u ∣ C := cop.dvd_of_dvd_mul_left (e' ▸ dvd_mul_right u D)
  obtain ⟨l,Hl⟩ := dv
  have hl : 0<l := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at Hl
    omega
  refine ⟨v,u,k,l,hu,hv,cop,hk,hl,A',B',by simpa [mul_comm] using Hl.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  calc u*(l*v) = v*C := by rw [Hl];ring
       _ = u*D := e'

private theorem all_drawings {n m : ℕ} (hm : m<n) :
    ((rectangle m (n-1-m)).image fun t => ((ratio t).draw m 1).support) = slice n (m:ℚ) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨-,hs,hx⟩ := hit_ratio (fits hm t ht)
    exact mem_filter.mpr ⟨hs,by simpa using congrArg Prod.fst hx⟩
  · intro hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hn,hc⟩ := mem_powersetCard.mp hs
    let f := ofSet s hc
    have h := sorted_ofSet hc
    change f.a < f.b ∧ f.b < f.c ∧ f.c < f.d at h
    have fs : f.support=s := support_ofSet hc
    have hd : f.d<n := mem_range.mp (hn (fs ▸ (by simp [Four.support] : f.d∈f.support)))
    have px : f.point.1=(m:ℚ) := by simpa [hit,hc,f] using hx
    obtain ⟨H,J⟩ := crossing_on h.1 h.2.1 h.2.2
    change (f.a:ℚ)<f.point.1 ∧ f.point.1<(f.c:ℚ) ∧ chord (f.a:ℚ) f.c f.point.1=f.point.2 at H
    change (f.b:ℚ)<f.point.1 ∧ f.point.1<(f.d:ℚ) ∧ chord (f.b:ℚ) f.d f.point.1=f.point.2 at J
    rw [px] at H J
    have hb : f.b < m := by exact_mod_cast J.1
    have hcm : m<f.c := by exact_mod_cast H.2.1
    have e : (m-f.a)*(f.c-m)=(m-f.b)*(f.d-m) := by
      apply Nat.cast_injective (R:=ℚ)
      push_cast [Nat.cast_sub (show f.a ≤ m by omega),Nat.cast_sub (show f.b ≤ m by omega),
        Nat.cast_sub (show m≤f.c by omega),Nat.cast_sub (show m≤f.d by omega)]
      have eq := H.2.2.trans J.2.2.symm
      dsimp [chord] at eq
      linarith only [eq]
    obtain ⟨v,u,k,l,hu,huv,cop,hk,hl,kA,kB,lC,lD⟩ := factor_offsets (by omega : 0 < m-f.b)
      (by omega : m-f.b < m-f.a) (by omega : 0<f.c-m) e
    refine mem_image.mpr ⟨⟨v,u,k,l⟩,rect_mem.mpr ⟨hu,huv,cop,hk,hl,by omega,by omega⟩,?_⟩
    have he : (ratio ⟨v,u,k,l⟩).draw m 1=f := by
      unfold ratio Ratio.draw
      simp only [Nat.div_one]
      obtain ⟨a,b,c,d⟩ := f
      dsimp only at *
      congr 1 <;> omega
    rw [he,fs]

/-- Exact number of unordered crossing pairs on the vertical line through
vertex `m`, including the two degenerate end slices. -/
theorem integer_slice_count {n m : ℕ} (hm : m<n) :
    (slice n (m:ℚ)).card = ∑ v ∈ Icc 2 (min m (n-1-m)), v.totient*(m/v)*((n-1-m)/v) := by
  rw [← all_drawings hm,card_image_of_injOn]
  · simp [rectangle,Finset.card_sigma,← Nat.totient_eq_card_coprime,Nat.mul_assoc]
  · intro t ht w hw he
    exact ratio_inj (drawing_injective (fits hm t ht) (fits hm w hw) he)

/-- The different crossing points on the slice have integer heights above the
parabola in the full interval of rectangular products. -/
theorem integer_heights {n m : ℕ} (hm : m<n) :
    ((slice n (m:ℚ)).image hit).card ≤ m*(n-1-m) := by
  let line := fun h : ℕ => ((m:ℚ),(m:ℚ)^2+h)
  have sub : (slice n (m:ℚ)).image hit ⊆ (Icc 1 (m*(n-1-m))).image line := by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    rw [← all_drawings hm] at hs
    obtain ⟨⟨v,u,k,l⟩,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨hu,huv,-,hk,hl,hA,hB⟩ := rect_mem.mp ht
    have H := (hit_ratio (fits hm _ ht)).2.2
    have hpos : 0<k*l*u*v := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hk hl) hu) (hu.trans huv)
    have hle : k*l*u*v ≤ m*(n-1-m) := by
      calc k*l*u*v = (k*v)*(l*u) := by ring
           _ ≤ _ := Nat.mul_le_mul hA ((Nat.mul_le_mul_left l huv.le).trans hB)
    exact mem_image.mpr ⟨k*l*u*v,mem_Icc.mpr ⟨hpos,hle⟩,by simpa [ratio,line] using H.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

private theorem floor_bounds (a : ℕ) {v : ℕ} (h : 0<v) :
    (↑(a/v):ℝ) ≤ (a:ℝ)/v ∧ (a:ℝ)/v ≤ (↑(a/v):ℝ)+1 := by
  have hv : (0:ℝ)<v := by exact_mod_cast h
  have h₁ := Nat.div_mul_le_self a v
  have h₂ : a ≤ ((a/v)+1)*v := by
    have H := Nat.mod_add_div a v
    have H' := Nat.mod_lt a h
    rw [add_mul,one_mul,mul_comm (a/v) v]
    omega
  exact ⟨(le_div_iff₀ hv).mpr (by exact_mod_cast h₁),
    (div_le_iff₀ hv).mpr (by exact_mod_cast h₂)⟩

private theorem floor_term (a b : ℕ) {v : ℕ} (h : 0<v) :
    |(a:ℝ)*b*((v.totient:ℝ)/(v:ℝ)^2) - (v.totient*(a/v)*(b/v):ℕ)| ≤ a+b := by
  have hv : (0:ℝ)<v := by exact_mod_cast h
  have ht : (v.totient:ℝ) ≤ v := by exact_mod_cast Nat.totient_le v
  obtain ⟨ha,hA⟩ := floor_bounds a h
  obtain ⟨hb,hB⟩ := floor_bounds b h
  let x : ℝ := ↑(a/v); let y : ℝ := ↑(b/v)
  have he : (a:ℝ)*b*((v.totient:ℝ)/(v:ℝ)^2) - (v.totient*(a/v)*(b/v):ℕ) =
      (v.totient:ℝ)*(((a:ℝ)/v-x)*((b:ℝ)/v) + x*((b:ℝ)/v-y)) := by
    dsimp [x,y];push_cast;ring
  have hAx : 0 ≤ (a:ℝ)/v-x := sub_nonneg.mpr ha
  have hBy : 0 ≤ (b:ℝ)/v-y := sub_nonneg.mpr hb
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hAx (by positivity))
    (mul_nonneg (by dsimp [x];positivity) hBy)))]
  have E₁ : ((a:ℝ)/v-x) * ((b:ℝ)/v) ≤ (b:ℝ)/v := by
    simpa using mul_le_mul_of_nonneg_right (by dsimp [x];linarith : (a:ℝ)/v-x≤1)
      (by positivity : 0≤(b:ℝ)/v)
  have E₂ : x*((b:ℝ)/v-y) ≤ (a:ℝ)/v := by
    calc x*((b:ℝ)/v-y) ≤ x*1 := mul_le_mul_of_nonneg_left (by dsimp [y];linarith) (by dsimp [x];positivity)
         _ ≤ _ := by simpa [x] using ha
  calc (v.totient:ℝ)*_ ≤ (v.totient:ℝ)*((b:ℝ)/v+(a:ℝ)/v) :=
        mul_le_mul_of_nonneg_left (add_le_add E₁ E₂) (by positivity)
       _ ≤ v*((b:ℝ)/v+(a:ℝ)/v) := mul_le_mul_of_nonneg_right ht (by positivity)
       _ = _ := by field_simp;ring

/-- The error from replacing both rectangular scale counts by their real
lengths is at most twice the number of ordered offsets in the box. -/
theorem floor_error (a b : ℕ) :
    |(a:ℝ)*b*(∑ v ∈ Icc 2 (min a b), (v.totient:ℝ)/(v:ℝ)^2) -
      ((∑ v ∈ Icc 2 (min a b), v.totient*(a/v)*(b/v) : ℕ):ℝ)| ≤ 2*a*b := by
  rw [Finset.mul_sum,Nat.cast_sum,←Finset.sum_sub_distrib]
  calc |∑ v ∈ Icc 2 (min a b), _| ≤ ∑ v ∈ Icc 2 (min a b), |(a:ℝ)*b*((v.totient:ℝ)/(v:ℝ)^2) - (v.totient*(a/v)*(b/v):ℕ)| :=
        Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _v ∈ Icc 2 (min a b), ((a:ℝ)+b) := by
         apply sum_le_sum
         intro v h
         exact floor_term a b (by have := (mem_Icc.mp h).1;omega)
       _ ≤ 2*a*b := by
         rw [sum_const,nsmul_eq_mul]
         have h₁ : ((Icc 2 (min a b)).card:ℝ)≤a := by exact_mod_cast (show (Icc 2 (min a b)).card≤a by simp)
         have h₂ : ((Icc 2 (min a b)).card:ℝ)≤b := by exact_mod_cast (show (Icc 2 (min a b)).card≤b by simp)
         nlinarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0≤(b:ℝ)),
           mul_le_mul_of_nonneg_right h₂ (by positivity : 0≤(a:ℝ))]

end MOResearchNotes.ParabolaIntegerSlices
