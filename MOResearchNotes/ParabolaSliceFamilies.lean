import MOResearchNotes.ParabolaRationalSlices

/-! Scale multiplicities and disjoint reduced fractions in the rational-slice bound. -/
namespace MOResearchNotes.ParabolaSliceFamilies
open Finset MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaRationalSlices
open scoped Classical

private def scale (q u r i : ℕ) := 1+((r*(u:ZMod q)⁻¹-1 : ZMod q).val)+i*q

private theorem scale_bound {q u r i v N : ℕ} (hq : 0 < q) (hi : i<N/v) :
    0<scale q u r i ∧ scale q u r i*v≤q*N := by
  letI : NeZero q := ⟨hq.ne'⟩
  have H := (r*(u:ZMod q)⁻¹-1 : ZMod q).val_lt
  have hs : scale q u r i≤q*(i+1) := by dsimp [scale]; nlinarith
  refine ⟨by dsimp [scale];omega,?_⟩
  calc scale q u r i*v ≤ q*(i+1)*v := Nat.mul_le_mul_right _ hs
       _ = q*((i+1)*v) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _))

private theorem scale_class {q u : ℕ} (hq : 0<q) (hu : u.Coprime q) (r i : ℕ) :
    ((scale q u r i:ℕ):ZMod q)*u=r := by
  letI : NeZero q := ⟨hq.ne'⟩
  simp [scale]
  linear_combination (r:ZMod q)*(ZMod.coe_mul_inv_eq_one u hu)

private abbrev Choice := Σ _ : ℕ × ℕ, ℕ × ℕ
private def choices (N q : ℕ) := (ratioPairs N q).sigma fun uv =>
  (range (N/uv.2)) ×ˢ (range (N/uv.2))
private def pattern (q r : ℕ) (z : Choice) : Ratio :=
  ⟨z.1.1,z.1.2,scale q z.1.1 r z.2.1,scale q z.1.1 (q-r) z.2.2⟩

private theorem pattern_injective {q r : ℕ} (hq : 0<q) : Function.Injective (pattern q r) := by
  rintro ⟨⟨u,v⟩,i,j⟩ ⟨⟨w,z⟩,a,b⟩ he
  simp only [pattern,Ratio.mk.injEq] at he
  obtain ⟨rfl,rfl,hi,hj⟩ := he
  dsimp [scale] at hi hj
  have e := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hi)
  have f := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hj)
  subst a;subst b;rfl

/-- Each primitive ratio supplies both independent scales, throughout the
middle N vertical translates of one reduced fraction. -/
theorem one_fraction {n N m q r : ℕ} (hn : 3*N≤n) (hm : N ≤ m) (hm' : m<2*N)
    (hq : 0<q) (hr : r<q) :
    ratioWeight N q ≤ (slice n (((m*q+r:ℕ):ℚ)/q)).card := by
  classical
  let J := choices N q
  let S := J.image (pattern q r)
  have eq : S.card=ratioWeight N q := by
    rw [card_image_of_injective _ (pattern_injective hq)]
    simp [J,choices,ratioWeight,card_sigma,pow_two]
  rw [←eq]
  apply slice_patterns
  intro z hz
  obtain ⟨⟨⟨u,v⟩,i,j⟩,h,rfl⟩ := mem_image.mp hz
  obtain ⟨hpair,hij⟩ := mem_sigma.mp h
  obtain ⟨huv,uv,em,cuv,cuq⟩ := mem_filter.mp hpair
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  change u<v at uv
  have h₁ := scale_bound (u:=u) (r:=r) hq (mem_range.mp hi)
  have h₂ := scale_bound (u:=u) (r:=q-r) hq (mem_range.mp hj)
  let k := scale q u r i
  let l := scale q u (q-r) j
  have P : k*v≤q*N := h₁.2
  have P' : l*v≤q*N := h₂.2
  have left : k*v ≤ m*q+r := by nlinarith [Nat.mul_le_mul_left q hm]
  have right : m*q+r+l*v<q*n := by
    have H := Nat.mul_le_mul_left q hn
    have H' := Nat.mul_le_mul_left q (show m+1≤2*N by omega)
    nlinarith
  have hk : (k:ZMod q)*u=r := scale_class hq cuq _ _
  have hl : (l:ZMod q)*u= -r := by
    rw [scale_class hq cuq (q-r) j,Nat.cast_sub hr.le,ZMod.natCast_self,zero_sub]
  have HE : (u:ZMod q)=v := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr em
  have lk : k*u ≤ m*q+r := (Nat.mul_le_mul_left k uv.le).trans left
  refine ⟨hq,(mem_Ioc.mp hu).1,uv,h₁.1,h₂.1,cuv,left,right,?_,?_,?_,?_⟩
  · apply (Nat.modEq_iff_dvd' left).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast;rw [←HE,hk];simp
  · apply (Nat.modEq_iff_dvd' lk).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast;rw [hk];simp
  · change q ∣ m*q+r+l*u
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;rw [hl];simp
  · change q ∣ m*q+r+l*v
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast;rw [←HE,hl];simp

private abbrev Location := Σ _ : ℕ, ℕ × ℕ
private def locations (N : ℕ) (D : Finset ℕ) :=
  D.sigma fun q => ((range q).filter (Nat.Coprime q)) ×ˢ Ico N (2*N)
private def abscissa (z : Location) : ℚ := ((z.2.2*z.1+z.2.1:ℕ):ℚ)/z.1

private theorem location_injective {N : ℕ} {D : Finset ℕ} (hD : ∀ q ∈ D, 2≤q) :
    Set.InjOn abscissa ↑(locations N D) := by
  rintro ⟨q,r,m⟩ h₁ ⟨s,t,a⟩ h₂ h
  obtain ⟨hq,hrm⟩ := mem_sigma.mp h₁
  obtain ⟨hs,hta⟩ := mem_sigma.mp h₂
  obtain ⟨rr,_⟩ := mem_product.mp hrm
  obtain ⟨tt,_⟩ := mem_product.mp hta
  obtain ⟨hr,cr⟩ := mem_filter.mp rr
  obtain ⟨ht,ct⟩ := mem_filter.mp tt
  have rq : r<q := mem_range.mp hr
  have ts : t<s := mem_range.mp ht
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by have := hD _ hq;omega)
  have spos : (0:ℚ)<s := by exact_mod_cast (show 0<s by have := hD _ hs;omega)
  have H : (m:ℚ)+r/q=(a:ℚ)+t/s := by
    dsimp [abscissa] at h
    push_cast at h
    field_simp at h ⊢
    linear_combination h
  have R : (r:ℚ)/q<1 := (div_lt_one qpos).mpr (by exact_mod_cast rq)
  have T : (t:ℚ)/s<1 := (div_lt_one spos).mpr (by exact_mod_cast ts)
  have em : m=a := by
    rcases lt_trichotomy m a with H'|H'|H'
    · have h' : (m:ℚ)+1≤a := by exact_mod_cast H'
      linarith [show (0:ℚ)≤t/s by positivity]
    · exact H'
    · have h' : (a:ℚ)+1 ≤ m := by exact_mod_cast H'
      linarith [show (0:ℚ)≤r/q by positivity]
  subst a
  have E : r*s=t*q := by
    exact_mod_cast (div_eq_div_iff qpos.ne' spos.ne').mp (add_left_cancel H)
  have dv₁ : q ∣ s := cr.dvd_of_dvd_mul_left (E ▸ dvd_mul_left _ _)
  have dv₂ : s ∣ q := ct.dvd_of_dvd_mul_left (E.symm ▸ dvd_mul_left _ _)
  have es := Nat.dvd_antisymm dv₁ dv₂
  subst s
  have er := Nat.eq_of_mul_eq_mul_right (show 0<q by omega) E
  subst t;rfl

/-- The arithmetic mass on any specified set of denominators gives a lower
bound on the actual geometric deficit, with an explicit cost per line. -/
theorem finite_aggregate (n N : ℕ) (D : Finset ℕ) (hn : 3*N≤n) (hD : ∀ q ∈ D, 2≤q) :
    N*(∑ q ∈ D, q.totient * ratioWeight N q) ≤
      n.choose 4-(points n).card+N*(∑ q ∈ D, q.totient)*n^2 := by
  let J := locations N D
  let X := J.image abscissa
  have hinj := location_injective (N:=N) hD
  have hc : X.card=N*(∑ q ∈ D, q.totient) := by
    rw [card_image_of_injOn hinj]
    simp [locations,card_sigma,←Nat.totient_eq_card_coprime,Finset.mul_sum,show N*2-N=N by omega,mul_comm]
  have hl : ∑ z ∈ J, ratioWeight N z.1 ≤ ∑ x ∈ X, (slice n x).card := by
    rw [sum_image hinj]
    apply sum_le_sum
    rintro ⟨q,r,m⟩ hz
    obtain ⟨hq,hrm⟩ := mem_sigma.mp hz
    obtain ⟨hr,hm⟩ := mem_product.mp hrm
    exact one_fraction hn (mem_Ico.mp hm).1 (mem_Ico.mp hm).2
      (by have := hD _ hq;omega) (mem_range.mp (mem_filter.mp hr).1)
  have hw : (∑ z ∈ J, ratioWeight N z.1) = N*(∑ q ∈ D, q.totient*ratioWeight N q) := by
    dsimp [J,locations]
    rw [sum_sigma,Finset.mul_sum]
    apply sum_congr rfl
    intro q _
    simp [←Nat.totient_eq_card_coprime,show N*2-N=N by omega,Nat.mul_assoc,Nat.mul_comm]
  have H := slice_defect n X
  rw [hc] at H
  exact hw ▸ hl.trans H

end MOResearchNotes.ParabolaSliceFamilies
