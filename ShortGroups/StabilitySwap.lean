import ShortGroups.StabilityStrip

/-!
Interchange two spare coordinates. In characteristic two the usual
Weyl element acts by the unsigned transposition.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

variable {s t i : Fin n} {g h : St n R}

def w (hst : s ≠ t) : St n R :=
  x ⟨s,t,hst⟩ 1 * x ⟨t,s,hst.symm⟩ 1 * x ⟨s,t,hst⟩ 1

def exchange (hst : s ≠ t) : St n R →* St n R := (MulAut.conj (w hst)).toMonoidHom

theorem exchange_def (hst : s ≠ t) (g : St n R) :
    exchange hst g = w hst * g * (w hst)⁻¹ := rfl

theorem exchange_expand (hst : s ≠ t) (g : St n R) :
    let a := x ⟨s,t,hst⟩ (1 : R)
    let b := x ⟨t,s,hst.symm⟩ (1 : R)
    exchange hst g = a * (b * (a*g*a⁻¹) * b⁻¹) * a⁻¹ := by
  simp [exchange_def,w,mul_assoc]

variable [CharP R 2]

theorem x_inv (p : Root n) (a : R) : (x p a)⁻¹ = x p a := by
  rw [←x_neg,CharTwo.neg_eq]

theorem exchange_sq (hst : s ≠ t) (g : St n R) : exchange hst (exchange hst g) = g := by
  have hw : (w hst : St n R)⁻¹ = w hst := by simp [w,x_inv,mul_assoc]
  have hw' : w hst * w hst = (1 : St n R) := by
    conv => lhs; lhs; rw [←hw]
    exact inv_mul_cancel _
  rw [exchange_def,exchange_def,←mul_assoc,←mul_assoc,hw',one_mul,mul_assoc,hw,hw',mul_one]

theorem exchange_row (hst : s ≠ t) (hs : s ≠ i) (ht : t ≠ i) (a : R) :
    exchange hst (x ⟨s,i,hs⟩ a) = x ⟨t,i,ht⟩ a := by
  rw [exchange_expand]
  rw [conjugate_commute _ _ hst.symm hs,conjugate_chain t s i hst.symm hs ht,one_mul]
  let A := x ⟨s,t,hst⟩ (1 : R)
  rw [show A * (x ⟨t,i,ht⟩ a * x ⟨s,i,hs⟩ a) * A⁻¹ =
    (A * x ⟨t,i,ht⟩ a * A⁻¹) * (A * x ⟨s,i,hs⟩ a * A⁻¹) by group]
  rw [conjugate_chain s t i hst ht hs,one_mul,conjugate_commute _ _ hst.symm hs]
  rw [(x_commute ⟨s,i,hs⟩ ⟨t,i,ht⟩ ht.symm hs _ _).eq,mul_assoc,←x_add,
    CharTwo.add_self_eq_zero,x_zero,mul_one]

theorem exchange_column (hst : s ≠ t) (hs : i ≠ s) (ht : i ≠ t) (a : R) :
    exchange hst (x ⟨i,s,hs⟩ a) = x ⟨i,t,ht⟩ a := by
  rw [exchange_expand]
  rw [conjugate_reverse i s t hs hst ht,mul_one,CharTwo.neg_eq]
  let B := x ⟨t,s,hst.symm⟩ (1 : R)
  rw [show B * (x ⟨i,t,ht⟩ a * x ⟨i,s,hs⟩ a) * B⁻¹ =
    (B * x ⟨i,t,ht⟩ a * B⁻¹) * (B * x ⟨i,s,hs⟩ a * B⁻¹) by group]
  rw [conjugate_reverse i t s ht hst.symm hs,mul_one,CharTwo.neg_eq,
    conjugate_commute _ _ hs.symm hst.symm]
  rw [(x_commute ⟨i,s,hs⟩ ⟨i,t,ht⟩ hs.symm ht _ _).eq,mul_assoc (x ⟨i,t,ht⟩ a) _ _,←x_add,
    CharTwo.add_self_eq_zero,x_zero,mul_one,conjugate_commute _ _ ht.symm hst]

omit [CharP R 2] in
theorem exchange_other (hst : s ≠ t) (p : Root n) (a : R)
    (rs : p.row ≠ s) (rt : p.row ≠ t) (cs : p.col ≠ s) (ct : p.col ≠ t) :
    exchange hst (x p a) = x p a := by
  rw [exchange_expand,conjugate_commute _ _ rt.symm cs.symm,
    conjugate_commute _ _ rs.symm ct.symm,conjugate_commute _ _ rt.symm cs.symm]

theorem exchange_both (hn : 3 ≤ n) (hst : s ≠ t) (a : R) :
    exchange hst (x ⟨s,t,hst⟩ a) = x ⟨t,s,hst.symm⟩ a := by
  obtain ⟨j,hjs,hjt⟩ := outside hn ⟨s,t,hst⟩
  change j ≠ s at hjs
  change j ≠ t at hjt
  have E := x_mul s j t hjs.symm hjt hst a 1
  rw [mul_one] at E
  have F := exchange_column hst hjs hjt (1 : R)
  rw [←E,map_bracket,exchange_row hst hjs.symm hjt.symm,←F,
    exchange_sq,x_mul,mul_one]

theorem exchange_rows (hn : 3 ≤ n) (hst : s ≠ t) (hg : g ∈ rowStrip s) :
    exchange hst g ∈ rowStrip t := by
  have H : rowStrip (R := R) s ≤ (rowStrip t).comap (exchange hst) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,a,rfl⟩
    have e := Finset.mem_singleton.mp hi
    subst i
    have hsj : s ≠ j := by simpa [awayCoordinates,ne_comm] using hj
    change exchange hst (x ⟨s,j,hsj⟩ a) ∈ rowStrip t
    rcases eq_or_ne t j with rfl | ht
    · rw [exchange_both hn hst]
      exact row_root_mem _ _ _ _
    · rw [exchange_row hst hsj ht]
      exact row_root_mem _ _ _ _
  exact H hg

theorem exchange_rows' (hn : 3 ≤ n) (hst : s ≠ t) (hg : g ∈ rowStrip t) :
    exchange hst g ∈ rowStrip s := by
  have H : rowStrip (R := R) t ≤ (rowStrip s).comap (exchange hst) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,a,rfl⟩
    have e := Finset.mem_singleton.mp hi
    subst i
    have htj : t ≠ j := by simpa [awayCoordinates,ne_comm] using hj
    change exchange hst (x ⟨t,j,htj⟩ a) ∈ rowStrip s
    rcases eq_or_ne s j with rfl | hs
    · rw [←exchange_both hn hst,exchange_sq]
      exact row_root_mem _ _ _ _
    · rw [←exchange_row hst hs htj,exchange_sq]
      exact row_root_mem _ _ _ _
  exact H hg

omit [CharP R 2] in
theorem swap_core (hst : s ≠ t) (hg : g ∈ away t) (hf : Fix s g)
    (hr : Elementary.representation g ∈ rowFixed s) :
    exchange hst g = g := by
  have h₁ := (column_commute hst hg hf 1).symm
  have h₂ := (row_commute hst hg hr 1).symm
  exact CommutatorCalculus.conj_of_commute ((h₁.mul_left h₂).mul_left h₁)

theorem swap_normalizes (hn : 3 ≤ n) (hst : s ≠ t) (hg : g ∈ away t)
    (he : exchange hst g = g) : g ∈ Subgroup.normalizer (rowStrip s) := by
  have eqv (y : St n R) : y ∈ rowStrip s ↔ exchange hst y ∈ rowStrip t :=
    ⟨exchange_rows hn hst,fun h => exchange_sq hst y ▸ exchange_rows' hn hst h⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  rw [eqv y,eqv (g*y*g⁻¹),map_mul,map_mul,map_inv,he]
  exact Subgroup.mem_normalizer_iff.mp (away_le_row_normalizer t hg) _


end
end ShortGroups.Stability
