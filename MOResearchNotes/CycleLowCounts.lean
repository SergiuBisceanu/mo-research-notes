import MOResearchNotes.CycleMapCounts

/-! The complete fixed-point distribution on a labelled cycle, including
the two rigid winding numbers and the missed levels of a zero-winding word. -/
namespace MOResearchNotes.CycleLowCounts
open CycleMapCounts
open private fullSum normalizedCodes next shift_card stabilizer rotated_fixed from MOResearchNotes.CycleMapCounts
open Classical
noncomputable section
set_option autoImplicit false

abbrev Words (n : ℕ) := {d : ZMod n → Fin 3 // lossSum d n = n}
abbrev Neutral (n k : ℕ) [NeZero n] :=
  {v : ZMod n × Words n // (level v.2.val v.1).card = k}
abbrev NeutralMap (n k : ℕ) [NeZero n] :=
  {f : Map n // (fixedSet f).card = k ∧ lossSum (digit f) n = n}

private def realize {n : ℕ} [NeZero n] (hn : 3≤n) (c : ZMod n) (w : Words n) : Map n :=
  (formEquiv hn).symm (c,⟨w.val,by rw [w.property]⟩)

private theorem data_realize {n : ℕ} [NeZero n] (hn : 3≤n) (c : ZMod n) (w : Words n) :
    (realize hn c w).val 0 = c ∧ digit (realize hn c w) = w.val := by
  have h := (formEquiv hn).apply_symm_apply (c,⟨w.val,by rw [w.property]⟩)
  exact ⟨congrArg Prod.fst h,congrArg (fun v => v.2.val) h⟩

private def neutralEquiv {n k : ℕ} [NeZero n] (hn : 3≤n) : NeutralMap n k ≃ Neutral n k where
  toFun f := ⟨(f.val.val 0,⟨digit f.val,f.property.2⟩),by
    change (level (digit f.val) (f.val.val 0)).card=k
    rw [← fixed_is_level]; exact f.property.1⟩
  invFun v := ⟨realize hn v.val.1 v.val.2,by
    have H := data_realize hn v.val.1 v.val.2
    rw [fixed_is_level,H.1,H.2]; exact ⟨v.property,v.val.2.property⟩⟩
  left_inv f := by apply Subtype.ext; exact (formEquiv hn).symm_apply_apply f.val
  right_inv v := by
    apply Subtype.ext; apply Prod.ext (data_realize hn _ _).1
    exact Subtype.ext (data_realize hn _ _).2

private theorem rotate_total {n : ℕ} [NeZero n] (hn : 3≤n) (a : ZMod n) (f : Map n) :
    lossSum (digit (rotate a f)) n = lossSum (digit f) n := by
  rw [fullSum, fullSum]
  calc
    _ = ∑ x, (digit f (x+a)).val := by
      apply Finset.sum_congr rfl; intro x _
      apply congrArg Fin.val; apply digit_unique hn
      dsimp [rotate]
      rw [show x+1+a=x+a+1 by abel,digit_spec]; abel
    _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun j => (digit f j).val)

private theorem unique_beginning {n k : ℕ} [NeZero n] (hn : 3≤n) (hk : 0<k) (hkn : k<n)
    (f : NeutralMap n k) : ∃! a, fixedSet (rotate a f.val) = arc n k := by
  have hc := f.property.1
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(fixedSet f.val).card by omega)
  have h0 : (rotate u f.val).val 0 = 0 := by
    have h : f.val.val u = u := (Finset.mem_filter.mp hu).2
    simp [rotate,h]
  obtain ⟨b,hb⟩ := rooted_arc _ h0 ((shift_card u f.val).trans hc) hkn
    ((rotate_total hn u f.val).trans f.property.2)
  rw [rotate_rotate] at hb
  refine ⟨b+u,hb,?_⟩
  intro a ha
  exact sub_eq_zero.mp (stabilizer hk hkn (rotate (b+u) f.val) hb (a-(b+u)) (by simpa using ha))

private abbrev ArcMaps (n k : ℕ) [NeZero n] :=
  {f : Map n // fixedSet f = arc n k ∧ lossSum (digit f) n = n}

private def rootedEquiv {n k : ℕ} [NeZero n] (hn : 3≤n) (hk : 0<k) (hkn : k<n) :
    NeutralMap n k ≃ ZMod n × ArcMaps n k where
  toFun f :=
    let h := (unique_beginning hn hk hkn f).exists
    (h.choose,⟨rotate h.choose f.val,h.choose_spec,(rotate_total hn _ _).trans f.property.2⟩)
  invFun v := ⟨rotate (-v.1) v.2.val,by rw [shift_card,v.2.property.1,arc_card hkn.le,rotate_total hn]; exact ⟨rfl,v.2.property.2⟩⟩
  left_inv f := by apply Subtype.ext; simp
  right_inv v := by
    let f : NeutralMap n k := ⟨rotate (-v.1) v.2.val,
      by rw [shift_card,v.2.property.1,arc_card hkn.le,rotate_total hn]; exact ⟨rfl,v.2.property.2⟩⟩
    let h := unique_beginning hn hk hkn f
    have hv : fixedSet (rotate v.1 f.val) = arc n k := by simpa [f] using v.2.property.1
    have eq := h.unique h.exists.choose_spec hv
    apply Prod.ext eq; apply Subtype.ext
    change rotate h.exists.choose f.val = v.2.val
    rw [eq]; simp [f]

private def arcWordEquiv {n k : ℕ} [NeZero n] (hn : 3≤n) (hk : 0<k) (hkn : k<n) :
    ArcMaps n k ≃ {d : ZMod n → Fin 3 // Normalized k d} where
  toFun f := ⟨digit f.val,((neutral_arc_criterion hn hk hkn _).mp f.property).2⟩
  invFun v :=
    let w : Words n := ⟨v.val,v.property.1⟩
    let h := data_realize hn 0 w
    ⟨realize hn 0 w,(neutral_arc_criterion hn hk hkn _).mpr ⟨h.1,h.2 ▸ v.property⟩⟩
  left_inv f := by
    apply Subtype.ext; apply (formEquiv hn).injective
    change (formEquiv hn) ((formEquiv hn).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact ((neutral_arc_criterion hn hk hkn _).mp f.property).1.symm
    · rfl
  right_inv v := Subtype.ext (data_realize hn 0 ⟨v.val,v.property.1⟩).2

open Polynomial in
def positiveTerm (n k : ℕ) := if 2*k ≤ n+2 then n *
    (((1+X)^2*(1+X+X^2)^(n-k-1) : ℕ[X]).coeff (n+2-2*k)) else 0

theorem neutral_positive {n k : ℕ} [NeZero n] (hn : 3≤n) (hk : 0<k) (hkn : k<n) :
    Nat.card (Neutral n k) = positiveTerm n k := by
  obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t,n=N s t := ⟨n-(s+1)-1,by unfold N; omega⟩
  rw [← Nat.card_congr (neutralEquiv (k:=s+1) hn),Nat.card_congr (rootedEquiv hn hk hkn),
    Nat.card_prod,Nat.card_zmod,Nat.card_congr (arcWordEquiv hn hk hkn),
    Nat.card_congr (normalizedCodes s t)]
  unfold positiveTerm
  by_cases h : s≤t+2
  · rw [if_pos (by unfold N; omega),show N s t-(s+1)-1=t by unfold N; omega,
      show N s t+2-2*(s+1)=t+2-s by unfold N; omega,← CycleRetractions.step_coefficient]
    congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
    intro w; change (∑ j, (w j).val)+s=t+2 ↔ (∑ j, (w j).val)=t+2-s; omega
  · rw [if_neg (by unfold N; omega)]
    letI : IsEmpty {w : Code t // (∑ j, (w j).val)+s=t+2} := ⟨fun w => by have := w.property; omega⟩
    have hz : Nat.card {w : Code t // (∑ j, (w j).val)+s=t+2} = 0 := Nat.card_of_isEmpty
    rw [hz,mul_zero]

private theorem missed_iff {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) (c : ZMod n) :
    (level d c).card=0 ↔ ∀ i<n, (lossSum d i : ZMod n)≠c := by
  constructor
  · intro h i hi eq
    have mem : (i : ZMod n) ∈ level d c := by simp [level,ZMod.val_natCast_of_lt hi,eq]
    rw [Finset.card_eq_zero.mp h] at mem; exact Finset.notMem_empty _ mem
  · intro h; apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx; exact h x.val x.val_lt (Finset.mem_filter.mp hx).2

private theorem skipped_bounds {n : ℕ} [NeZero n] (w : Words n) (i : ZMod n) (hi : w.val i=2) :
    lossSum w.val i.val + 2 ≤ n := by
  have H := prefix_mono w.val (show i.val+1 ≤ n from i.val_lt)
  simpa [next,ZMod.natCast_zmod_val,hi,w.property] using H

private def skipped {n : ℕ} [NeZero n] (w : Words n) :
    {i : ZMod n // w.val i=2} → {c : ZMod n // (level w.val c).card=0} := fun i =>
  ⟨((lossSum w.val i.val.val+1 : ℕ) : ZMod n),by
    apply (missed_iff _ _).mpr
    intro j hj eq
    have bound := skipped_bounds w _ i.property
    have up := prefix_mono w.val hj.le
    rw [w.property] at up
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    rw [Nat.mod_eq_of_lt (by omega : lossSum w.val i.val.val+1<n)] at he
    by_cases hjn : lossSum w.val j = n
    · simp [hjn] at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    rcases le_or_gt j i.val.val with h|h
    · have := prefix_mono w.val h; omega
    · have hl := prefix_mono w.val (show i.val.val+1≤j from h)
      rw [next,ZMod.natCast_zmod_val,i.property] at hl
      change lossSum w.val i.val.val+2 ≤ lossSum w.val j at hl; omega⟩

private def skipsEquiv {n : ℕ} [NeZero n] (w : Words n) :
    {i : ZMod n // w.val i=2} ≃ {c : ZMod n // (level w.val c).card=0} := by
  apply Equiv.ofBijective (skipped w)
  constructor
  · intro i j eq
    have hi := skipped_bounds w _ i.property
    have hj := skipped_bounds w _ j.property
    have hv := congrArg (fun c => (c.val : ZMod n).val) eq
    change (((lossSum w.val i.val.val+1 : ℕ) : ZMod n)).val =
      (((lossSum w.val j.val.val+1 : ℕ) : ZMod n)).val at hv
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv
    have ordered (a b : {i : ZMod n // w.val i=2}) (h : a.val.val < b.val.val) :
        lossSum w.val a.val.val+2 ≤ lossSum w.val b.val.val := by
      have hh := prefix_mono w.val (show a.val.val+1 ≤ b.val.val from h)
      rw [next,ZMod.natCast_zmod_val,a.property] at hh
      exact hh
    apply Subtype.ext; apply ZMod.val_injective
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := ordered i j h; omega
    · have := ordered j i h; omega
  · intro c
    have miss := (missed_iff _ _).mp c.property
    let P (j : ℕ) := c.val.val < lossSum w.val j
    have hex : ∃ j, P j := ⟨n,by simpa [P,w.property] using c.val.val_lt⟩
    let b := Nat.find hex
    have hb : P b := Nat.find_spec hex
    have bound : b≤n := Nat.find_min' hex (by simpa [P,w.property] using c.val.val_lt)
    have pos : 0<b := by
      by_contra h; have h₀ : b=0 := by omega
      simp [h₀,P,lossSum] at hb
    let a := b-1
    have hab : a+1=b := by dsimp [a]; omega
    have ha : a<b := by omega
    have hna := Nat.find_min hex ha
    change ¬c.val.val < lossSum w.val a at hna
    have hne : lossSum w.val a ≠ c.val.val := by
      intro eq; apply miss a (by omega); rw [eq,ZMod.natCast_zmod_val]
    have hba := next w.val a
    rw [hab] at hba
    change c.val.val < lossSum w.val b at hb
    have dig := (w.val (a : ZMod n)).isLt
    have tw : w.val (a : ZMod n)=2 := Fin.ext (by change _=2; omega)
    refine ⟨⟨(a : ZMod n),tw⟩,Subtype.ext ?_⟩
    change (((lossSum w.val (a:ZMod n).val+1 : ℕ)) : ZMod n) = c.val
    rw [ZMod.val_natCast_of_lt (by omega),show lossSum w.val a+1=c.val.val by omega,
      ZMod.natCast_zmod_val]

open Polynomial in
private theorem ternary_coefficient (m j : ℕ) :
    Nat.card {w : Fin m → Fin 3 // (∑ i, (w i).val)=j} =
      (((1+X+X^2)^m : ℕ[X]).coeff j) := by
  have hp : (∑ x : Fin 3, (X : ℕ[X])^x.val) = 1+X+X^2 := by simp [Fin.sum_univ_succ,add_assoc]
  rw [← hp,Fintype.sum_pow]
  simp only [Finset.prod_pow_eq_pow_sum,Polynomial.finset_sum_coeff,Polynomial.coeff_X_pow,
    Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [Finset.sum_boole]; congr 1; ext f; simp [eq_comm]

private theorem lastSum (m : ℕ) (d : ZMod (m+1) → Fin 3) : lossSum d (m+1) =
    ∑ i : Fin (m+1), (d i).val := by
  rw [lossSum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro x _
  let y : ZMod (m+1) := x
  change (d (y.val : ZMod (m+1))).val = (d y).val
  rw [ZMod.natCast_zmod_val]

private def deleteDigit (m : ℕ) (i : ZMod (m+1)) :
    {w : Words (m+1) // w.val i=2} ≃ {v : Fin m → Fin 3 // (∑ j,(v j).val)+2=m+1} where
  toFun w := ⟨Fin.removeNth (α:=fun _ => Fin 3) i w.val.val,by
    have h := w.val.property; rw [lastSum,Fin.sum_univ_succAbove _ i,w.property] at h
    change (∑ j, (w.val.val (i.succAbove j)).val)+2=m+1; omega⟩
  invFun v := ⟨⟨i.insertNth (α:=fun _ => Fin 3) 2 v.val,by
    rw [lastSum,Fin.sum_univ_succAbove _ i]; simp only [Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]; have h := v.property; change 2+_=_; omega⟩,
    Fin.insertNth_apply_same (α:=fun _ => Fin 3) i 2 v.val⟩
  left_inv w := by apply Subtype.ext; apply Subtype.ext
                   exact Fin.insertNth_eq_iff.mpr ⟨w.property.symm,rfl⟩
  right_inv v := by apply Subtype.ext; funext j; exact Fin.insertNth_apply_succAbove (α:=fun _ => Fin 3) i _ v.val j

private def swapMark {n : ℕ} [NeZero n] :
    Neutral n 0 ≃ (Σ i : ZMod n,{w : Words n // w.val i=2}) := by
  let e : Neutral n 0 ≃ (Σ w : Words n,{c : ZMod n // (level w.val c).card=0}) :=
    {toFun := fun v => ⟨v.val.2,v.val.1,v.property⟩
     invFun := fun u => ⟨(u.2.val,u.1),u.2.property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  refine e.trans ((Equiv.sigmaCongrRight fun w => (skipsEquiv w).symm).trans ?_)
  exact {toFun := fun u => ⟨u.2.val,u.1,u.2.property⟩
         invFun := fun u => ⟨u.2.val,u.1,u.2.property⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl}

open Polynomial in
def zeroTerm (n : ℕ) := n*(((1+X+X^2)^(n-1) : ℕ[X]).coeff (n-2))

theorem neutral_zero (n : ℕ) [NeZero n] (hn : 2≤n) : Nat.card (Neutral n 0) = zeroTerm n := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  rw [Nat.card_congr swapMark,Nat.card_congr (Equiv.sigmaEquivProdOfEquiv (deleteDigit m)),
    Nat.card_prod,Nat.card_zmod,zeroTerm,show m+1-1=m by omega,← ternary_coefficient]
  congr 1; apply Nat.card_congr; apply Equiv.subtypeEquivRight
  intro v; change (∑ i, (v i).val)+2=m+1 ↔ (∑ i,(v i).val)=m+1-2; omega


private def doubling {n : ℕ} (a : ℕ) : ZMod n →+ ZMod n := nsmulAddMonoidHom a

private abbrev Rigid (n k a : ℕ) := {c : ZMod n // Nat.card {x : ZMod n // doubling a x=c}=k}

def rigidTerm (n k a : ℕ) := if k = n.gcd a then n/(n.gcd a)
    else if k=0 then n-n/(n.gcd a) else 0

private theorem hom_fiber {n a : ℕ} (c : ZMod n) :
    Nat.card {x : ZMod n // doubling a x=c} =
      if c ∈ (doubling a).range then Nat.card (doubling (n:=n) a).ker else 0 := by
  by_cases h : c ∈ (doubling a).range
  · rw [if_pos h]
    obtain ⟨b,rfl⟩ := h
    apply Nat.card_congr
    exact {toFun := fun x => ⟨x.val-b,by rw [AddMonoidHom.mem_ker,map_sub,x.property,sub_self]⟩
           invFun := fun z => ⟨z.val+b,by rw [map_add,AddMonoidHom.mem_ker.mp z.property,zero_add]⟩
           left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
           right_inv := fun _ => Subtype.ext (add_sub_cancel_right _ _)}
  · rw [if_neg h]
    letI : IsEmpty {x : ZMod n // doubling a x=c} := ⟨fun z => h ⟨z.val,z.property⟩⟩
    exact Nat.card_of_isEmpty

theorem rigid_count (n k a : ℕ) [NeZero n] : Nat.card (Rigid n k a) = rigidTerm n k a := by
  let R := (doubling (n:=n) a).range
  have K : Nat.card (doubling (n:=n) a).ker = n.gcd a := by
    simpa [doubling,Nat.card_zmod] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) a
  have C : Nat.card R = n/(n.gcd a) := by
    simpa [R,doubling,Nat.card_zmod] using IsAddCyclic.card_nsmulAddMonoidHom_range (ZMod n) a
  have hn := NeZero.pos n
  have pos := Nat.gcd_pos_of_pos_left a hn
  by_cases he : k=n.gcd a
  · rw [rigidTerm,if_pos he,← C]; apply Nat.card_congr
    apply Equiv.subtypeEquivRight; intro c
    change Nat.card {x : ZMod n // doubling a x=c}=k ↔ c∈R
    rw [hom_fiber,K,he]
    dsimp only [R]; split_ifs with H <;> simp [H,pos.ne]
  by_cases hz : k=0
  · rw [rigidTerm,if_neg he,if_pos hz]
    have eq : Rigid n k a ≃ {c : ZMod n // c∉R} := by
      apply Equiv.subtypeEquivRight; intro c
      change Nat.card {x : ZMod n // doubling a x=c}=k ↔ c∉R
      rw [hom_fiber,K,hz]
      dsimp only [R]; split_ifs with H <;> simp [H,pos.ne']
    rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod]
    exact congrArg (fun z => n-z) C
  · rw [rigidTerm,if_neg he,if_neg hz]
    letI : IsEmpty (Rigid n k a) := ⟨by
      intro c; have H := c.property; rw [hom_fiber,K] at H; split_ifs at H <;> omega⟩
    exact Nat.card_of_isEmpty

abbrev Whole (n k : ℕ) [NeZero n] := {v : ZMod n × {d : ZMod n → Fin 3 // n ∣ lossSum d n} //
    (level v.2.val v.1).card=k}

private theorem const_level {n : ℕ} [NeZero n] (a : Fin 3) (c : ZMod n) :
    (level (fun _ => a) c).card = Nat.card {x : ZMod n // doubling a.val x=c} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1; ext x; simp [level,lossSum,doubling,nsmul_eq_mul,mul_comm]

private def rigidEmbed {n k : ℕ} [NeZero n] (a : Fin 3) (c : Rigid n k a.val) : Whole n k :=
  ⟨(c.val,⟨fun _ => a,by simp [lossSum]⟩),(const_level _ _).trans c.property⟩

private def neutralEmbed {n k : ℕ} [NeZero n] (v : Neutral n k) : Whole n k :=
  ⟨(v.val.1,⟨v.val.2.val,by rw [v.val.2.property]⟩),v.property⟩

private theorem extremes {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) (hd : n ∣ lossSum d n)
    (hne : lossSum d n ≠ n) : d = (fun _ => 0) ∨ d = (fun _ => 2) := by
  have hh : (∑ x, (d x).val) ≤ ∑ _x : ZMod n, 2 :=
    Finset.sum_le_sum (fun x _ => by have := (d x).isLt; omega)
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hh
  rw [← fullSum] at hh
  obtain ⟨q,hq⟩ := hd
  have hn := NeZero.pos n
  have hq' : q≤2 := by
    by_contra HQ; have := Nat.mul_le_mul_left n (show 3≤q by omega); nlinarith
  interval_cases q
  · left; simp at hq; rw [fullSum] at hq
    funext x; apply Fin.ext; exact Finset.sum_eq_zero_iff.mp hq x (Finset.mem_univ _)
  · simp_all
  · right; funext x; apply Fin.ext
    by_contra hx; have hx' := (d x).isLt
    have H : (∑ j, (d j).val) < ∑ _j : ZMod n, 2 := by
      apply Finset.sum_lt_sum
      · intro j _; have := (d j).isLt; omega
      · exact ⟨x,Finset.mem_univ _,by change (d x).val ≠ 2 at hx; omega⟩
    simp [← fullSum,hq] at H

private def splitMap {n k : ℕ} [NeZero n] : Neutral n k ⊕ (Rigid n k 0 ⊕ Rigid n k 2) → Whole n k
  | .inl v => neutralEmbed v
  | .inr (.inl c) => rigidEmbed 0 c
  | .inr (.inr c) => rigidEmbed 2 c

private def splitEquiv (n k : ℕ) [NeZero n] :
    Neutral n k ⊕ (Rigid n k 0 ⊕ Rigid n k 2) ≃ Whole n k := by
  apply Equiv.ofBijective splitMap
  have hn := NeZero.pos n
  have dz (v : Neutral n k) : v.val.2.val ≠ fun _ => 0 := by
    intro h; have H := v.val.2.property; rw [h] at H; simp [lossSum] at H; omega
  have dt (v : Neutral n k) : v.val.2.val ≠ fun _ => 2 := by
    intro h; have H := v.val.2.property; rw [h] at H; simp [lossSum] at H; omega
  constructor
  · rintro (v|c|c) (w|e|e) h
    all_goals have coord := congrArg (fun (u : Whole n k) => u.val.1) h
    all_goals have word := congrArg (fun (u : Whole n k) => u.val.2.val) h
    · congr 1; apply Subtype.ext; exact Prod.ext coord (Subtype.ext word)
    · exact (dz v word).elim
    · exact (dt v word).elim
    · exact (dz w word.symm).elim
    · congr 2; exact Subtype.ext coord
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (congrFun word 0))
    · exact (dt w word.symm).elim
    · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) (congrFun word 0))
    · congr 2; exact Subtype.ext coord
  · rintro ⟨⟨c,⟨d,hd⟩⟩,h⟩
    by_cases H : lossSum d n=n
    · exact ⟨.inl ⟨(c,⟨d,H⟩),h⟩,rfl⟩
    rcases extremes d hd H with rfl|rfl
    · exact ⟨.inr (.inl ⟨c,(const_level 0 c).symm.trans h⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨c,(const_level 2 c).symm.trans h⟩),rfl⟩

theorem decompose (n k : ℕ) [NeZero n] (hn : 3≤n) :
    Nat.card {f : Map n // (fixedSet f).card=k} =
      Nat.card (Neutral n k)+rigidTerm n k 0+rigidTerm n k 2 := by
  rw [exact_card hn]
  change Nat.card (Whole n k)=_
  rw [← Nat.card_congr (splitEquiv n k),Nat.card_sum,Nat.card_sum,rigid_count,rigid_count,add_assoc]


/-- Only the identity fixes every vertex. -/
private theorem maximal (n : ℕ) [NeZero n] : Nat.card {f : Map n // (fixedSet f).card = n} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  let idMap : Map n := ⟨id,fun _ _ h => Or.inr h⟩
  have H : (fixedSet idMap).card=n := by simp [fixedSet,idMap,ZMod.card]
  refine ⟨⟨idMap,H⟩,?_⟩
  intro f; apply Subtype.ext; apply Subtype.ext; funext x
  have hcard := f.property
  have full : fixedSet f.val=Finset.univ := Finset.eq_univ_of_card _ (by simpa [ZMod.card] using hcard)
  have mem : x∈fixedSet f.val := full ▸ Finset.mem_univ _
  exact (Finset.mem_filter.mp mem).2

def distribution (n k : ℕ) := if k<n then
    (if k=0 then zeroTerm n else positiveTerm n k)+rigidTerm n k 0+rigidTerm n k 2
  else if k=n then 1 else 0

/-- All fixed-set sizes for actual digitally continuous self-maps of Mathlib's
standard labelled cycle, including every rotation and reflection. -/
theorem complete_distribution (n k : ℕ) (hn : 5≤n) :
    Nat.card (Exactly n k) = distribution n k := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  change Nat.card {f : Map (m+1) // (fixedSet f).card=k}=_
  by_cases h : k < m + 1
  · rw [distribution,if_pos h,decompose _ _ (by omega)]
    by_cases hz : k=0
    · subst k; rw [if_pos rfl,neutral_zero _ (by omega)]
    · rw [if_neg hz,neutral_positive (by omega) (by omega) h]
  · rw [distribution,if_neg h]
    by_cases he : k=m+1
    · subst k; rw [if_pos rfl,maximal]
    · rw [if_neg he]
      letI : IsEmpty {f : Map (m+1) // (fixedSet f).card=k} := ⟨by
        intro f; have hc := f.property
        have hle := Finset.card_le_univ (fixedSet f.val)
        rw [ZMod.card] at hle; omega⟩
      exact Nat.card_of_isEmpty

/-- Among the reflections, odd cycles contribute only singleton fixed sets;
even cycles have equal numbers with zero and with two fixed vertices. -/
theorem reflection_counts (n k : ℕ) (hn : 5≤n) : rigidTerm n k 2 =
    if n%2=0 then (if k=0 ∨ k=2 then n/2 else 0) else (if k=1 then n else 0) := by
  rw [rigidTerm,Nat.gcd_comm n 2,Nat.gcd_rec 2 n]
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [h]; simp only [Nat.gcd_zero_left,if_true]
    split_ifs <;> omega
  · rw [h]; simp only [Nat.gcd_one_left,Nat.div_one]; norm_num

theorem rotation_counts (n k : ℕ) (hn : 0<n) : rigidTerm n k 0 = if k=n then 1 else if k=0 then n-1 else 0 := by
  rw [rigidTerm,Nat.gcd_zero_right,Nat.div_self hn]

open Polynomial

/-- Summing over starts and all possible step words gives the total number of
weak endomorphisms, the cycle monoid counted by Dimitrova et al. -/
theorem total_maps (m : ℕ) (hn : 3 ≤ m+1) : Nat.card (Map (m+1)) =
    (m+1)*(((1+X+X^2)^(m+1) : ℕ[X]).coeff (m+1))+2*(m+1) := by
  let e : (Words (m+1) ⊕ Fin 2) → {d : ZMod (m+1) → Fin 3 // m+1 ∣ lossSum d (m+1)}
    | .inl w => ⟨w.val,by rw [w.property]⟩
    | .inr j => ⟨fun _ => if j=0 then 0 else 2,by simp [lossSum]⟩
  have bij : Function.Bijective e := by
    constructor
    · rintro (v|i) (w|j) h
      all_goals have eq := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext eq)
      · change v.val = _ at eq
        have hv := v.property
        rw [eq] at hv; fin_cases j <;> simp [e,lossSum] at hv
      · change _ = w.val at eq
        have hw := w.property
        rw [← eq] at hw; fin_cases i <;> simp [e,lossSum] at hw
      · have hv := congrFun eq 0
        fin_cases i <;> fin_cases j <;> simp_all [e]
    · rintro ⟨d,h⟩
      by_cases hw : lossSum d (m+1)=m+1
      · exact ⟨.inl ⟨d,hw⟩,rfl⟩
      rcases extremes d h hw with rfl|rfl
      · exact ⟨.inr 0,rfl⟩
      · exact ⟨.inr 1,rfl⟩
  rw [Nat.card_congr (formEquiv hn),Nat.card_prod,Nat.card_zmod,← Nat.card_congr (Equiv.ofBijective e bij),
    Nat.card_sum,Nat.card_fin,← ternary_coefficient]
  have nw : Nat.card (Words (m+1)) = Nat.card {w : Fin (m+1) → Fin 3 // (∑ i, (w i).val)=m+1} := by
    apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro w
    change lossSum w (m+1)=m+1 ↔ _; rw [lastSum]
  rw [nw]; ring

end
end MOResearchNotes.CycleLowCounts
