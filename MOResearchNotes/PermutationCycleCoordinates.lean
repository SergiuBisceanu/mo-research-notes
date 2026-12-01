import MOResearchNotes.ReversibleCubeRoots

/-! Cycle coordinates for arbitrary pairs of reversing permutations. Quotient
by the actual orbits, then choose an origin in one cycle of each exchanged
pair. This makes the criterion independent of the labelling of the letters. -/
namespace MOResearchNotes.PermutationCycleCoordinates
open Equiv MOResearchNotes.ReversibleCubeRoots
open scoped Classical
noncomputable section

variable {α : Type*} (p s : Perm α)

abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid p)
private def orbit (a : α) : Cycles p := Quotient.mk _ a

private theorem eq_orbit (a b : α) : orbit p a=orbit p b ↔ p.SameCycle a b :=
  Quotient.eq

def revCycles (h : SemiconjBy s p p⁻¹) : Cycles p → Cycles p :=
  Quotient.map s (by
    rintro a b ⟨i,hi⟩
    refine ⟨-i,?_⟩
    have H := congrArg (fun q : Perm α => q a) (h.zpow_right i).eq
    simpa [Equiv.Perm.mul_apply,hi,inv_zpow,zpow_neg] using H.symm)

private theorem rev_twice (h : SemiconjBy s p p⁻¹) (hs : s*s=1) :
    Function.Involutive (revCycles p s h) := by
  intro q; induction q using Quotient.inductionOn with
  | _ a => exact congrArg (orbit p) (congrArg (fun g : Perm α => g a) hs)

variable [Fintype α]
noncomputable instance cyclesFintype : Fintype (Cycles p) := Fintype.ofFinite _

/-- Count a reversed cycle once, even when the reflection fixes no letter. -/
abbrev FixedCycles (h : SemiconjBy s p p⁻¹) := {q : Cycles p // revCycles p s h q=q}

/-- The smaller member in an arbitrary numbering represents each exchanged pair. -/
abbrev PairCycles (h : SemiconjBy s p p⁻¹) := {q : Cycles p //
  Fintype.equivFin (Cycles p) q < Fintype.equivFin (Cycles p) (revCycles p s h q)}

private def labelEquiv (h : SemiconjBy s p p⁻¹) (hs : s*s=1) :
    Label (FixedCycles p s h) (PairCycles p s h) ≃ Cycles p := by
  let J := revCycles p s h
  let num := Fintype.equivFin (Cycles p)
  have JJ (q : Cycles p) : J (J q)=q := rev_twice p s h hs q
  let encode : Label (FixedCycles p s h) (PairCycles p s h) → Cycles p
    | .inl a => a.val
    | .inr (b,false) => b.val
    | .inr (b,true) => J b.val
  let decode (q : Cycles p) : Label (FixedCycles p s h) (PairCycles p s h) :=
    if eq : J q=q then .inl ⟨q,eq⟩
    else if lt : num q < num (J q) then .inr (⟨q,lt⟩,false)
    else .inr (⟨J q, by
      change num (J q)<num (J (J q))
      rw [JJ]; exact lt_of_le_of_ne (le_of_not_gt lt) (fun hh => eq (num.injective hh))⟩,true)
  refine ⟨encode,decode,?_,?_⟩
  · rintro (a|⟨b,t⟩)
    · simp [encode,decode,show J a.val=a.val from a.property]
    · have lt : num b.val < num (J b.val) := b.property
      have ne : J b.val ≠ b.val := fun e => (ne_of_lt lt) (congrArg num e.symm)
      cases t
      · simp [encode,decode,ne,lt]
      · simp [encode,decode,JJ,ne.symm,not_lt_of_ge lt.le]
  · intro q; dsimp [decode]; split_ifs <;> simp [encode,JJ]

private def anchor (h : SemiconjBy s p p⁻¹) :
    Label (FixedCycles p s h) (PairCycles p s h) → α
  | .inl a => a.val.out
  | .inr (b,false) => b.val.out
  | .inr (b,true) => s b.val.out

private lemma anchor_orbit (h : SemiconjBy s p p⁻¹) (hs : s*s=1)
    (i : Label (FixedCycles p s h) (PairCycles p s h)) :
    orbit p (anchor p s h i) = labelEquiv p s h hs i := by
  rcases i with a|⟨b,t⟩
  · exact Quotient.out_eq _
  · cases t
    · exact Quotient.out_eq _
    · exact congrArg (revCycles p s h) (Quotient.out_eq _)

omit [Fintype α] in
private lemma power_eq (a : α) (m n : ℤ) :
    (p^m) a=(p^n) a ↔ (MulAction.period p a : ℤ) ∣ n-m := by
  rw [←MulAction.zpow_smul_eq_iff_period_dvd]
  change _ ↔ (p^(n-m)) a=a
  have E : p^(n-m)= (p^m)⁻¹*p^n := by rw [sub_eq_neg_add, zpow_add,zpow_neg]
  rw [E,Equiv.Perm.mul_apply,Equiv.Perm.inv_eq_iff_eq]; exact eq_comm

private def position (d : ℕ) (a : α) (j : ZMod d) : α := (p^(j.val:ℤ)) a

omit [Fintype α] in
private lemma position_int (d : ℕ) [NeZero d] (a : α) (ha : MulAction.period p a=d) (i : ℤ) :
    position p d a (i : ZMod d)=(p^i) a := by
  apply (power_eq p a _ _).2
  rw [ha,←ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,ZMod.natCast_zmod_val]

omit [Fintype α] in
private lemma position_inj (d : ℕ) [NeZero d] (a : α) (ha : MulAction.period p a=d) :
    Function.Injective (position p d a) := by
  intro i j h
  have hd := (power_eq p a _ _).1 h
  rw [ha,←ZMod.intCast_eq_intCast_iff_dvd_sub] at hd
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hd

private def chart (d : ℕ) [NeZero d] (hd : ∀ a : α, MulAction.period p a=d)
    (h : SemiconjBy s p p⁻¹) (hs : s*s=1) :
    Space d (FixedCycles p s h) (PairCycles p s h) ≃ α := by
  let A := anchor p s h
  let E := labelEquiv p s h hs
  let coord (z : Space d (FixedCycles p s h) (PairCycles p s h)) := position p d (A z.1) z.2
  have key (z) : orbit p (coord z)=E z.1 :=
    ((eq_orbit _ _ _).2 (Equiv.Perm.SameCycle.symm ⟨(z.2.val:ℤ),rfl⟩)).trans
      (anchor_orbit p s h hs z.1)
  apply Equiv.ofBijective coord
  constructor
  · rintro ⟨i,v⟩ ⟨j,w⟩ hv
    have hij := E.injective ((key _).symm.trans ((congrArg (orbit p) hv).trans (key _)))
    change i=j at hij
    subst j
    exact Prod.ext rfl (position_inj p d _ (hd _) hv)
  · intro a
    let i := E.symm (orbit p a)
    have H : orbit p (A i)=orbit p a := (anchor_orbit p s h hs i).trans (E.apply_symm_apply _)
    obtain ⟨t,ht⟩ := (eq_orbit p _ _).1 H
    exact ⟨(i,(t:ZMod d)),(position_int p d (A i) (hd _) t).trans ht⟩

omit [Fintype α] in
private lemma repr_phase (h : SemiconjBy s p p⁻¹) (a : FixedCycles p s h) :
    ∃ k : ℤ, (p^k) a.val.out=s a.val.out := by
  apply (eq_orbit _ _ _).1
  calc orbit p a.val.out = a.val := Quotient.out_eq _
       _ = revCycles p s h a.val := a.property.symm
       _ = orbit p (s a.val.out) := (congrArg (revCycles p s h) (Quotient.out_eq a.val)).symm

private def phases (d : ℕ) (h : SemiconjBy s p p⁻¹) (a : FixedCycles p s h) : ZMod d :=
  ((repr_phase p s h a).choose:ℤ)

omit [Fintype α] in
private lemma position_add (d : ℕ) [NeZero d] (a : α) (ha : MulAction.period p a=d) (i j : ℤ) :
    position p d a ((i:ZMod d)+j) = (p^i) ((p^j) a) := by
  rw [←Int.cast_add,position_int p d a ha,zpow_add,Equiv.Perm.mul_apply]

private lemma chart_shift (d : ℕ) [NeZero d] (hd : ∀ a : α, MulAction.period p a=d)
    (h : SemiconjBy s p p⁻¹) (hs : s*s=1) (z) :
    chart p s d hd h hs (shift d _ _ z)=p (chart p s d hd h hs z) := by
  obtain ⟨i,v⟩ := z
  change position p d (anchor p s h i) (v+1)=p (position p d (anchor p s h i) v)
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective v
  rw [add_comm, ←Int.cast_one (R:=ZMod d),position_add p d _ (hd _),zpow_one,position_int p d _ (hd _)]

private lemma chart_reflect (d : ℕ) [NeZero d] (hd : ∀ a : α, MulAction.period p a=d)
    (h : SemiconjBy s p p⁻¹) (hs : s*s=1) (z) :
    chart p s d hd h hs (reflection d _ _ (phases p s d h) z)=s (chart p s d hd h hs z) := by
  obtain ⟨i,v⟩ := z
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective v
  have inv (a : α) : s ((p^j) a)=(p^(-j)) (s a) := by
    simpa [Equiv.Perm.mul_apply,inv_zpow,zpow_neg] using congrArg (fun u : Perm α => u a) (h.zpow_right j).eq
  change position p d _ (_-(j:ZMod d))=s (position p d _ _)
  rw [position_int p d _ (hd _) j,inv]
  rcases i with a|⟨b,t⟩
  · let k := (repr_phase p s h a).choose
    change position p d a.val.out ((k:ZMod d)-j)=(p^(-j)) (s a.val.out)
    rw [sub_eq_neg_add,←Int.cast_neg,position_add p d _ (hd _),(repr_phase p s h a).choose_spec]
  · have ss (a : α) : s (s a)=a := congrArg (fun u : Perm α => u a) hs
    cases t
    · change position p d (s b.val.out) (0-(j:ZMod d))=(p^(-j)) (s b.val.out)
      rw [zero_sub,←Int.cast_neg,position_int p d _ (hd _)]
    · change position p d b.val.out (0-(j:ZMod d))=(p^(-j)) (s (s b.val.out))
      rw [ss,zero_sub,←Int.cast_neg,position_int p d _ (hd _)]

/-- In a homogeneous cycle component this criterion takes the cycles and
the involution directly from the permutations of the original finite set. -/
theorem homogeneous_criterion (d : ℕ) [NeZero d] (hd : ∀ a : α, MulAction.period p a=d)
    (h : SemiconjBy s p p⁻¹) (hs : s*s=1) :
    (∃ x : Perm α, x^2*s=(p*s)*x) ↔
      (3 ∣ d → ∃ k : ℕ, Nat.card (PairCycles p s h)=Nat.card (FixedCycles p s h)+3*k) := by
  classical
  letI : Fintype (PairCycles p s h) := Fintype.ofFinite _
  let E := chart p s d hd h hs
  let C := E.permCongrHom
  let r := reflection d (FixedCycles p s h) (PairCycles p s h) (phases p s d h)
  let a := shift d (FixedCycles p s h) (PairCycles p s h)
  have ss : C r=s := by
    apply Equiv.ext; intro z; obtain ⟨v,rfl⟩ := E.surjective z
    change E (r (E.symm (E v)))=s (E v)
    rw [E.symm_apply_apply]; exact chart_reflect p s d hd h hs v
  have pp : C a=p := by
    apply Equiv.ext; intro z; obtain ⟨v,rfl⟩ := E.surjective z
    change E (a (E.symm (E v)))=p (E v)
    rw [E.symm_apply_apply]; exact chart_shift p s d hd h hs v
  have core := exact_criterion (P:=PairCycles p s h) d (phases p s d h)
  simp only [Nat.card_eq_fintype_card]
  rw [←core]
  constructor
  · rintro ⟨x,hx⟩; obtain ⟨u,rfl⟩ := C.surjective x
    refine ⟨u,C.injective ?_⟩
    change C (u^2*r)=C ((a*r)*u)
    simpa only [map_mul,map_pow,ss,pp] using hx
  · rintro ⟨u,hu⟩; refine ⟨C u,?_⟩
    change u^2*r=(a*r)*u at hu
    simpa only [map_mul,map_pow,ss,pp] using congrArg C hu

end
end MOResearchNotes.PermutationCycleCoordinates
