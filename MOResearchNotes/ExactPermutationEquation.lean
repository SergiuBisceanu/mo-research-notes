import MOResearchNotes.PermutationCycleCoordinates

/-! The exact criterion for arbitrary involutions on a finite set. Every
candidate solution preserves cycle length. Restriction proves necessity,
and taking disjoint unions of the constructed roots proves sufficiency. -/

namespace MOResearchNotes.ExactPermutationEquation
open Equiv MOResearchNotes.ReversibleCubeRoots MOResearchNotes.PermutationCycleCoordinates
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α]

omit [Fintype α] in
private lemma period_transport (u p q : Perm α) (h : SemiconjBy u p q) (a : α) :
    MulAction.period q (u a)=MulAction.period p a := by
  have E (n : ℕ) : MulAction.period p a ∣ n ↔ MulAction.period q (u a) ∣ n := by
    rw [←MulAction.pow_smul_eq_iff_period_dvd,←MulAction.pow_smul_eq_iff_period_dvd]
    change (p^n) a=a ↔ (q^n) (u a)=u a
    have e : u ((p^n) a)=(q^n) (u a) :=
      congrArg (fun w : Perm α => w a) (h.pow_right n).eq
    rw [← e,u.injective.eq_iff]
  exact Nat.dvd_antisymm ((E _).1 dvd_rfl) ((E _).2 dvd_rfl)

abbrev Length := {n : ℕ // n ≠ 0}

def lengthAt (p : Perm α) (a : α) : Length :=
  ⟨MulAction.period p a,(MulAction.period_pos_of_fixed (orderOf_pos p)
    (show p^(orderOf p) • a=a by rw [pow_orderOf_eq_one,one_smul])).ne'⟩

abbrev Fiber (p : Perm α) (d : Length) := {a : α // lengthAt p a = d}

private def restrict (p u : Perm α) (h : ∀ a, lengthAt p (u a)=lengthAt p a)
    (d : Length) : Perm (Fiber p d) := u.subtypePerm (fun a => by rw [h a])

def cycleShift (p : Perm α) (d : Length) : Perm (Fiber p d) :=
  restrict p p (fun a => Subtype.ext (period_transport p p p rfl a)) d

def cycleReflection (p s : Perm α) (h : SemiconjBy s p p⁻¹) (d : Length) : Perm (Fiber p d) :=
  restrict p s (fun a => Subtype.ext (by
    simpa only [MulAction.period_inv] using period_transport s p p⁻¹ h a)) d

private theorem restricted_period (p : Perm α) (d : Length) (a : Fiber p d) :
    MulAction.period (cycleShift p d) a=d.val := by
  have H (n : ℕ) : MulAction.period (cycleShift p d) a ∣ n ↔ MulAction.period p a.val ∣ n := by
    rw [←MulAction.pow_smul_eq_iff_period_dvd, ←MulAction.pow_smul_eq_iff_period_dvd]
    change ((cycleShift p d)^n) a=a ↔ (p^n) a.val=a.val
    simp only [cycleShift,restrict,Equiv.Perm.subtypePerm_pow,Equiv.Perm.subtypePerm_apply,Subtype.ext_iff]
  exact (Nat.dvd_antisymm ((H _).2 dvd_rfl) ((H _).1 dvd_rfl)).trans (congrArg Subtype.val a.property)

private lemma fiber_rev (p s : Perm α) (h : SemiconjBy s p p⁻¹) (d : Length) :
    SemiconjBy (cycleReflection p s h d) (cycleShift p d) (cycleShift p d)⁻¹ := by
  apply Equiv.ext; intro z; apply Subtype.ext
  exact congrArg (fun u : Perm α => u z.val) h.eq

private theorem fiber_sq (p s : Perm α) (h : SemiconjBy s p p⁻¹) (hs : s*s=1) (d : Length) :
    cycleReflection p s h d * cycleReflection p s h d=1 := by
  apply Equiv.ext; intro z; apply Subtype.ext
  exact congrArg (fun u : Perm α => u z.val) hs

omit [Fintype α] in
private theorem product_rev (s t : Perm α) (hs : s*s=1) (ht : t*t=1) :
    SemiconjBy s (t*s) (t*s)⁻¹ := by
  have si := inv_eq_of_mul_eq_one_left hs
  have ti := inv_eq_of_mul_eq_one_left ht
  change s*(t*s)=(t*s)⁻¹*s
  simp [mul_inv_rev,si,ti,mul_assoc]

/-- At each positive length d divisible by three, the exchanged pairs of
cycles of t*s can be matched one-to-one with the individually preserved
cycles, leaving a multiple of three unmatched pairs. -/
def CycleCondition (s t : Perm α) (hs : s*s=1) (ht : t*t=1) : Prop :=
  ∀ d : Length, 3 ∣ d.val →
    let p := t*s
    let h := product_rev s t hs ht
    let u := cycleShift p d
    let v := cycleReflection p s h d
    let rev := fiber_rev p s h d
    ∃ k : ℕ, Nat.card (PairCycles u v rev)=Nat.card (FixedCycles u v rev)+3*k

/-- All cycle lengths, including the fixed letters, for any pair of
involutions on the given finite set. No orbit coordinates are assumed. -/
theorem classification (s t : Perm α) (hs : s*s=1) (ht : t*t=1) :
    (∃ x : Perm α, x^2*s=t*x) ↔ CycleCondition s t hs ht := by
  let p := t*s
  have h : SemiconjBy s p p⁻¹ := product_rev s t hs ht
  let u := cycleShift p
  let v := cycleReflection p s h
  have ps : p*s=t := by dsimp [p]; simp [mul_assoc,hs]
  have local_iff (d : Length) :
      (∃ x : Perm (Fiber p d), x^2*v d=(u d*v d)*x) ↔
      (3 ∣ d.val → ∃ k : ℕ,
        Nat.card (PairCycles (u d) (v d) (fiber_rev p s h d)) =
        Nat.card (FixedCycles (u d) (v d) (fiber_rev p s h d))+3*k) := by
    letI : NeZero d.val := ⟨d.property⟩
    exact homogeneous_criterion _ _ d.val (restricted_period p d) _ (fiber_sq p s h hs d)
  constructor
  · rintro ⟨x,hx⟩ d
    apply (local_iff d).1
    have cube : x^3=p := ((equation_iff _ _ _ hs ht).1 hx).1
    have comm : SemiconjBy x p p := by change x*p=p*x; rw [←cube]; group
    let X := restrict p x (fun a => Subtype.ext (period_transport x p p comm a)) d
    refine ⟨X,Equiv.ext (fun z => Subtype.ext ?_)⟩
    change x (x (s z.val))=p (s (x z.val))
    rw [←Equiv.Perm.mul_apply p s,ps]
    exact congrArg (fun q : Perm α => q z.val) hx
  · intro test
    choose X HX using (fun d => (local_iff d).2 (test d))
    let E := Equiv.sigmaFiberEquiv (lengthAt p)
    let x := E.permCongr (Equiv.sigmaCongrRight X)
    have act (d : Length) (z : Fiber p d) : x z.val=(X d z).val := by
      change E ((Equiv.sigmaCongrRight X) (E.symm (E ⟨d,z⟩)))=_
      rw [E.symm_apply_apply]; rfl
    refine ⟨x,Equiv.ext ?_⟩
    intro a
    let d := lengthAt p a
    let z : Fiber p d := ⟨a,rfl⟩
    change x (x (s z.val))=t (x z.val)
    rw [←ps]
    change x (x ((v d z).val))=p (s (x z.val))
    rw [act,act,act]
    exact congrArg (fun q : Perm (Fiber p d) => (q z).val) (HX d)

end
end MOResearchNotes.ExactPermutationEquation
