import ShortGroups.MonomialRoots
import ShortGroups.Triangular

/-!
Degree-two presentation of the Steinberg group of a free associative algebra
over the two-element field. We first sum the commuting word values within a
single root. The remaining relations extend by distributivity.
-/

noncomputable section

namespace ShortGroups.Steinberg

variable {A G : Type} [Group G] {extra : ℕ}

namespace ShortFamily

private abbrev Poly (A : Type) := FreeAlgebra (ZMod 2) A
private abbrev expansion (A : Type) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod 2) (X := A)

private def term (w : List A) : Poly A := (w.map (FreeAlgebra.ι (ZMod 2))).prod

private theorem term_mul (u v : List A) : term (u ++ v) = term u * term v := by
  simp [term]

private theorem expansion_term (w : List A) :
    expansion A (term w) = MonoidAlgebra.of (ZMod 2) (FreeMonoid A) (FreeMonoid.ofList w) := by
  induction w with
  | nil => simp [term,MonoidAlgebra.one_def]
  | cons a w ih =>
    have e : expansion A (FreeAlgebra.ι (ZMod 2) a) =
        MonoidAlgebra.of (ZMod 2) (FreeMonoid A) (FreeMonoid.of a) :=
      FreeAlgebra.lift_ι_apply (R := ZMod 2)
        (fun x : A => MonoidAlgebra.of (ZMod 2) (FreeMonoid A) (FreeMonoid.of x)) a
    change expansion A (FreeAlgebra.ι (ZMod 2) a * term w) = _
    rw [map_mul, e, ih, FreeMonoid.ofList_cons, map_mul]

private theorem binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private theorem terms_induction {P : Poly A → Prop} (x : Poly A) (zero : P 0)
    (basis : ∀ w : List A, P (term w)) (add : ∀ a b, P a → P b → P (a+b)) : P x := by
  suffices h : ∀ y : FreeMonoid A →₀ ZMod 2, P ((expansion A).symm y) by
    simpa using h (expansion A x)
  intro y
  induction y using Finsupp.induction with
  | zero => rw [map_zero]; exact zero
  | single_add a b y _ hb ih =>
    have he : b = 1 := (binary b).resolve_left hb
    subst b
    change P ((expansion A).symm (MonoidAlgebra.of (ZMod 2) (FreeMonoid A) a + (show MonoidAlgebra (ZMod 2) (FreeMonoid A) from y)))
    rw [map_add]
    apply add _ _ _ ih
    have e := expansion_term (FreeMonoid.toList a)
    rw [FreeMonoid.ofList_toList] at e
    rw [← e, AlgEquiv.symm_apply_apply]
    exact basis _

private def binaryMap {B : Type} [AddGroup B] (b : B) (h : b+b = 0) : ZMod 2 →+ B where
  toFun x := if x = 0 then 0 else b
  map_zero' := by simp
  map_add' x y := by
    have e : (1 : ZMod 2) + 1 = 0 := by decide
    rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;> simp [h,e]

private theorem extension (g : List A → G) (hg : ∀ u v, g u * g v = g v * g u)
    (sq : ∀ u, g u * g u = 1) :
    ∃ x : Poly A → G, (∀ a b, x (a+b) = x a * x b) ∧ (∀ w, x (term w) = g w) := by
  let L := Subgroup.closure (Set.range g)
  have hc : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, x*y = y*x := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact hg u v
  letI : CommGroup L := Subgroup.closureCommGroupOfComm hc
  let gen (w : FreeMonoid A) : Additive L :=
    Additive.ofMul ⟨g w.toList, Subgroup.subset_closure (Set.mem_range_self _)⟩
  have two (w : FreeMonoid A) : gen w + gen w = 0 := by
    apply Additive.toMul.injective
    exact Subtype.ext (sq w.toList)
  let d (w : FreeMonoid A) := binaryMap (gen w) (two w)
  let D := Finsupp.liftAddHom d
  refine ⟨fun a => (D (expansion A a)).toMul.val, ?_, ?_⟩
  · intro a b
    dsimp only
    rw [map_add]
    exact congrArg (fun z : Additive L => z.toMul.val)
      (map_add D (expansion A a) (expansion A b))
  · intro w
    dsimp only
    rw [expansion_term]
    change (Finsupp.liftAddHom d (Finsupp.single (FreeMonoid.ofList w) 1)).toMul.val = _
    rw [Finsupp.liftAddHom_apply_single]
    have e : d (FreeMonoid.ofList w) 1 = gen (FreeMonoid.ofList w) := by simp [d, binaryMap]
    rw [e]
    rfl

variable (f : ShortFamily A G extra)

private theorem values (p : Root (extra + 5)) :
    ∃ x : Poly A → G, (∀ a b, x (a+b) = x a * x b) ∧ (∀ w, x (term w) = f.word p w) :=
  extension _ (fun u v => (f.word_commute p p p.ne.symm p.ne u v).eq) (f.word_square p)

private def full (p : Root (extra + 5)) : Poly A → G := (f.values p).choose

private theorem full_add (p : Root (extra + 5)) (a b : Poly A) :
    f.full p (a+b) = f.full p a * f.full p b := (f.values p).choose_spec.1 a b

private theorem full_term (p : Root (extra + 5)) (w : List A) :
    f.full p (term w) = f.word p w := (f.values p).choose_spec.2 w

private theorem full_zero (p : Root (extra + 5)) : f.full p 0 = 1 := by
  apply mul_left_cancel (a := f.full p 0)
  rw [← f.full_add, zero_add, mul_one]

private theorem full_commute (p q : Root (extra + 5)) (pq : p.col ≠ q.row) (qp : p.row ≠ q.col)
    (a b : Poly A) : Commute (f.full p a) (f.full q b) := by
  induction a using terms_induction with
  | zero => rw [f.full_zero]; exact Commute.one_left _
  | add a a' h h' => rw [f.full_add]; exact h.mul_left h'
  | basis u =>
    induction b using terms_induction with
    | zero => rw [f.full_zero]; exact Commute.one_right _
    | add b b' h h' => rw [f.full_add]; exact h.mul_right h'
    | basis v => rw [f.full_term,f.full_term]; exact f.word_commute p q pq qp u v

private theorem full_product (i j k : Fin (extra + 5)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a b : Poly A) : ⁅f.full ⟨i,j,ij⟩ a, f.full ⟨j,k,jk⟩ b⁆ = f.full ⟨i,k,ik⟩ (a*b) := by
  induction a using terms_induction with
  | zero => rw [zero_mul, f.full_zero, f.full_zero, commutatorElement_one_left]
  | add a a' h h' =>
    rw [add_mul, add_comm (a*b) (a'*b), f.full_add, f.full_add, left_mul, h, h']
    rw [h']
    exact f.full_commute _ _ ij.symm ik _ _
  | basis u =>
    induction b using terms_induction with
    | zero => rw [mul_zero, f.full_zero, f.full_zero, commutatorElement_one_right]
    | add b b' h h' =>
      rw [mul_add, f.full_add, f.full_add, right_mul, h, h']
      rw [h']
      exact f.full_commute _ _ ik.symm jk _ _
    | basis v => rw [← term_mul, f.full_term, f.full_term, f.full_term, f.word_product]

/-- Every solution of the short relations extends to the full root family. -/
def extend : Family (extra + 5) (FreeAlgebra (ZMod 2) A) G where
  x := f.full
  add := f.full_add
  commute p q pq qp a b := (f.full_commute p q pq qp a b).eq
  prod i j k ij jk ik a b := by
    rw [← f.full_product i j k ij jk ik, commutatorElement_def]
    group

theorem extend_x (p : Root (extra + 5)) (w : ShortWord A) :
    f.extend.x p (monomial w) = f.x p w :=
  (f.full_term p w.val).trans (f.word_short p w.val w.property)

end ShortFamily

open ShortFamily

/-- Agreement on short monomials implies agreement on every root parameter. -/
theorem family_ext_short {f g : Family (extra + 5) (FreeAlgebra (ZMod 2) A) G}
    (h : ∀ p w, f.x p (monomial w) = g.x p (monomial w))
    (p : Root (extra + 5)) (a : FreeAlgebra (ZMod 2) A) : f.x p a = g.x p a := by
  induction a using terms_induction with
  | zero => rw [f.at_zero,g.at_zero]
  | add a b ha hb => rw [f.add,g.add,ha,hb]
  | basis w =>
    induction w generalizing p with
    | nil => exact h p ⟨[], by simp⟩
    | cons c w ih =>
      obtain ⟨i,j,ij⟩ := p
      obtain ⟨k,ik,kj⟩ := Family.spare (by omega : 3 ≤ extra + 5) i j
      have e : f.x ⟨i,k,ik⟩ (term [c]) = g.x ⟨i,k,ik⟩ (term [c]) :=
        h ⟨i,k,ik⟩ ⟨[c],by simp⟩
      change f.x _ (term ([c] ++ w)) = g.x _ (term ([c] ++ w))
      rw [term_mul, ← f.bracket i k j ik kj ij, ← g.bracket i k j ik kj ij, e, ih]

theorem short_hom_ext {φ ψ : St (extra + 5) (FreeAlgebra (ZMod 2) A) →* G}
    (h : ∀ p w, φ ((roots (extra + 5) (FreeAlgebra (ZMod 2) A)).x p (monomial w)) =
      ψ ((roots (extra + 5) (FreeAlgebra (ZMod 2) A)).x p (monomial w))) : φ = ψ :=
  hom_ext (family_ext_short (f := (roots _ _).map φ) (g := (roots _ _).map ψ) h)

end ShortGroups.Steinberg
