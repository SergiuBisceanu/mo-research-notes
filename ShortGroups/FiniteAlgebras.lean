import ShortGroups.FixedOrder
import Mathlib.RingTheory.TensorProduct.Basic

/-!
Finite presentations of associative algebras over the two-element field.
A tensor product requires precisely one extra commutator for each pair of
generators from its two factors. The proofs use the universal properties,
so they also apply when the factors themselves use different models of the
quotient by the relations.
-/
namespace ShortGroups
noncomputable section
open scoped TensorProduct
local notation "𝕜" => ZMod 2

/-- Finite presentation as a unital, not necessarily commutative, algebra. -/
def FP (A : Type) [Ring A] : Prop :=
  ∃ (X : Type) (_ : Fintype X) (s : Set (FreeAlgebra 𝕜 X)), s.Finite ∧
    Nonempty (A ≃+* (TwoSidedIdeal.span s).ringCon.Quotient)

namespace FP

abbrev Free (X : Type) := FreeAlgebra 𝕜 X
abbrev Quot {X : Type} (s : Set (Free X)) := (TwoSidedIdeal.span s).ringCon.Quotient

variable {X Y : Type} {A B D : Type} [Ring A] [Ring B] [Ring D]

theorem of_relations [Fintype X] {s : Set (Free X)} (h : s.Finite) : FP (Quot s) :=
  ⟨X, inferInstance, s, h, ⟨RingEquiv.refl _⟩⟩

theorem steinberg (h : FP A) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (Steinberg.St 5 A ≃* groupOf p) := by
  obtain ⟨X, _, s, hs, ⟨e⟩⟩ := h
  obtain ⟨n, p, c, ⟨g⟩⟩ := Paper.finite_quotient s hs
  exact ⟨n, p, c, ⟨(OrderProblem.steinbergEquiv 5 e).trans g⟩⟩

variable [Algebra 𝕜 A] [Algebra 𝕜 B] [Algebra 𝕜 D]

/-- Every ring map between these algebras automatically preserves the scalars. -/
def linearize (f : A →+* B) : A →ₐ[𝕜] B :=
  { f with
    commutes' := by
      intro c
      have h : c = 0 ∨ c = 1 := by revert c; decide
      rcases h with rfl | rfl <;> simp }

def proj (s : Set (Free X)) : Free X →ₐ[𝕜] Quot s :=
  linearize (TwoSidedIdeal.span s).ringCon.mk'

def letters (s : Set (Free X)) (i : X) := proj s (FreeAlgebra.ι 𝕜 i)

def Satisfies (x : X → A) (s : Set (Free X)) : Prop :=
  ∀ r ∈ s, FreeAlgebra.lift 𝕜 x r = 0

def descend {x : X → A} {s : Set (Free X)} (h : Satisfies x s) : Quot s →ₐ[𝕜] A :=
  let f := (FreeAlgebra.lift 𝕜 x).toRingHom
  linearize
    { toFun := Quotient.lift f (by
        intro a b he
        have le : TwoSidedIdeal.span s ≤ TwoSidedIdeal.ker f :=
          TwoSidedIdeal.span_le.mpr fun r hr => (TwoSidedIdeal.mem_ker f).mpr (h r hr)
        have z := (TwoSidedIdeal.mem_ker f).mp (le (((TwoSidedIdeal.span s).rel_iff a b).mp he))
        rwa [map_sub,sub_eq_zero] at z)
      map_zero' := map_zero f
      map_one' := map_one f
      map_add' := by rintro ⟨a⟩ ⟨b⟩; exact map_add f a b
      map_mul' := by rintro ⟨a⟩ ⟨b⟩; exact map_mul f a b }

theorem descend_letter {x : X → A} {s : Set (Free X)} (h : Satisfies x s) (i : X) :
    descend h (letters s i) = x i :=
  FreeAlgebra.lift_ι_apply x i

theorem project_eq (s : Set (Free X)) : FreeAlgebra.lift 𝕜 (letters s) = proj s := by
  apply FreeAlgebra.hom_ext
  funext i
  exact FreeAlgebra.lift_ι_apply _ _

theorem letters_satisfy (s : Set (Free X)) : Satisfies (letters s) s := by
  intro r hr
  rw [project_eq]
  exact OrderProblem.Extension.vanishes s hr

theorem ext {s : Set (Free X)} {f g : Quot s →ₐ[𝕜] A}
    (h : ∀ i, f (letters s i) = g (letters s i)) : f = g := by
  have he : f.comp (proj s) = g.comp (proj s) := by
    apply FreeAlgebra.hom_ext
    funext i
    exact h i
  apply AlgHom.ext
  rintro ⟨x⟩
  exact DFunLike.congr_fun he x

theorem post (x : X → A) (f : A →ₐ[𝕜] B) :
    FreeAlgebra.lift 𝕜 (f ∘ x) = f.comp (FreeAlgebra.lift 𝕜 x) := by
  apply FreeAlgebra.hom_ext
  funext i
  change FreeAlgebra.lift 𝕜 _ (FreeAlgebra.ι _ i) =
    f (FreeAlgebra.lift 𝕜 x (FreeAlgebra.ι _ i))
  rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem Satisfies.map {s : Set (Free X)} {x : X → A} (h : Satisfies x s)
    (f : A →ₐ[𝕜] B) : Satisfies (f ∘ x) s := by
  intro r hr
  rw [post, AlgHom.comp_apply, h r hr, map_zero]

/-- A presentation can be proved by testing the universal property. -/
structure Presents (x : X → A) (s : Set (Free X)) : Prop where
  valid : Satisfies x s
  lift : ∀ {R : Type} [Ring R] [Algebra 𝕜 R] (y : X → R), Satisfies y s →
    ∃ f : A →ₐ[𝕜] R, ∀ i, f (x i) = y i
  unique : ∀ {R : Type} [Ring R] [Algebra 𝕜 R] {f g : A →ₐ[𝕜] R},
    (∀ i, f (x i) = g (x i)) → f = g

theorem Presents.equiv {x : X → A} {s : Set (Free X)} (h : Presents x s) :
    ∃ e : A ≃ₐ[𝕜] Quot s, ∀ i, e (x i) = letters s i := by
  obtain ⟨f, hf⟩ := h.lift (letters s) (letters_satisfy s)
  let g := descend h.valid
  have hg (i : X) : g (letters s i) = x i := descend_letter h.valid i
  have l : f.comp g = AlgHom.id 𝕜 _ := by
    apply ext
    intro i
    rw [AlgHom.comp_apply, hg, hf, AlgHom.id_apply]
  have r : g.comp f = AlgHom.id 𝕜 _ := by
    apply h.unique
    intro i
    rw [AlgHom.comp_apply, hf, hg, AlgHom.id_apply]
  exact ⟨AlgEquiv.ofAlgHom f g l r, hf⟩

theorem Presents.finite [Fintype X] {x : X → A} {s : Set (Free X)}
    (h : Presents x s) (hs : s.Finite) : FP A := by
  obtain ⟨e, _⟩ := h.equiv
  exact ⟨X, inferInstance, s, hs, ⟨e.toRingEquiv⟩⟩

theorem unpack (h : FP A) :
    ∃ (X : Type) (_ : Fintype X) (x : X → A) (s : Set (Free X)), s.Finite ∧ Presents x s := by
  obtain ⟨X, fin, s, hs, ⟨e⟩⟩ := h
  let f := linearize e.toRingHom
  let g := linearize e.symm.toRingHom
  refine ⟨X, fin, g ∘ letters s, s, hs, (letters_satisfy s).map g, ?_, ?_⟩
  · intro R _ _ y hy
    refine ⟨(descend hy).comp f, fun i => ?_⟩
    change descend hy (e (e.symm (letters s i))) = _
    rw [e.apply_symm_apply, descend_letter]
  · intro R _ _ u v he
    have hu : u.comp g = v.comp g := ext he
    apply AlgHom.ext
    intro a
    have h' : u (e.symm (e a)) = v (e.symm (e a)) := DFunLike.congr_fun hu (e a)
    rwa [e.symm_apply_apply] at h'

theorem Presents.source {x : X → A} {s : Set (Free X)} (h : Presents x s) (a : A) :
    ∃ p, FreeAlgebra.lift 𝕜 x p = a := by
  obtain ⟨e, he⟩ := h.equiv
  obtain ⟨p, hp⟩ : ∃ p, proj s p = e a := by
    generalize e a = q
    obtain ⟨p⟩ := q
    exact ⟨p, rfl⟩
  refine ⟨p, e.injective ?_⟩
  change (e.toAlgHom.comp (FreeAlgebra.lift 𝕜 x)) p = _
  rw [← post]
  have he' : e.toAlgHom ∘ x = letters s := funext he
  rw [he', project_eq, hp]

/-- Commutation with the generators propagates to all polynomial expressions. -/
theorem Presents.commute {x : X → A} {s : Set (Free X)} (h : Presents x s)
    (f : A →ₐ[𝕜] D) (b : D) (hb : ∀ i, Commute (f (x i)) b) (a : A) :
    Commute (f a) b := by
  obtain ⟨p, rfl⟩ := h.source a
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Algebra.commutes _ _
  | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact hb i
  | mul u v hu hv => rw [map_mul, map_mul]; exact hu.mul_left hv
  | add u v hu hv => rw [map_add, map_add]; exact hu.add_left hv

def rename (i : X → Y) : Free X →ₐ[𝕜] Free Y :=
  FreeAlgebra.lift 𝕜 (FreeAlgebra.ι 𝕜 ∘ i)

theorem rename_comp (i : X → Y) (z : Y → A) :
    (FreeAlgebra.lift 𝕜 z).comp (rename i) = FreeAlgebra.lift 𝕜 (z ∘ i) := by
  apply FreeAlgebra.hom_ext
  funext a
  change FreeAlgebra.lift 𝕜 z (rename i (FreeAlgebra.ι _ a)) =
    FreeAlgebra.lift 𝕜 _ (FreeAlgebra.ι _ a)
  simp only [rename,FreeAlgebra.lift_ι_apply,Function.comp_apply]

theorem satisfies_rename (i : X → Y) (z : Y → A) (s : Set (Free X)) :
    Satisfies z (rename i '' s) ↔ Satisfies (z ∘ i) s := by
  constructor
  · intro h p hp
    rw [← rename_comp]
    exact h _ ⟨p,hp,rfl⟩
  · rintro h _ ⟨p,hp,rfl⟩
    change ((FreeAlgebra.lift 𝕜 z).comp (rename i)) p = 0
    rw [rename_comp, h _ hp]

theorem satisfies_union (z : X → A) (s t : Set (Free X)) :
    Satisfies z (s ∪ t) ↔ Satisfies z s ∧ Satisfies z t := by
  constructor
  · exact fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · exact fun h p hp => hp.elim (h.1 p) (h.2 p)

/-- Mixed relators need involve only one generator on each side. -/
def mixed (p : X × Y) : Free (X ⊕ Y) :=
  let a := FreeAlgebra.ι 𝕜 (Sum.inl p.1)
  let b := FreeAlgebra.ι 𝕜 (Sum.inr p.2)
  a*b-b*a

def tensorRelations (s : Set (Free X)) (t : Set (Free Y)) : Set (Free (X ⊕ Y)) :=
  rename Sum.inl '' s ∪ rename Sum.inr '' t ∪ Set.range mixed

theorem satisfies_tensor (z : X ⊕ Y → A) (s : Set (Free X)) (t : Set (Free Y)) :
    Satisfies z (tensorRelations s t) ↔
      (Satisfies (z ∘ Sum.inl) s ∧ Satisfies (z ∘ Sum.inr) t) ∧
        ∀ i j, Commute (z (.inl i)) (z (.inr j)) := by
  rw [tensorRelations, satisfies_union, satisfies_union, satisfies_rename, satisfies_rename]
  apply and_congr_right
  intro _
  constructor
  · intro h i j
    have e := h _ ⟨(i,j),rfl⟩
    simpa only [mixed, map_sub, map_mul, FreeAlgebra.lift_ι_apply, sub_eq_zero,
      commute_iff_eq] using e
  · rintro h _ ⟨⟨i,j⟩,rfl⟩
    simp only [mixed, map_sub, map_mul, FreeAlgebra.lift_ι_apply, sub_eq_zero, (h i j).eq]

def tensorLetters (x : X → A) (y : Y → B) : X ⊕ Y → A ⊗[𝕜] B :=
  Sum.elim (fun i => x i ⊗ₜ[𝕜] (1:B)) (fun j => (1:A) ⊗ₜ[𝕜] y j)

theorem Presents.tensor {x : X → A} {y : Y → B} {s : Set (Free X)} {t : Set (Free Y)}
    (hx : Presents x s) (hy : Presents y t) :
    Presents (tensorLetters x y) (tensorRelations s t) := by
  let l : A →ₐ[𝕜] A ⊗[𝕜] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[𝕜] A ⊗[𝕜] B := Algebra.TensorProduct.includeRight
  constructor
  · rw [satisfies_tensor]
    refine ⟨⟨hx.valid.map l,hy.valid.map r⟩, fun i j => ?_⟩
    rw [commute_iff_eq]
    simp only [tensorLetters, Sum.elim_inl, Sum.elim_inr,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · intro R _ _ z hz
    obtain ⟨⟨hl,hr⟩,hc⟩ := (satisfies_tensor _ _ _).mp hz
    obtain ⟨f,hf⟩ := hx.lift _ hl
    obtain ⟨g,hg⟩ := hy.lift _ hr
    have comm (a : A) (b : B) : Commute (f a) (g b) := by
      apply hx.commute f (g b) _ a
      intro i
      apply Commute.symm
      apply hy.commute g (f (x i)) _ b
      intro j
      rw [hf,hg]
      exact (hc i j).symm
    refine ⟨Algebra.TensorProduct.lift f g comm, ?_⟩
    rintro (i|j)
    · change Algebra.TensorProduct.lift f g comm (x i ⊗ₜ[𝕜] (1:B)) = _
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one,hf]
      rfl
    · change Algebra.TensorProduct.lift f g comm ((1:A) ⊗ₜ[𝕜] y j) = _
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul,hg]
      rfl
  · intro R _ _ u v h
    apply Algebra.TensorProduct.ext
    · apply hx.unique
      exact fun i => h (.inl i)
    · apply hy.unique
      exact fun j => h (.inr j)

/-- Finitely presented associative algebras are closed under tensor products. -/
theorem tensor (ha : FP A) (hb : FP B) : FP (A ⊗[𝕜] B) := by
  obtain ⟨X, _, x, s, hs, hx⟩ := unpack ha
  obtain ⟨Y, _, y, t, ht, hy⟩ := unpack hb
  exact (hx.tensor hy).finite (((hs.image _).union (ht.image _)).union (Set.finite_range _))

end FP
end
end ShortGroups
