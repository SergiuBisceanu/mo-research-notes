import ShortGroups.OrderProblem
import ShortGroups.FiniteQuotient

/-!
A fixed finite presentation with undecidable order problem.
Adjoin a free second alphabet to a presented algebra and impose only
the pairwise commutations between the two alphabets. The maps below
identify the quotient with the monoid algebra used in the order test.
We then transport the obstruction to signed words on the generators
of the resulting ordinary finite group presentation.
-/

noncomputable section

namespace ShortGroups.OrderProblem
open PowerWitness Steinberg

namespace Extension

abbrev Free (A : Type) := FreeAlgebra (ZMod 2) A
abbrev Presented {A : Type} (s : Set (Free A)) := (TwoSidedIdeal.span s).ringCon.Quotient

variable {A B R : Type} [Ring R]

def project (s : Set (Free A)) : Free A →+* Presented s :=
  (TwoSidedIdeal.span s).ringCon.mk'

theorem vanishes (s : Set (Free A)) {x : Free A} (h : x ∈ s) : project s x = 0 := by
  apply (TwoSidedIdeal.mem_ker _).mp
  rw [project,TwoSidedIdeal.ker_ringCon_mk']
  exact TwoSidedIdeal.subset_span h

private def descend (s : Set (Free A)) (f : Free A →+* R)
    (hf : ∀ x ∈ s, f x = 0) : Presented s →+* R where
  toFun := Quotient.lift f (by
    intro x y he
    have le : TwoSidedIdeal.span s ≤ TwoSidedIdeal.ker f :=
      TwoSidedIdeal.span_le.mpr fun x hx => (TwoSidedIdeal.mem_ker f).mpr (hf x hx)
    have z := (TwoSidedIdeal.mem_ker f).mp (le (((TwoSidedIdeal.span s).rel_iff x y).mp he))
    rwa [map_sub,sub_eq_zero] at z)
  map_zero' := map_zero f
  map_one' := map_one f
  map_add' := by rintro ⟨x⟩ ⟨y⟩; exact map_add f x y
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact map_mul f x y

private theorem free_ext {f g : Free A →+* R}
    (h : ∀ i, f (FreeAlgebra.ι (ZMod 2) i) = g (FreeAlgebra.ι (ZMod 2) i)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [← ZMod.natCast_zmod_val c,map_natCast,map_natCast,map_natCast]
  | grade1 i => exact h i
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

private theorem quotient_ext {s : Set (Free A)} {f g : Presented s →+* R}
    (h : ∀ i, f (project s (FreeAlgebra.ι (ZMod 2) i)) =
      g (project s (FreeAlgebra.ι (ZMod 2) i))) : f = g := by
  have he : f.comp (project s) = g.comp (project s) := free_ext h
  apply RingHom.ext
  rintro ⟨x⟩
  exact DFunLike.congr_fun he x

variable (B)

def includeTop : Free A →+* Free (A ⊕ B) :=
  (FreeAlgebra.lift (ZMod 2) (fun a => FreeAlgebra.ι (ZMod 2) (Sum.inl a))).toRingHom

theorem includeTop_letter (a : A) :
    includeTop B (FreeAlgebra.ι (ZMod 2) a) = FreeAlgebra.ι (ZMod 2) (Sum.inl a) :=
  FreeAlgebra.lift_ι_apply _ a

def cross (z : A × B) : Free (A ⊕ B) :=
  let a := FreeAlgebra.ι (ZMod 2) (Sum.inl z.1)
  let b := FreeAlgebra.ι (ZMod 2) (Sum.inr z.2)
  a*b-b*a

variable (s : Set (Free A))

def equations : Set (Free (A ⊕ B)) :=
  includeTop B '' s ∪ Set.range (cross B)

theorem finite_equations [Fintype A] [Fintype B] (hs : s.Finite) :
    (equations B s).Finite := (hs.image _).union (Set.finite_range _)

def top : Presented s →+* Presented (equations B s) :=
  descend s ((project (equations B s)).comp (includeTop B))
    (fun _ hx => vanishes _ (Or.inl (Set.mem_image_of_mem _ hx)))

def bottom : FreeMonoid B →* Presented (equations B s) :=
  FreeMonoid.lift fun b => project (equations B s) (FreeAlgebra.ι (ZMod 2) (Sum.inr b))

theorem top_letter (a : A) :
    top B s (project s (FreeAlgebra.ι (ZMod 2) a)) =
      project (equations B s) (FreeAlgebra.ι (ZMod 2) (Sum.inl a)) := by
  change project _ (includeTop B _) = _
  rw [includeTop_letter]

theorem bottom_letter (b : B) :
    bottom B s (FreeMonoid.of b) =
      project (equations B s) (FreeAlgebra.ι (ZMod 2) (Sum.inr b)) :=
  FreeMonoid.lift_eval_of _ _


theorem commute (x : Presented s) (w : FreeMonoid B) :
    Commute (top B s x) (bottom B s w) := by
  induction w using FreeMonoid.inductionOn with
  | one => rw [map_one]; exact Commute.one_right _
  | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
  | of b =>
    obtain ⟨x⟩ := x
    change Commute (top B s (project s x)) _
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [map_zero,map_zero,map_zero]; exact Commute.zero_left _
      · rw [map_one,map_one,map_one]; exact Commute.one_left _
    | grade1 a =>
      rw [top_letter,bottom_letter,commute_iff_eq]
      have h := vanishes (equations B s) (x := cross B (a,b)) (Or.inr ⟨(a,b),rfl⟩)
      rwa [cross,map_sub,map_mul,map_mul,sub_eq_zero] at h
    | mul x y hx hy => rw [map_mul,map_mul]; exact hx.mul_left hy
    | add x y hx hy => rw [map_add,map_add]; exact hx.add_left hy

def joinRows : Rows B (Presented s) →+* Presented (equations B s) :=
  MonoidAlgebra.liftNCRingHom (top B s) (bottom B s) (commute B s)

theorem join_top (x : Presented s) : joinRows B s (MonoidAlgebra.single 1 x) = top B s x := by
  rw [joinRows,MonoidAlgebra.liftNCRingHom_single,map_one,mul_one]

theorem join_bottom (w : FreeMonoid B) :
    joinRows B s (MonoidAlgebra.single w 1) = bottom B s w := by
  rw [joinRows,MonoidAlgebra.liftNCRingHom_single,map_one,one_mul]

private def readFree : Free (A ⊕ B) →+* Rows B (Presented s) :=
  (FreeAlgebra.lift (ZMod 2) (Sum.elim
    (fun a => MonoidAlgebra.single 1 (project s (FreeAlgebra.ι (ZMod 2) a)))
    (fun b => MonoidAlgebra.single (FreeMonoid.of b) 1))).toRingHom

private theorem readFree_top (a : A) :
    readFree B s (FreeAlgebra.ι (ZMod 2) (Sum.inl a)) =
      MonoidAlgebra.single 1 (project s (FreeAlgebra.ι (ZMod 2) a)) :=
  FreeAlgebra.lift_ι_apply _ (Sum.inl a)

private theorem readFree_bottom (b : B) :
    readFree B s (FreeAlgebra.ι (ZMod 2) (Sum.inr b)) =
      MonoidAlgebra.single (FreeMonoid.of b) 1 :=
  FreeAlgebra.lift_ι_apply _ (Sum.inr b)

private theorem readFree_relations (x : Free (A ⊕ B)) (h : x ∈ equations B s) :
    readFree B s x = 0 := by
  have he : (readFree B s).comp (includeTop B) =
      MonoidAlgebra.singleOneRingHom.comp (project s) := by
    apply free_ext
    intro a
    rw [RingHom.comp_apply,includeTop_letter,readFree_top]
    rfl
  rcases h with ⟨u,hu,rfl⟩ | ⟨⟨a,b⟩,rfl⟩
  · rw [← RingHom.comp_apply,he,RingHom.comp_apply,vanishes s hu,map_zero]
  · simp only [cross,map_sub,map_mul,readFree_top,readFree_bottom,
      MonoidAlgebra.single_mul_single,mul_one,one_mul,sub_self]

def splitRows : Presented (equations B s) →+* Rows B (Presented s) :=
  descend _ _ (readFree_relations B s)

theorem split_top (a : A) :
    splitRows B s (project (equations B s) (FreeAlgebra.ι (ZMod 2) (Sum.inl a))) =
      MonoidAlgebra.single 1 (project s (FreeAlgebra.ι (ZMod 2) a)) :=
  readFree_top B s a

theorem split_bottom (b : B) :
    splitRows B s (project (equations B s) (FreeAlgebra.ι (ZMod 2) (Sum.inr b))) =
      MonoidAlgebra.single (FreeMonoid.of b) 1 :=
  readFree_bottom B s b

def rowEquiv : Rows B (Presented s) ≃+* Presented (equations B s) := by
  refine RingEquiv.ofRingHom (joinRows B s) (splitRows B s) ?_ ?_
  · apply quotient_ext
    rintro (a|b)
    · rw [RingHom.comp_apply,split_top,join_top,top_letter,RingHom.id_apply]
    · rw [RingHom.comp_apply,split_bottom,join_bottom,bottom_letter,RingHom.id_apply]
  · apply MonoidAlgebra.ringHom_ext'
    · apply quotient_ext
      intro a
      simp only [RingHom.comp_apply,RingHom.id_apply,MonoidAlgebra.singleOneRingHom_apply,
        join_top,top_letter,split_top]
    · apply FreeMonoid.hom_eq
      intro b
      change splitRows B s (joinRows B s (MonoidAlgebra.single (FreeMonoid.of b) 1)) = _
      rw [join_bottom,bottom_letter,split_bottom]
      rfl

end Extension

/-- Functoriality on an isomorphism of the coefficient rings. -/
def steinbergEquiv {R S : Type} [Ring R] [Ring S] (n : ℕ) (e : R ≃+* S) :
    St n R ≃* St n S := by
  let f := ((roots n S).pull e.toRingHom).lift
  let g := ((roots n R).pull e.symm.toRingHom).lift
  have hf (p x) : f ((roots n R).x p x) = (roots n S).x p (e x) :=
    Family.lift_x _ _ _
  have hg (p x) : g ((roots n S).x p x) = (roots n R).x p (e.symm x) :=
    Family.lift_x _ _ _
  have l : g.comp f = MonoidHom.id _ := hom_ext (fun p x => by
    rw [MonoidHom.comp_apply,hf,hg,e.symm_apply_apply,MonoidHom.id_apply])
  have r : f.comp g = MonoidHom.id _ := hom_ext (fun p x => by
    rw [MonoidHom.comp_apply,hg,hf,e.apply_symm_apply,MonoidHom.id_apply])
  exact ⟨⟨f,g,DFunLike.congr_fun l,DFunLike.congr_fun r⟩,f.map_mul⟩

theorem rows_presentation {A B : Type} [Fintype A] [Fintype B]
    (s : Set (Extension.Free A)) (hs : s.Finite) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧
      Nonempty (St 5 (Rows B (Extension.Presented s)) ≃* groupOf p) := by
  obtain ⟨n,p,h,⟨e⟩⟩ := Paper.finite_quotient _ (Extension.finite_equations B s hs)
  exact ⟨n,p,h,⟨(steinbergEquiv 5 (Extension.rowEquiv B s)).trans e⟩⟩

theorem table_presentation {A : Type} [Fintype A] (T : Transfer.Table A) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (St 5 (Rows A (Base T)) ≃* groupOf p) := by
  apply rows_presentation (B := A) (Span.Presentation.relations T unrestricted)
  obtain ⟨_,s,_,he,_⟩ := Span.Presentation.compile T unrestricted Set.univ
    (Set.mem_univ _) (Set.mem_univ _) (fun _ => Set.mem_univ _)
  rw [← he]
  exact s.finite_toSet

theorem fixed_presentation :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (St 5 FixedRing ≃* groupOf p) := by
  letI := universalRules.levels.finite 0
  exact table_presentation (universalRules.levels.T 0)

variable {n : ℕ}

/-- A signed occurrence of a generator of the displayed presentation. -/
def signedLetter (p : SyntaxAt n) (z : Fin p.1.val × Bool) : groupOf p :=
  bif z.2 then PresentedGroup.of z.1 else (PresentedGroup.of z.1)⁻¹

theorem signed_covers (p : SyntaxAt n) (x : groupOf p) :
    ∃ l : List (Fin p.1.val × Bool), (l.map (signedLetter p)).prod = x := by
  let S := Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))
  obtain ⟨u,hu⟩ := PresentedGroup.mk_surjective S x
  refine ⟨u.toWord,?_⟩
  rw [← hu,FreeGroup.lift_unique (f := @PresentedGroup.of _ S) (PresentedGroup.mk S)
    (fun _ => rfl)]
  have he := FreeGroup.lift_mk (L := u.toWord) (f := @PresentedGroup.of _ S)
  rw [FreeGroup.mk_toWord] at he
  exact he.symm

/-- Finite order is undecidable on signed words over the generators
of every finite presentation of this Steinberg group. -/
theorem signed_undecidable (p : SyntaxAt n) (e : St 5 FixedRing ≃* groupOf p) :
    ¬ComputablePred (fun w : List (Fin p.1.val × Bool) =>
      IsOfFinOrder (w.map (signedLetter p)).prod) := by
  apply change_alphabet (e.toMonoidHom ∘ steinberg) _ (signed_covers p)
  intro h
  apply undecidable_steinberg
  refine h.of_eq fun w => ?_
  rw [eval_map]
  exact Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective

theorem presented_undecidable :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (St 5 FixedRing ≃* groupOf p) ∧
      ¬ComputablePred (fun w : List (Fin p.1.val × Bool) =>
        IsOfFinOrder (w.map (signedLetter p)).prod) := by
  obtain ⟨n,p,c,⟨e⟩⟩ := fixed_presentation
  exact ⟨n,p,c,⟨e⟩,signed_undecidable p e⟩

end ShortGroups.OrderProblem
