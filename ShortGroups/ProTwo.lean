import ShortGroups.ColoredFamily
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

/-!
Read the same words as a presentation in the pro-2 category.
Take the closure of the diagonal in the product of all finite
2-quotients, each discrete. The finite quotients separate points,
and the universal mapping property follows by closing the graph
of a homomorphism. The last step applies this to the presentations
of the colored hierarchy.
-/

namespace ShortGroups.ProTwo
noncomputable section

/-- All the factors are quotients of G itself, so no universe change
is needed in taking their product. -/
structure Factor (G : Type) [Group G] where
  N : Subgroup G
  [normal : N.Normal]
  [finite : Finite (G ⧸ N)]
  two : IsPGroup 2 (G ⧸ N)

attribute [instance] Factor.normal

variable {G H : Type} [Group G] [Group H]

def Factor.Q (r : Factor G) := G ⧸ r.N

namespace Factor
instance (r : Factor G) : Group r.Q := inferInstanceAs (Group (G ⧸ r.N))
instance (r : Factor G) : Finite r.Q := r.finite
instance (r : Factor G) : TopologicalSpace r.Q := ⊥
instance (r : Factor G) : DiscreteTopology r.Q := ⟨rfl⟩

def projection (r : Factor G) : G →* r.Q := QuotientGroup.mk' r.N

def ofHom [Finite H] (f : G →* H) (h : IsPGroup 2 H) : Factor G where
  N := f.ker
  finite := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
  two := (h.to_subgroup f.range).of_equiv (QuotientGroup.quotientKerEquivRange f).symm

end Factor

abbrev Product (G : Type) [Group G] := ∀ r : Factor G, r.Q

def diagonal (G : Type) [Group G] : G →* Product G where
  toFun g r := r.projection g
  map_mul' x y := funext fun r => r.projection.map_mul x y
  map_one' := funext fun r => r.projection.map_one

abbrev Completion (G : Type) [Group G] := ↥(diagonal G).range.topologicalClosure

instance : CompactSpace (Completion G) :=
  isCompact_iff_compactSpace.mp (diagonal G).range.isClosed_topologicalClosure.isCompact

def profinite (G : Type) [Group G] := ProfiniteGrp.of (Completion G)

/-- The canonical homomorphism. -/
def η (G : Type) [Group G] : G →* Completion G :=
  (diagonal G).codRestrict _ fun x =>
    (diagonal G).range.le_topologicalClosure ⟨x,rfl⟩

theorem dense (G : Type) [Group G] : DenseRange (η G) := by
  intro x
  rw [closure_subtype,← Set.range_comp]
  exact x.property

def component (r : Factor G) : Completion G →* r.Q where
  toFun x := x.val r
  map_one' := rfl
  map_mul' _ _ := rfl

theorem component_continuous (r : Factor G) : Continuous (component r) :=
  (continuous_apply r).comp continuous_subtype_val

/-- The finite 2-groups with their discrete topologies separate points. -/
def Separated (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  ∀ x y : P, x ≠ y →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (_ : IsPGroup 2 Q) (f : P →* Q),
      @Continuous P Q _ ⊥ f ∧ f x ≠ f y

theorem separated (G : Type) [Group G] : Separated (Completion G) := by
  intro x y ne
  obtain ⟨r,h⟩ : ∃ r : Factor G, x.val r ≠ y.val r := by
    by_contra! h
    exact ne (Subtype.ext (funext h))
  exact ⟨r.Q,inferInstance,inferInstance,r.two,component r,component_continuous r,h⟩

/-- The order of each fixed coordinate divides a power of two.
Consequently the powers of any element indexed by 2^k tend to one. -/
theorem tendsto_powers (x : Completion G) :
    Filter.Tendsto (fun k : ℕ => x ^ (2^k)) Filter.atTop (nhds 1) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro r
  apply Filter.EventuallyEq.tendsto
  obtain ⟨k,hk⟩ := r.two (component r x)
  apply Filter.eventually_atTop.mpr
  refine ⟨k,?_⟩
  intro j hj
  change component r (x ^ (2^j)) = component r 1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [map_pow,map_one,pow_add,pow_mul,hk,one_pow]

/-- Every continuous discrete quotient is a finite 2-group. -/
theorem quotient (q : Completion G →* H) (sur : Function.Surjective q)
    (hq : @Continuous (Completion G) H _ ⊥ q) : Finite H ∧ IsPGroup 2 H := by
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := ⟨rfl⟩
  constructor
  · have hc := isCompact_range hq
    rw [sur.range_eq] at hc
    exact Set.finite_univ_iff.mp (hc.finite inferInstance)
  · intro y
    obtain ⟨x,rfl⟩ := sur y
    have hc := (hq.tendsto 1).comp (tendsto_powers x)
    have one : ∀ᶠ z in nhds (q 1), z = 1 := by
      rw [nhds_discrete]
      exact map_one q
    obtain ⟨k,e⟩ := (hc.eventually one).exists
    exact ⟨k,(map_pow q x _).symm.trans e⟩

theorem extends_finite [Finite H] (f : G →* H) (h : IsPGroup 2 H) :
    ∃ g : Completion G →* H, @Continuous (Completion G) H _ ⊥ g ∧
      ∀ x, g (η G x) = f x := by
  let r := Factor.ofHom f h
  let g : r.Q →* H := QuotientGroup.lift f.ker f le_rfl
  letI : TopologicalSpace H := ⊥
  have hc : Continuous g := continuous_of_discreteTopology
  exact ⟨g.comp (component r),hc.comp (component_continuous r),fun _ => rfl⟩

theorem injective (rf : Balls.RF G) (two : IsPGroup 2 G) : Function.Injective (η G) := by
  intro x y he
  by_contra h
  obtain ⟨Q,_,_,f,hf⟩ := rf x y h
  have h2 := two.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨g,_,hg⟩ := extends_finite f.rangeRestrict h2
  have E := congrArg g he
  rw [hg,hg] at E
  exact hf (congrArg Subtype.val E)

theorem surjective [Finite G] : Function.Surjective (η G) := by
  intro x
  have h := dense G x
  rw [(Set.finite_range (η G)).isClosed.closure_eq] at h
  exact h

theorem finite_iff (rf : Balls.RF G) (two : IsPGroup 2 G) :
    Finite (Completion G) ↔ Finite G :=
  ⟨fun _ => Finite.of_injective _ (injective rf two),
   fun _ => Finite.of_surjective _ surjective⟩

section Universal

variable [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H)

private abbrev Graph := ↥((η G).prod f).range.topologicalClosure

private def left : Graph f →* Completion G :=
  (MonoidHom.fst _ _).comp ((η G).prod f).range.topologicalClosure.subtype

private def right : Graph f →* H :=
  (MonoidHom.snd _ _).comp ((η G).prod f).range.topologicalClosure.subtype

private def graph (x : G) : Graph f :=
  ⟨(η G x, f x),((η G).prod f).range.le_topologicalClosure ⟨x,rfl⟩⟩

private theorem left_continuous : Continuous (left f) :=
  continuous_fst.comp continuous_subtype_val

private theorem right_continuous : Continuous (right f) :=
  continuous_snd.comp continuous_subtype_val

/-- On the closure of the graph every finite 2-quotient of the
second coordinate is determined by the first coordinate. -/
private theorem left_injective (h : Separated H) : Function.Injective (left f) := by
  intro x y he
  refine Subtype.ext (Prod.ext he ?_)
  change right f x = right f y
  by_contra hne
  obtain ⟨Q,_,_,hp,q,hq,hn⟩ := h _ _ hne
  obtain ⟨g,hg,e⟩ := extends_finite (q.comp f) hp
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  have closed : IsClosed {z : Completion G × H | g z.1 = q z.2} :=
    isClosed_eq (hg.comp continuous_fst) (hq.comp continuous_snd)
  have link (z : Graph f) : g (left f z) = q (right f z) := by
    have incl : (((η G).prod f).range : Set (Completion G × H)) ⊆
        {z : Completion G × H | g z.1 = q z.2} := by
      rintro _ ⟨a,rfl⟩
      exact e a
    exact closure_minimal incl closed z.property
  exact hn ((link x).symm.trans ((congrArg g he).trans (link y)))

variable [CompactSpace H]

private instance : CompactSpace (Graph f) :=
  isCompact_iff_compactSpace.mp ((η G).prod f).range.isClosed_topologicalClosure.isCompact

private theorem left_surjective : Function.Surjective (left f) := by
  intro x
  have closed := (isCompact_range (left_continuous f)).isClosed
  exact closure_minimal (s := Set.range (η G)) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨graph f a,rfl⟩) closed (dense G x)

/-- Every homomorphism to a compact pro-2 group extends continuously
and uniquely. Compactness makes the inverse of the graph projection
continuous. -/
theorem universal [T2Space H] (h : Separated H) :
    ∃! g : Completion G →* H, Continuous g ∧ ∀ x, g (η G x) = f x := by
  let e := MulEquiv.ofBijective (left f) ⟨left_injective f h,left_surjective f⟩
  have hc : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (left_continuous f)).symm.continuous
  let g := (right f).comp e.symm.toMonoidHom
  have hg : Continuous g := (right_continuous f).comp hc
  have extends_on (x : G) : g (η G x) = f x := by
    have E : e.symm (η G x) = graph f x := e.symm_apply_apply (graph f x)
    exact congrArg (right f) E
  refine ⟨g,⟨hg,extends_on⟩,?_⟩
  rintro a ⟨ha,ea⟩
  exact DFunLike.ext' ((dense G).equalizer ha hg (funext fun x =>
    (ea x).trans (extends_on x).symm))

end Universal

section Presentation

variable {X : Type} (r : Set (FreeGroup X))

def generator (i : X) : Completion (PresentedGroup r) :=
  η (PresentedGroup r) (PresentedGroup.of i)

theorem relations (w : FreeGroup X) (hw : w ∈ r) :
    FreeGroup.lift (generator r) w = 1 := by
  let a := (η (PresentedGroup r)).comp (PresentedGroup.mk r)
  rw [← FreeGroup.lift_unique (f := generator r) a (fun _ => rfl)]
  exact (congrArg (η (PresentedGroup r)) (PresentedGroup.one_of_mem hw)).trans (map_one _)

/-- The generators and the original ordinary word relators present
the completion in the pro-2 category. -/
theorem presentation [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] (h : Separated H) (a : X → H) (ok : ∀ w ∈ r, FreeGroup.lift a w = 1) :
    ∃! g : Completion (PresentedGroup r) →* H, Continuous g ∧
      ∀ i, g (generator r i) = a i := by
  let f := PresentedGroup.toGroup ok
  obtain ⟨g,⟨hg,e⟩,uniq⟩ := universal f h
  have gen (i : X) : f (PresentedGroup.of i) = a i := PresentedGroup.toGroup.of _
  refine ⟨g,⟨hg,fun i => (e _).trans (gen i)⟩,?_⟩
  rintro b ⟨hb,eb⟩
  have eq : b.comp (η (PresentedGroup r)) = f :=
    PresentedGroup.ext fun i => (eb i).trans (gen i).symm
  exact uniq b ⟨hb,DFunLike.congr_fun eq⟩

end Presentation

open Search.Raw
open Nat.Partrec (Code)

variable (A : Colored.Hierarchy)

theorem finite_run (p : List Bool) :
    Finite (Completion (groupOf (A.pres p).2)) ↔ Interpreter.U p ≠ none :=
  (finite_iff (A.residual p) (A.two p)).trans (A.switches p)

theorem finite_code (c : Code) :
    Finite (Completion (groupOf (A.family.pres c).2)) ↔ (c.eval 0).Dom :=
  (finite_iff (A.family.residual c) (A.family.two c)).trans (A.family.switches c)

/-- Even a partial algorithm promised to terminate on this one
computable family of ordinary presentations cannot decide finiteness
of the pro-2 groups they present. -/
theorem undecidable (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ c : Code, ∃ b : Bool, test (view (A.family.pres c).2) = Part.some b ∧
      (b = true ↔ Finite (Completion (groupOf (A.family.pres c).2))) := by
  intro good
  apply A.undecidable test ht
  intro c
  obtain ⟨b,hb,e⟩ := good c
  exact ⟨b,hb,e.trans (finite_iff (A.family.residual c) (A.family.two c))⟩

include A in
theorem no_decider (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ n, ∀ p : SyntaxAt n, ∃ b : Bool, test (view p) = Part.some b ∧
      (b = true ↔ Finite (Completion (groupOf p))) :=
  fun correct => undecidable A test ht (fun _ => correct _ _)

end
end ShortGroups.ProTwo
