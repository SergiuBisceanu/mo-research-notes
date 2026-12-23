import ShortGroups.FiniteAlgebras
import ShortGroups.OneRelation

/-!
The presentation used for one additional relation.
First adjoin two free letters to the tensor product of the marker algebra
and the chosen coefficient algebra. One more tensor factor, with the
single equation ts = 1, supplies the shift. All these operations preserve
finite presentation, even though the models used to prove injectivity
may initially have infinitely many generators.
-/

namespace ShortGroups
noncomputable section
open Steinberg
local notation "𝕜" => ZMod 2

namespace FP

variable {X A : Type} [Ring A] [Algebra 𝕜 A]

/-- Difference polynomials for a relation given as pairs of words. -/
def differences (r : Free X → Free X → Prop) : Set (Free X) :=
  {z | ∃ a b, r a b ∧ z = a-b}

theorem ringQuot [Fintype X] (r : Free X → Free X → Prop) (h : (differences r).Finite) :
    FP (RingQuot r) := by
  let f := RingQuot.mkAlgHom 𝕜 r
  let x : X → RingQuot r := f ∘ FreeAlgebra.ι 𝕜
  have e : FreeAlgebra.lift 𝕜 x = f := by
    apply FreeAlgebra.hom_ext
    funext i
    exact FreeAlgebra.lift_ι_apply _ _
  refine Presents.finite (x := x) ?_ h
  constructor
  · rintro _ ⟨a,b,hab,rfl⟩
    rw [e,map_sub,sub_eq_zero]
    exact RingQuot.mkAlgHom_rel 𝕜 hab
  · intro R _ _ y hy
    have eq : ∀ ⦃a b⦄, r a b → FreeAlgebra.lift 𝕜 y a = FreeAlgebra.lift 𝕜 y b := by
      intro a b hab
      have hy' := hy _ ⟨a,b,hab,rfl⟩
      rwa [map_sub,sub_eq_zero] at hy'
    refine ⟨RingQuot.liftAlgHom 𝕜 ⟨_,eq⟩, ?_⟩
    intro i
    rw [show x i = RingQuot.mkAlgHom 𝕜 r (FreeAlgebra.ι 𝕜 i) from rfl,
      RingQuot.liftAlgHom_mkAlgHom_apply,FreeAlgebra.lift_ι_apply]
  · intro R _ _ u v h
    apply RingQuot.ringQuot_ext' 𝕜
    apply FreeAlgebra.hom_ext
    funext i
    exact h i

theorem shift_ring : FP (Shift.J 𝕜) := by
  apply ringQuot
  apply (Set.finite_singleton (FreeAlgebra.ι 𝕜 false * FreeAlgebra.ι 𝕜 true - 1)).subset
  rintro _ ⟨a,b,⟨rfl,rfl⟩,rfl⟩
  rfl

open Collapse

/-- Two unconstrained letters enlarge the alphabet without adding relators. -/
theorem adjoin (ha : FP A) : FP (E A) := by
  obtain ⟨X, _, x, s, hs, hx⟩ := unpack ha
  let j : X → X ⊕ Bool := Sum.inl
  let y : X ⊕ Bool → E A := Sum.elim (includeB A ∘ x) (letter A)
  refine Presents.finite (x := y) ?_ (hs.image (rename j))
  constructor
  · exact (satisfies_rename j y s).mpr (hx.valid.map (includeB A))
  · intro R _ _ z hz
    obtain ⟨f,hf⟩ := hx.lift _ ((satisfies_rename _ _ _).mp hz)
    refine ⟨specialize f (z (.inr false)) (z (.inr true)), ?_⟩
    rintro (i|b)
    · exact (specialize_include _ _ _ (x i)).trans (hf i)
    · cases b <;> exact specialize_letter _ _ _ _
  · intro R _ _ u v h
    apply specialize_ext
    · have he : u.comp (includeB A) = v.comp (includeB A) :=
        hx.unique (fun i => h (.inl i))
      exact DFunLike.congr_fun he
    · exact fun b => h (.inr b)

/-- The target for the natural embedding of units. -/
theorem shift (h : FP A) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (Shift.S 𝕜 A ≃* groupOf p) :=
  (h.tensor shift_ring).steinberg

theorem marker : FP OneRelation.D := by
  letI := universalRules.levels.finite 0
  exact of_relations (Markers.finite _ _)

/-- The ambient group for all the commuting involutions is finitely presented. -/
theorem ambient (h : FP A) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (OneRelation.Ambient A ≃* groupOf p) :=
  (marker.tensor h).adjoin.shift

end FP

namespace OneRelation

open WordProblem
variable {A : Type} [Ring A] [Algebra 𝕜 A] {n : ℕ} {p : SyntaxAt n}

/-- Passing to the displayed generators costs just a fixed substitution. -/
theorem print (e : Ambient A ≃* groupOf p) : Printed (fun q => e (relation A q)) := by
  let f : Letter × Bool → Ambient A :=
    fun z => if z.2 then alphabet A z.1 else (alphabet A z.1)⁻¹
  have eq (q : List Bool) : e (relation A q) = ((word q).map (e ∘ f)).prod := by
    rw [← read_relation,read,map_list_prod,List.map_map]
  exact (funext eq).symm ▸ Printed.substitute (e ∘ f) word_pr

variable [Nontrivial A]

theorem normal_print (e : Ambient A ≃* groupOf p) (q : List Bool) :
    Subgroup.normalClosure {e (relation A q)} = ⊤ ↔ Interpreter.U q ≠ none := by
  rw [← normal_iff A q]
  have h := Subgroup.map_normalClosure {relation A q} e.toMonoidHom e.surjective
  rw [Set.image_singleton] at h
  change _ = Subgroup.normalClosure {e (relation A q)} at h
  rw [← h, ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  exact (Subgroup.map_injective e.injective).eq_iff

/-- Undecidability of normal generation for literal signed words on the
generators of the ambient finite presentation. -/
theorem normal_presentation (e : Ambient A ≃* groupOf p) :
    ¬ComputablePred (fun w : Word p => Subgroup.normalClosure {value p w} = ⊤) := by
  obtain ⟨w, hw, he⟩ := print e
  intro h
  obtain ⟨b, hb, eb⟩ := ComputablePred.computable_iff.mp h
  apply halting_undecidable
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hb.comp hw.to_comp, funext fun q => ?_⟩
  dsimp only at he
  rw [← normal_print e q, ← he q]
  exact congrFun eb _

theorem fixed_ambient (ha : FP A) :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (Ambient A ≃* groupOf p) ∧
      ¬ComputablePred (fun w : Word p => Subgroup.normalClosure {value p w} = ⊤) := by
  obtain ⟨n,p,hp,⟨e⟩⟩ := ha.ambient
  exact ⟨n,p,hp,⟨e⟩,normal_presentation e⟩

end OneRelation

end
end ShortGroups
