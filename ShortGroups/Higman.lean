import ShortGroups.EnumerateSubgroup
import ShortGroups.HigmanUniversal
import ShortGroups.AdianRabin
import ShortGroups.UniversalAlgebra
import ShortGroups.TapeDevice
import ShortGroups.KazhdanAll
/-!
One finite presentation serves for all finitely generated recursively
presented groups. The same algebra also gives one fixed set of generators
for the normal generation problem.
-/

namespace ShortGroups
noncomputable section
namespace Higman
open Steinberg
local notation "𝕜" => ZMod 2

def Universal (A : Type) [Ring A] : Prop :=
  ∀ (H : Type) [Group H], Recursive H → ∃ f : H →* Aˣ, Function.Injective f

theorem nonzero {H X B : Type} [Group H] (S : Device H X B) :
    Nontrivial S.Ambient := by
  letI : Nonempty S.Index := ⟨⟨⟨1,S.one_ne⟩,[],1⟩⟩
  exact S.rep.toRingHom.domain_nontrivial

theorem universal_algebra :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra 𝕜 A) (_ : Nontrivial A), FP A ∧ Universal A := by
  obtain ⟨M,em,_⟩ := Clock.runner Grid.effective
  have recog (w : List Grid.X) : M.value (w.flatMap Grid.code) ≠ none ↔ Grid.accept w :=
    (not_congr (em _)).trans (Grid.halts w)
  let S := Machine.device M Grid.code Grid.assign Grid.bar Grid.assign_inv
    Grid.accept recog Grid.assign_ok
  refine ⟨S.Ambient, inferInstance, inferInstance, nonzero S, FP.of_relations S.finite, ?_⟩
  intro H _ h
  exact Grid.universal S.unit S.unit_bar S.unit_accept S.unit_sound h

theorem recursive_of_embedding {G : Type} [Group G] [Group.FG G] {n : ℕ}
    (p : SyntaxAt n) (ι : G →* groupOf p) (hi : Function.Injective ι) :
    Recursive G := by
  obtain ⟨d,f,h⟩ := finite_names (G := G)
  exact ⟨d,f,{w | Paper.value f w = 1},all_relations f h,re_of_embedding f p ι hi⟩

/-- Higman's theorem, with the same finitely presented overgroup in
every instance. -/
theorem higman :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧
      ∀ (G : Type) [Group G] [Group.FG G],
        Recursive G ↔ ∃ ι : G →* groupOf p, Function.Injective ι := by
  obtain ⟨A,_,_,_,ha,univ⟩ := universal_algebra
  obtain ⟨n,p,hp,⟨e⟩⟩ := ha.shift
  refine ⟨n,p,hp,?_⟩
  intro G _ _
  constructor
  · intro h
    obtain ⟨f,hf⟩ := univ G h
    exact ⟨e.toMonoidHom.comp ((Shift.embed 𝕜 A).comp f),
      e.injective.comp ((Shift.embed_injective 𝕜 A).comp hf)⟩
  · rintro ⟨ι,hi⟩
    exact recursive_of_embedding p ι hi

end Higman
open Higman

theorem adian_rabin_markov {P : (G : Type) → [Group G] → Prop} (h : AdianRabin.Markov P)
    (test : Search.Raw.Data →. Bool) (ht : Partrec test) :
    ¬ AdianRabin.Decides P test := by
  obtain ⟨A,_,_,_,ha,univ⟩ := universal_algebra
  exact adian_rabin_universal ha (fun p => univ _ (recursive_presentation p)) h test ht


namespace OneRelation
open Steinberg Steinberg.Collapse WordProblem
universe v

/-- All the embeddings may be chosen before the input is specified. -/
theorem one_relation :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ commutator (groupOf p) = ⊤ ∧
      GroupApproximation.HasKazhdanPropertyT.{0,v} (groupOf p) ∧
      ¬ComputablePred (fun w : Word p => Subgroup.normalClosure {value p w} = ⊤) ∧
      ∃ w : List Bool → Word p, Primrec w ∧
        (∀ q, orderOf (value p (w q)) = 2) ∧
        (∀ q t, Commute (value p (w q)) (value p (w t))) ∧
        (∀ q, Subgroup.normalClosure {value p (w q)} = ⊤ ↔ Interpreter.U q ≠ none) ∧
        ∀ (H : Type) [Group H], Recursive H →
          ∃ j : H →* groupOf p, Function.Injective j ∧
            ∀ q, Interpreter.U q = none →
              Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {value p (w q)})).comp j) := by
  obtain ⟨A,_,_,_,ha,univ⟩ := universal_algebra
  obtain ⟨n,p,hp,⟨e⟩⟩ := ha.ambient
  obtain ⟨w,pr,hw⟩ := print e
  refine ⟨n,p,hp,?_,?_,normal_presentation e,w,pr,?_,?_,?_,?_⟩
  · have h : commutator (Ambient A) = ⊤ := perfect (by decide)
    have h' := congrArg (Subgroup.map e.toMonoidHom) h
    rw [commutator_def,Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective] at h'
    exact h'
  · apply GroupApproximation.HasKazhdanPropertyT.of_surjective e.toMonoidHom e.surjective
    exact Kazhdan.rank_five ((FP.marker.tensor ha).adjoin.tensor FP.shift_ring)
  · intro q
    rw [hw,e.orderOf_eq,order_two]
  · intro q t
    rw [hw,hw]
    exact (commute A q t).map e
  · intro q
    rw [hw, normal_print]
  · intro H _ h
    obtain ⟨i,hi⟩ := univ H h
    refine ⟨e.toMonoidHom.comp ((rightCopy D A).comp i),
      e.injective.comp ((copy_injective A).comp hi),?_⟩
    intro q hq
    rw [hw]
    have hn := Subgroup.map_normalClosure {relation A q} e.toMonoidHom e.surjective
    rw [Set.image_singleton] at hn
    let eq := QuotientGroup.congr _ _ e hn
    exact eq.injective.comp ((survives A hq).comp hi)

end OneRelation
end
end ShortGroups
