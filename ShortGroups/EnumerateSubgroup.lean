import ShortGroups.WordProblem
import ShortGroups.Balls

/-! A finite alphabet in a finitely presented group has a computably
enumerable set of relations. The enumeration is allowed to be redundant. -/
namespace ShortGroups.Higman
noncomputable section
open Paper

variable {G : Type} [Group G] {d n : ℕ}

theorem finite_names [Group.FG G] :
    ∃ (d : ℕ) (f : Fin d → G), Function.Surjective (FreeGroup.lift f) := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  letI := fin.fintype
  let e := (Fintype.equivFin S).symm
  let f := fun i => (e i).val
  refine ⟨_,f,?_⟩
  have contain : Subgroup.closure S ≤ (FreeGroup.lift f).range := by
    rw [Subgroup.closure_le]
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨FreeGroup.of i, by rw [FreeGroup.lift_apply_of]; exact congrArg Subtype.val hi⟩
  rw [gen] at contain
  exact fun x => contain (Subgroup.mem_top x)

theorem all_relations (f : Fin d → G) (onto : Function.Surjective (FreeGroup.lift f)) :
    Sheet f (Subtype.val : {w : Word (Fin d) // value f w = 1} → _) := by
  constructor
  · exact fun i => i.2
  · intro D inst g hg
    have le : (FreeGroup.lift f).ker ≤ (FreeGroup.lift g).ker := by
      intro w hw
      have j (H : Type) [Group H] (a : Fin d → H) :
          value a w.toWord = FreeGroup.lift a w := by
        rw [value,←FreeGroup.lift_mk,FreeGroup.mk_toWord]
      apply MonoidHom.mem_ker.mpr
      rw [←j]
      exact hg ⟨_,(j G f).trans (MonoidHom.mem_ker.mp hw)⟩
    refine ⟨(FreeGroup.lift f).liftOfSurjective onto ⟨FreeGroup.lift g,le⟩,?_⟩
    intro i
    have e := MonoidHom.liftOfRightInverse_comp_apply (FreeGroup.lift f) _
      (Function.rightInverse_surjInv onto) (⟨FreeGroup.lift g,le⟩) (FreeGroup.of i)
    simp only [FreeGroup.lift_apply_of] at e
    exact e
  · intro D inst φ ψ agree
    have h : φ.comp (FreeGroup.lift f) = ψ.comp (FreeGroup.lift f) := by
      apply FreeGroup.ext_hom
      intro i
      simpa using agree i
    ext x
    obtain ⟨y,rfl⟩ := onto x
    exact DFunLike.congr_fun h y

open Search.Raw Primrec

theorem finite_relations (p : SyntaxAt n) :
    REPred (fun w : WordProblem.Word p => WordProblem.value p w = 1) := by
  let query := fun w : WordProblem.Word p => (view p, w.map strip, ([] : Search.Raw.Word))
  have cp : Primrec query :=
    (const _).pair ((list_map (g := fun _ => strip) .id ((dom_finite strip).comp snd)).pair (const _))
  have alg : PrimrecRel (fun w s => Balls.EqualAt (query w) s) :=
    Balls.equal_pr.comp (cp.comp fst) snd
  obtain ⟨inst,pr⟩ := alg
  let test := fun (w : WordProblem.Word p) (s : ℕ) =>
    @decide (Balls.EqualAt (query w) s) (inst (w,s))
  have a : Primrec₂ test := pr
  apply (Partrec.rfind a.to_comp.partrec₂).dom_re.of_eq
  intro w
  have valid : Balls.Valid p.1.val (w.map strip) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact x.1.isLt
  have e := Balls.proved_iff (p := p) valid (v := []) (by simp [Balls.Valid])
  rw [Nat.rfind_dom]
  suffices (∃ i, Balls.EqualAt (query w) i) ↔ WordProblem.value p w = 1 by
    rw [←this]
    apply exists_congr
    intro i
    simp [test]
  rw [Balls.value,Balls.read_strip,Balls.value,show Balls.read p.1.val [] = 1 from rfl,map_one] at e
  exact e

theorem re_of_embedding (f : Fin d → G) (p : SyntaxAt n) (ι : G →* groupOf p)
    (hi : Function.Injective ι) :
    REPred (fun w : Paper.Word (Fin d) => value f w = 1) := by
  let a := fun x : Fin d × Bool => bif x.2 then ι (f x.1) else (ι (f x.1))⁻¹
  choose image ev using fun x => WordProblem.onto p (a x)
  have pr : Primrec (fun w : Paper.Word (Fin d) => w.flatMap image) :=
    list_flatMap (g := fun _ => image) .id ((dom_finite image).comp snd)
  have e (w : Paper.Word (Fin d)) : WordProblem.value p (w.flatMap image) = ι (value f w) := by
    rw [map_value]
    change _ = (w.map a).prod
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons, WordProblem.value_append, ev, ih, List.map_cons, List.prod_cons]
  have h := (show Partrec _ from finite_relations p).comp pr.to_comp
  apply (show REPred (fun w : Paper.Word (Fin d) => WordProblem.value p (w.flatMap image) = 1) from h).of_eq
  intro w
  rw [e,← map_one ι,hi.eq_iff]

end
end ShortGroups.Higman
