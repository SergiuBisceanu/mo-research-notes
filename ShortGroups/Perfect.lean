import ShortGroups.Comparison

/-!
A finite proof of perfection. Adjoin all commutators of the signed
generators to the relators. The resulting quotient is abelian, and the
original group is perfect exactly when every generator of this quotient
has a proof of equality to the identity.
-/

namespace ShortGroups.Search
open Order

section Abelian

variable {A : Type} [Fintype A] [DecidableEq A] (r : Finset (FreeGroup A))

def abelian := r ∪ Finset.image₂ (fun x y => ⁅x,y⁆) (words A 0) (words A 0)

local notation "π" => PresentedGroup.mk (r : Set (FreeGroup A))
local notation "α" => PresentedGroup.mk (abelian r : Set (FreeGroup A))
local notation "G" => PresentedGroup (r : Set (FreeGroup A))

private theorem basic_mem (a : A) : FreeGroup.of a ∈ words A 0 :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,true),Finset.mem_univ _,rfl⟩)

private theorem abelian_commute (x y : FreeGroup A) : Commute (α x) (α y) := by
  induction x using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_left _
  | inv_of a h => rw [map_inv]; exact h.inv_left
  | mul x z h k => rw [map_mul]; exact h.mul_left k
  | of a =>
    induction y using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_right _
    | inv_of b h => rw [map_inv]; exact h.inv_right
    | mul y z h k => rw [map_mul]; exact h.mul_right k
    | of b =>
      rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact PresentedGroup.one_of_mem (Finset.mem_union.mpr (.inr
        (Finset.mem_image₂_of_mem (basic_mem a) (basic_mem b))))

theorem abelian_iff (x : FreeGroup A) :
    Derives (abelian r : Set (FreeGroup A)) x ↔ π x ∈ commutator G := by
  rw [derives_iff]
  constructor
  · intro h
    have incl : Subgroup.normalClosure (abelian r : Set (FreeGroup A)) ≤
        (commutator G).comap π := by
      apply Subgroup.normalClosure_le_normal
      intro z hz
      rw [SetLike.mem_coe,Subgroup.mem_comap]
      rcases Finset.mem_union.mp hz with hr|hc
      · rw [PresentedGroup.one_of_mem (rels := (r : Set (FreeGroup A))) hr]
        exact (commutator G).one_mem
      · obtain ⟨u,_,v,_,rfl⟩ := Finset.mem_image₂.mp hc
        rw [map_commutatorElement,commutator_eq_closure]
        exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)
    exact incl (PresentedGroup.mk_eq_one_iff.mp h)
  · intro h
    have holds : ∀ z ∈ (r : Set (FreeGroup A)),
        FreeGroup.lift (fun a => α (FreeGroup.of a)) z = 1 := by
      intro z hz
      rw [← FreeGroup.lift_unique (f := fun a => α (FreeGroup.of a)) α (fun _ => rfl)]
      exact PresentedGroup.one_of_mem (Finset.mem_union.mpr (.inl hz))
    let q := PresentedGroup.toGroup holds
    have eq : q.comp π = α := FreeGroup.ext_hom _ _ (fun _ => PresentedGroup.toGroup.of holds)
    have factor (z) : q (π z) = α z := DFunLike.congr_fun eq z
    have vanishes : commutator G ≤ q.ker := by
      rw [commutator_eq_closure,Subgroup.closure_le]
      intro z hz
      obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hz
      obtain ⟨u,rfl⟩ := PresentedGroup.mk_surjective _ a
      obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ b
      rw [SetLike.mem_coe,MonoidHom.mem_ker,map_commutatorElement,factor,factor]
      exact commutatorElement_eq_one_iff_commute.mpr (abelian_commute r _ _)
    exact (factor x).symm.trans (MonoidHom.mem_ker.mp (vanishes h))

theorem perfect_iff :
    commutator G = ⊤ ↔ ∃ s, ∀ (a : A) (b : Bool),
      signed a b ∈ facts (abelian r) s := by
  constructor
  · intro h
    have each (z : A × Bool) : ∃ s, signed z.1 z.2 ∈ facts (abelian r) s :=
      complete _ ((abelian_iff r _).mpr (by rw [h]; exact Subgroup.mem_top _))
    choose t ht using each
    exact ⟨Finset.univ.sup t,fun a b =>
      facts_mono _ (Finset.le_sup (Finset.mem_univ (a,b))) (ht (a,b))⟩
  · rintro ⟨s,h⟩
    exact top_unique fun g _ => PresentedGroup.generated_by _ _ (fun a =>
      (abelian_iff r _).mp (sound _ (h a true))) g

end Abelian

namespace Raw
open Primrec
variable {d n : ℕ}

def bracket (x y : Word) := mul (conjugate x y) (back y)

def augment (v : Data) : Data :=
  (v.1,v.2.1,v.2.2 ++ pairs bracket (words v.2.1 0) (words v.2.1 0))

def Perfect (v : Data) (s : ℕ) :=
  ∀ g ∈ generators v.2.1, g ∈ facts (augment v) s

theorem augment_pr : Primrec augment := by
  have b : Primrec₂ bracket := mul_pr.comp conjugate_pr (back_pr.comp snd)
  have w : Primrec (fun v : Data => words v.2.1 0) :=
    words_pr.comp (fst.comp snd) (const 0)
  exact fst.pair ((fst.comp snd).pair (list_append.comp (snd.comp snd)
    ((pairs_pr b).comp w w)))

theorem perfect_pr : PrimrecRel Perfect := by
  apply forall_pr (generators_pr.comp (fst.comp (snd.comp fst)))
  exact mem_pr.comp snd (facts_pr.comp (augment_pr.comp (fst.comp fst)) (snd.comp fst))

private theorem augment_model (p : SyntaxAt n) :
    Models (abelian (relators p)) ((augment (view p)).2.2.map red) := by
  have h (x y : F p.1.val) : bracket (emb x) (emb y) = emb ⁅x,y⁆ := by
    rw [bracket,conjugate,emb_mul,emb_back,emb_mul,emb_back,emb_mul,commutatorElement_def]
  have w := words_model (d := p.1.val) 0
  have z := w.prod w h
  let l := pairs bracket (words p.1.val 0) (words p.1.val 0)
  have eq : l.map red = l := by
    apply (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    obtain ⟨u,_,rfl⟩ := (z _).mp hx
    rw [red,emb,← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
    rfl
  change Models _ (((view p).2.2 ++ l).map red)
  rw [List.map_append,eq]
  exact (relators_model p).union z

private theorem extended_model (p : SyntaxAt n) (s : ℕ) :
    Models (Search.facts (abelian (relators p)) s) (facts (augment (view p)) s) := by
  induction s with
  | zero => exact (augment_model p).one
  | succ s ih =>
    have conj (x y : F p.1.val) : conjugate (emb x) (emb y) = emb (x * y * x⁻¹) := by
      rw [conjugate,emb_mul,emb_back,emb_mul]
    exact ih.union ((ih.prod ih emb_mul).union (ih.inverses.union
      ((words_model s).prod ih conj)))

theorem perfect_view (p : SyntaxAt n) :
    (∃ s, Perfect (view p) s) ↔ commutator (groupOf p) = ⊤ := by
  let S := Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))
  have eq : S = (relators p : Set (F p.1.val)) := by simp [S,relators]
  change (∃ s, Perfect (view p) s) ↔ commutator (PresentedGroup S) = ⊤
  rw [eq,perfect_iff]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,fun a b => (extended_model p s).mem.mp (h _ ?_)⟩
    exact generators_model.intro_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (a,b)))
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    intro g hg
    obtain ⟨z,hz,rfl⟩ := (generators_model (d := p.1.val) _).mp hg
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hz
    exact (extended_model p s).intro_mem (h a b)

noncomputable section

def Eligible (z t : ℕ) := Accept z t.unpair.1 ∧ Perfect (item z) t.unpair.2

def obstruction (z : ℕ) := flag (∃ t, Eligible z t) - flag (∃ t, Below z t)

theorem eligible_pr : PrimrecRel Eligible :=
  (accept_pr.comp fst (fst.comp (unpair.comp snd))).and
    (perfect_pr.comp (item_pr.comp fst) (snd.comp (unpair.comp snd)))

theorem obstruction_relative : Relative halts obstruction :=
  Relative.combine nat_sub.to_comp (Relative.question eligible_pr) (Relative.question below_pr)

theorem obstruction_zero (z : ℕ) :
    obstruction z = 0 ↔
      ((∃ t, Accept z t) ∧ (∃ u, Perfect (item z) u) → ∃ t, Below z t) := by
  classical
  have eq : (∃ t, Eligible z t) ↔ (∃ t, Accept z t) ∧ (∃ u, Perfect (item z) u) := by
    constructor
    · rintro ⟨t,a,b⟩
      exact ⟨⟨_,a⟩,⟨_,b⟩⟩
    · rintro ⟨⟨t,a⟩,⟨u,b⟩⟩
      exact ⟨Nat.pair t u,by simpa [Eligible] using And.intro a b⟩
  rw [← eq]
  by_cases a : ∃ t, Eligible z t <;> by_cases b : ∃ t, Below z t <;>
    simp [obstruction,flag,a,b]

def obstructions (a : ℕ) := Relative.total obstruction a (entries a).length

theorem obstructions_relative : Relative halts obstructions :=
  obstruction_relative.bounded_sum (list_length.comp entries_pr).to_comp

theorem obstructions_zero (n m : ℕ) :
    obstructions (Nat.pair n m) = 0 ↔ perfectOrder n ≤ m := by
  rw [obstructions,Relative.total_zero]
  simp only [entries,Nat.unpair_pair,obstruction_zero,Accept,Below]
  have at_index (i : ℕ) (hi : i < (data n).length) :
      item (Nat.pair (Nat.pair n m) i) = (data n)[i] := by
    simp [item,entries,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  constructor
  · intro h
    apply Finset.sup_le
    intro p _
    split
    next hp =>
      rcases finite_or_infinite (groupOf p) with fin|inf
      · have hv : view p ∈ data n := mem_data.mpr ⟨n,le_rfl,p,rfl⟩
        obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
        have h' := h i hi
        rw [at_index _ hi,e,charge_view,perfect_view] at h'
        obtain ⟨s,hs⟩ := (finite_view p).mpr fin
        exact ((small_iff p).mp (h' ⟨⟨s,⟨rfl,hp.1⟩,hs⟩,hp.2⟩)).2
      · simp [Nat.card_eq_zero_of_infinite]
    next => exact Nat.zero_le _
  · intro h i hi
    rw [at_index _ hi]
    obtain ⟨d,_,p,e⟩ := mem_data.mp (List.getElem_mem hi)
    rw [← e,charge_view,perfect_view]
    rintro ⟨⟨s,⟨eq,hp⟩,hs⟩,hc⟩
    change d = n at eq
    subst d
    exact (small_iff p).mpr ⟨(finite_view p).mp ⟨s,hs⟩,(perfect_le p hp hc).trans h⟩

end
end Raw

theorem perfect_upper_degree :
    TuringReducible (fun n => Part.some (perfectOrder n)) (fun n => Part.some (halts n)) :=
  Raw.obstructions_relative.first_zero Raw.obstructions_zero

end ShortGroups.Search

namespace ShortGroups.Interpreter

theorem perfect_degree {R : Rules U} (I : R.Implements) :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Search.halts n)) :=
  ⟨Search.perfect_upper_degree,perfect_lower_degree I⟩

end ShortGroups.Interpreter
