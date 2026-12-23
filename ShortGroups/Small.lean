import ShortGroups.Effective

/-!
For exact comparisons with a given m, allow an arbitrary list of at most
m representatives. This is a second semidecision, so a halting oracle
suffices to tell whether a finite group contributes more than m to the
maximum. No multiplication table has to be decoded in this argument.
-/

namespace ShortGroups.Search
namespace Raw

open Primrec

def Small (v : Data × ℕ) (s : ℕ) : Prop :=
  ∃ l ∈ lists (words v.1.2.1 s) v.2,
    (∃ w ∈ l, w ∈ facts v.1 s) ∧ Closed l (generators v.1.2.1) (facts v.1 s) v.2

theorem small_pr : PrimrecRel Small := by
  apply exists_pr (lists_pr.comp (words_pr.comp (fst.comp (snd.comp (fst.comp fst))) snd)
    (snd.comp fst))
  apply PrimrecPred.and
  · apply exists_pr snd
    exact mem_pr.comp snd (facts_pr.comp (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
  · exact closed_pr.comp (snd.pair
      ((generators_pr.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))).pair
        ((facts_pr.comp (fst.comp (fst.comp fst)) (snd.comp fst)).pair
          (snd.comp (fst.comp fst)))))

variable {n m d s : ℕ}

private theorem submodel {l : List Word} (h : ∀ w ∈ l, w ∈ words d s) :
    ∃ S : Finset (F d), Models S l := by
  let S := (Search.words (Fin d) s).filter fun x => emb x ∈ l
  refine ⟨S,fun w => ⟨fun hw => ?_,?_⟩⟩
  · obtain ⟨x,hx,rfl⟩ := (words_model s w).mp (h w hw)
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hw⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (Finset.mem_filter.mp hx).2

theorem small_bound (p : SyntaxAt n) (h : Small (view p,m) s) :
    Finite (groupOf p) ∧ Nat.card (groupOf p) ≤ m := by
  change (∃ l ∈ lists (words p.1.val s) m,
    (∃ w ∈ l, w ∈ facts (view p) s) ∧ Closed l (generators p.1.val) (facts (view p) s) m) at h
  obtain ⟨l,hl,⟨w,hw,first⟩,bound,step⟩ := h
  obtain ⟨S,H⟩ := submodel (mem_lists.mp hl).2
  obtain ⟨x,hx,rfl⟩ := (H _).mp hw
  have f := facts_model p s
  have D : ∀ (u : ↥S) (a : Fin p.1.val) (b : Bool),
      ∃ v : ↥S, Order.Derives (↑(relators p) : Set (FreeGroup (Fin p.1.val))) (u.val * Order.signed a b * v.val⁻¹) := by
    intro u a b
    have hg : emb (Order.signed a b) ∈ generators p.1.val :=
      generators_model.intro_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (a,b)))
    obtain ⟨y,hy,e⟩ := step _ (H.intro_mem u.property) _ hg
    obtain ⟨z,hz,rfl⟩ := (H _).mp hy
    rw [emb_mul,emb_back,emb_mul,f.mem] at e
    exact ⟨⟨z,hz⟩,sound _ e⟩
  choose v hv using D
  let e := Fintype.equivFin ↥S
  let c : Order.Cover (↑(relators p) : Set (FreeGroup (Fin p.1.val))) (Fintype.card ↥S) := {
    words := fun i => (e.symm i).val
    start := e ⟨x,hx⟩
    first := by rw [e.symm_apply_apply]; exact sound _ (f.mem.mp first)
    next := fun i a b => e (v (e.symm i) a b)
    step := by
      intro i a b
      rw [e.symm_apply_apply]
      exact hv _ _ _
  }
  rw [← presented]
  have le := Nat.card_le_card_of_surjective _ (Order.covered c)
  rw [Nat.card_fin,Fintype.card_coe] at le
  exact ⟨Finite.of_surjective _ (Order.covered c),le.trans (H.card.ge.trans bound)⟩

private theorem finite_bound {I : Type} [Fintype I] (P : I → ℕ → Prop)
    (mono : ∀ i m n, m ≤ n → P i m → P i n) (each : ∀ i, ∃ t, P i t) :
    ∃ t, ∀ i, P i t := by
  choose t ht using each
  exact ⟨Finset.univ.sup t, fun i => mono i _ _
    (Finset.le_sup (Finset.mem_univ i)) (ht i)⟩

private theorem with_cover (p : SyntaxAt n) {N : ℕ} (C : Order.Cover (↑(relators p) : Set (FreeGroup (Fin p.1.val))) N)
    (le : N ≤ m) : ∃ s, Small (view p,m) s := by
  obtain ⟨t,hw⟩ := finite_bound (fun i a => C.words i ∈ Search.words (Fin p.1.val) a)
    (fun _ _ _ l h => words_mono l h) (fun i => exhaustive (C.words i))
  obtain ⟨b,hb⟩ := complete _ C.first
  let I := Fin N × Fin p.1.val × Bool
  let target (z : I) := C.words z.1 * Order.signed z.2.1 z.2.2 *
    (C.words (C.next z.1 z.2.1 z.2.2))⁻¹
  obtain ⟨a,ha⟩ := finite_bound (fun z k => target z ∈ Search.facts (relators p) k)
    (fun _ _ _ l h => facts_mono _ l h) (fun z => complete _ (C.step z.1 z.2.1 z.2.2))
  let s := t + b + a
  let l := List.ofFn (fun i => emb (C.words i))
  have hl : l.length ≤ m := by simpa [l] using le
  have hmem (i) : emb (C.words i) ∈ l := List.mem_ofFn.mpr ⟨i,rfl⟩
  refine ⟨s,l,mem_lists.mpr ⟨hl,?_⟩,⟨_,hmem C.start,?_⟩,?_,?_⟩
  · intro w e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    exact (words_model s).intro_mem (words_mono (by dsimp [s]; omega : t ≤ s) (hw i))
  · exact (facts_model p s).intro_mem (facts_mono _ (by dsimp [s]; omega : b ≤ s) hb)
  · exact (List.dedup_sublist l).length_le.trans hl
  · intro w e g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    obtain ⟨z,hz,rfl⟩ := (generators_model (d := p.1.val) _).mp hg
    obtain ⟨⟨j,u⟩,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨_,hmem (C.next i j u),?_⟩
    rw [emb_mul,emb_back,emb_mul]
    exact (facts_model p s).intro_mem (facts_mono _ (by dsimp [s]; omega : a ≤ s) (ha (i,j,u)))

theorem small_iff (p : SyntaxAt n) :
    (∃ s, Small (view p,m) s) ↔ Finite (groupOf p) ∧ Nat.card (groupOf p) ≤ m := by
  constructor
  · rintro ⟨s,h⟩
    exact small_bound p h
  · rw [← presented]
    rintro ⟨fin,le⟩
    obtain ⟨C⟩ := Order.cover_exists (S := (↑(relators p) : Set (FreeGroup (Fin p.1.val))))
    exact with_cover p C le

end Raw
end ShortGroups.Search
