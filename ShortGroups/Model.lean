import ShortGroups.Algebra
import ShortGroups.FiniteRing
import ShortGroups.Input

/-!
For any finite alphabet, any local rule table and any compatible phase masks,
construct a bounded ordinary presentation. Finiteness of its perfect group
is equivalent to a bound on lengths of surviving compatible words.
This theorem is independent of the simulation of programs.
-/

namespace ShortGroups.Paper

open Span.Presentation Steinberg Transfer
noncomputable section

variable {A : Type} [Fintype A] {k b : ℕ} {T : Table A} {ok : ZMod (2^k) → A → Prop}

/-- Word lengths visible at some phase of the circular track. -/
def visible (T : Table A) (ok : ZMod (2^k) → A → Prop) :=
  T.live (fun w => ∃ s, Paths.compatible ok s w)

private theorem perfect_image {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (h : commutator G = ⊤) : commutator H = ⊤ := by
  let f := e.toMonoidHom
  have eq : Subgroup.map f ⊤ = ⊤ := by
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.surjective
  have he := congrArg (Subgroup.map f) h
  rw [commutator_def,Subgroup.map_commutator,eq] at he
  exact he

theorem word_group (h : Preserves T ok) (size : charge (Fintype.card A) k ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ commutator (groupOf p) = ⊤ ∧
      (Finite (groupOf p) ↔ ∃ B, ∀ l, visible T ok l → l ≤ B) ∧
      ∀ l, visible T ok l → Nonempty (Fin (l+1) ↪ groupOf p) := by
  obtain ⟨p,hp,⟨e⟩⟩ := present T ok size
  have inj (l) (hl : visible T ok l) : Nonempty (Fin (l+1) ↪ groupOf p) := by
    obtain ⟨s,w,rfl,hw⟩ := (bottom h l).mp hl
    obtain ⟨f⟩ := prefixes _ _ (graded h) hw
    let pos : Root 5 := ⟨0,1,by decide⟩
    let g : Q T ok ↪ St 5 (Q T ok) := ⟨_,root_injective pos⟩
    exact ⟨(f.trans g).trans e.toEquiv.toEmbedding⟩
  refine ⟨p,hp,perfect_image e (perfect (by decide)),⟨?_,?_⟩,inj⟩
  · intro fin
    refine ⟨Nat.card (groupOf p),fun l hl => ?_⟩
    obtain ⟨f⟩ := inj l hl
    have hh := Nat.card_le_card_of_injective f f.injective
    rw [Nat.card_fin] at hh
    omega
  · rintro ⟨B,hB⟩
    haveI : Finite (Q T ok) := finite_span _ _ (spanning h) B (fun q hq =>
      hB _ ((bottom h _).mpr ⟨q.1,q.2,rfl,hq⟩))
    haveI : Finite (St 5 (Q T ok)) := finite_ring (by decide)
    exact Finite.of_surjective _ e.surjective

/-- Plug a length tower into the presentation theorem. -/
theorem from_words {M : Machine} {p : List Bool}
    (h : Preserves T ok) (size : charge (Fintype.card A) k ≤ b)
    (D : Tower (fun t => M p = some t)) (link : ∀ l, D.live 0 l ↔ visible T ok l) :
    ∃ r : Realization M p b, commutator (groupOf r.presentation) = ⊤ := by
  obtain ⟨g,c,hg,fin,inj⟩ := word_group h size
  refine ⟨⟨D,g,c,?_,?_⟩,hg⟩
  · rintro ⟨B,hB⟩
    exact fin.mpr ⟨B,fun l hl => hB l ((link l).mpr hl)⟩
  · intro l hl
    obtain ⟨f⟩ := inj l ((link l).mp hl)
    exact ⟨Fin.castSuccEmb.trans f⟩

end
end ShortGroups.Paper
