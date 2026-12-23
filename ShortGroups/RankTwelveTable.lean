import ShortGroups.RankTwelveKernels
import ShortGroups.WordGrading

/-!
For a word algebra the equations are already polynomials over the
two-element field. A move u = v contributes the two terms u,v.
A forbidden word contributes just one term.
-/

namespace ShortGroups.RankTwelve
noncomputable section

variable {A R : Type} {d : ℕ} {s : Equations}

def Describes (T : Transfer.Table A) (e : A ≃ Fin d) (s : Equations) : Prop :=
  ∀ p, p ∈ s ↔
    (∃ u v, T.replace u v ∧ p = [u.map (fun x => (e x).val),v.map (fun x => (e x).val)]) ∨
    (∃ u, T.zero u ∧ p = [u.map (fun x => (e x).val)])

namespace Describes
open WordGrading

variable {T : Transfer.Table A} {e : A ≃ Fin d} (h : Describes T e s)

include h in
theorem well : Well d s := by
  intro w hw i hi
  obtain ⟨p,hp,hwp⟩ := List.mem_flatten.mp hw
  have inside (u : List A) (hu : i ∈ u.map (fun x => (e x).val)) : i < d := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact (e a).isLt
  rcases (h p).mp hp with ⟨u,v,_,rfl⟩|⟨u,_,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hwp
    rcases hwp with rfl|rfl <;> exact inside _ hi
  · obtain rfl := List.mem_singleton.mp hwp
    exact inside _ hi

section Evaluation
variable [Ring R] [Algebra (ZMod 2) R]

theorem term_eq (x : Fin d → R) (u : List A) :
    FreeAlgebra.lift (ZMod 2) x (term d (u.map fun a => (e a).val)) =
      (u.map (x ∘ e)).prod := by
  simp [term,letter,map_list_prod,List.map_map,Function.comp_def]

include h in
theorem rules_iff [CharP R 2] (x : Fin d → R) :
    FP.Satisfies x (equations d s) ↔ Span.Rules T (x ∘ e) := by
  constructor
  · intro j
    constructor
    · intro u v huv
      have m := (h _).mpr (.inl ⟨u,v,huv,rfl⟩)
      have a := j _ ⟨_,m,rfl⟩
      simpa only [poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,map_add,term_eq,CharTwo.add_eq_zero] using a
    · intro u hu
      have m := (h _).mpr (.inr ⟨u,hu,rfl⟩)
      have a := j _ ⟨_,m,rfl⟩
      simpa only [poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,term_eq] using a
  · rintro j _ ⟨p,hp,rfl⟩
    rcases (h p).mp hp with ⟨u,v,m,rfl⟩|⟨u,m,rfl⟩
    · simpa only [poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,map_add,term_eq,CharTwo.add_eq_zero] using j.replace m
    · simpa only [poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,term_eq] using j.zero m

end Evaluation

local instance baseChar : CharP (PowerWitness.Base T) 2 :=
  Span.Presentation.characteristic (PowerWitness.base_preserves T)

include h in
theorem models : FP.Satisfies (PowerWitness.letter T ∘ e.symm) (equations d s) := by
  rw [h.rules_iff]
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using
    (show Span.Rules T (PowerWitness.letter T) from
      Span.Presentation.rules T PowerWitness.unrestricted)

def toBase (h : Describes T e s) : RingOf d s →+* PowerWitness.Base T :=
  (FP.descend h.models).toRingHom

include h in
theorem iso :
    ∃ b : RingOf d s ≃+* PowerWitness.Base T, Augmented b (aug T) := by
  let f := h.toBase
  letI : Nontrivial (RingOf d s) := ((aug T).comp f).domain_nontrivial
  letI : CharP (RingOf d s) 2 :=
    charP_of_injective_algebraMap' (ZMod 2) (RingOf d s) 2
  let a := FP.letters (equations d s)
  have rules := (h.rules_iff a).mp (FP.letters_satisfy _)
  let g := extend rules
  have hf (i : Fin d) : f (a i) = PowerWitness.letter T (e.symm i) :=
    FP.descend_letter h.models i
  have hg (x : A) : g (PowerWitness.letter T x) = a (e x) := extend_letter rules x
  have fg : f.comp g = RingHom.id _ := by
    apply on_letters
    intro x
    rw [RingHom.comp_apply,hg,hf,Equiv.symm_apply_apply,RingHom.id_apply]
  have gf : g.comp f = RingHom.id _ := by
    have H : FP.linearize (g.comp f) = FP.linearize (RingHom.id _) := by
      apply FP.ext
      intro i
      change g (f (a i)) = a i
      rw [hf,hg,Equiv.apply_symm_apply]
    exact congrArg AlgHom.toRingHom H
  refine ⟨RingEquiv.ofRingHom f g fg gf,?_⟩
  intro i
  change aug T (f (a i)) = 0
  rw [hf,aug,extend_letter]

include h in
theorem kernel :
    ∃ (m : ℕ) (k : SyntaxAt m), kernelOut d s = Search.Raw.view k ∧
      Nonempty ((Steinberg.Congruence.change 12 (aug T)).ker ≃* groupOf k) ∧
      cost k ≤ m ∧ m ≤ ceiling d s := by
  obtain ⟨b,hb⟩ := h.iso
  exact kernelOut_spec b _ hb h.well

include h in
theorem dedup : Describes T e s.dedup :=
  fun p => List.mem_dedup.trans (h p)

include h in
theorem small (p : Polynomial) (hp : p ∈ s) :
    p ∈ Search.Raw.lists (short d) 2 := by
  have E (u : List A) (l : u.length ≤ 2) :
      u.map (fun x => (e x).val) ∈ short d :=
    mem_short.mpr ⟨by simpa using l,by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact (e j).isLt⟩
  rw [Search.Raw.mem_lists]
  rcases (h p).mp hp with ⟨u,v,m,rfl⟩|⟨u,m,rfl⟩
  · obtain ⟨_,lu,eq⟩ := T.size m
    have lv : v.length ≤ 2 := eq ▸ lu
    simp [E u lu,E v lv]
  · simp [E u (T.zero_size m).2]

include h in
theorem weight_le : weight s ≤ 7 * s.length := by
  have aux (r : Equations)
      (hr : ∀ p ∈ r, p ∈ Search.Raw.lists (short d) 2) : weight r ≤ 7 * r.length := by
    induction r with
    | nil => simp [weight]
    | cons p r ih =>
      have x := ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))
      obtain ⟨p2,hp⟩ := Search.Raw.mem_lists.mp (hr p List.mem_cons_self)
      have terms (q : Polynomial) (hq : ∀ w ∈ q, w ∈ short d) :
          q.flatten.length ≤ 2 * q.length := by
        induction q with
        | nil => simp
        | cons w q iq =>
          have l := (mem_short.mp (hq w List.mem_cons_self)).1
          have j := iq (fun a ha => hq a (List.mem_cons_of_mem _ ha))
          rw [List.flatten_cons,List.length_append,List.length_cons]
          omega
      have := terms p hp
      unfold weight at x ⊢
      rw [List.length_cons,List.flatten_cons,List.length_append,
        List.flatten_append,List.length_append]
      omega
  exact aux s h.small

include h in
theorem dedup_size : s.dedup.length ≤ 3 * (1+d)^4 := by
  have le : s.dedup.length ≤ (Search.Raw.lists (short d) 2).length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup s)]
    refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
    intro x hx
    exact List.mem_toFinset.mpr (h.dedup.small x (List.mem_toFinset.mp hx))
  have step (n : ℕ) : (Search.Raw.lists (short d) (n+1)).length =
      (short d).length * (Search.Raw.lists (short d) n).length + 1 := by
    change ([] :: (short d).flatMap (fun x =>
      (Search.Raw.lists (short d) n).map (x :: ·))).length = _
    simp [List.length_flatMap]
  rw [step 1,step 0] at le
  have a : (short d).length ≤ (1+d)^2 := by rw [short_length]; nlinarith
  have c := Nat.mul_le_mul a a
  rw [← pow_add,show 2 + 2 = 4 from rfl] at c
  have b : (1+d)^2 ≤ (1+d)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have e1 : 1 ≤ (1+d)^4 := Nat.one_le_pow _ _ (by omega)
  change s.dedup.length ≤ (short d).length * ((short d).length * 1 + 1) + 1 at le
  rw [Nat.mul_one,Nat.mul_add,Nat.mul_one] at le
  omega

end Describes

def tableOut (d : ℕ) (s : Equations) := kernelOut d s.dedup

theorem tableOut_pr : Primrec₂ tableOut :=
  kernelOut_pr.comp Primrec.fst (Search.Raw.dedup_pr.comp Primrec.snd)

def constant : ℕ := Nat.card Truncations.Scalars *
  (3 * (110000 * 22) + Nat.card Truncations.Scalars)

/-- With unary and binary rules the presentation budget is quartic in
the alphabet size, independently of repetitions in the input list. -/
theorem Describes.print {T : Transfer.Table A} {e : A ≃ Fin d} (h : Describes T e s) :
    ∃ (m : ℕ) (k : SyntaxAt m), tableOut d s = Search.Raw.view k ∧
      Nonempty ((Steinberg.Congruence.change 12 (WordGrading.aug T)).ker ≃* groupOf k) ∧
      cost k ≤ m ∧ m ≤ constant * (1+d)^4 := by
  obtain ⟨m,k,v,i,l,b⟩ := h.dedup.kernel
  refine ⟨m,k,v,i,l,b.trans ?_⟩
  rw [constant,ceiling,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  have z : Nat.card Truncations.Scalars ≤ Nat.card Truncations.Scalars * (1+d)^4 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have w := h.dedup.weight_le
  have n := h.dedup_size
  unfold limit
  omega

end
end ShortGroups.RankTwelve
