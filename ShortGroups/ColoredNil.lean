import ShortGroups.Colored
import ShortGroups.WordGrading
import ShortGroups.Vendor.Algebra.PositiveMatrices

/-!
The matrix test is stated for the monoid-algebra presentation. The
positive span maps onto the augmentation kernel in the word presentation,
including after imposing additional zero relations.
-/

namespace ShortGroups.Colored

open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open PowerWitness Span.Presentation Steinberg.Congruence Steinberg.Congruence.Offsets

noncomputable section

variable {A : Type} (T : Transfer.Table A)

local instance baseChar : CharP (Base T) 2 := characteristic (base_preserves T)

theorem lift_positive {R : Type} [Ring R] [Algebra (ZMod 2) R]
    (f : R →+* Base T) (P : Submodule (ZMod 2) R)
    (hw : ∀ w : List A, w ≠ [] → ∃ r ∈ P, f r = value (letter T) w)
    (b : Base T) (hb : WordGrading.aug T b = 0) : ∃ r ∈ P, f r = b := by
  let g := algebraMap (ZMod 2) (Base T)
  have he (w : List A) : ∃ r ∈ P,
      f r = value (letter T) w - g (WordGrading.aug T (value (letter T) w)) := by
    cases w with
    | nil => exact ⟨0,P.zero_mem,by simp [value]⟩
    | cons c w =>
      obtain ⟨r,hr,hf⟩ := hw (c::w) (by simp)
      refine ⟨r,hr,?_⟩
      rw [hf]
      simp [value,WordGrading.aug,WordGrading.extend_letter]
  choose r hr hf using he
  obtain ⟨s,rfl⟩ := WordGrading.span T b
  refine ⟨∑ p ∈ s, r p.2,P.sum_mem (fun p _ => hr _),?_⟩
  rw [map_sum]
  simp only [hf,Finset.sum_sub_distrib]
  rw [← map_sum,← map_sum,hb,map_zero,sub_zero]

theorem descend_nil {R : Type} [Ring R] [Algebra (ZMod 2) R]
    (f : R →+* Base T) (P : Submodule (ZMod 2) R)
    (hw : ∀ w : List A, w ≠ [] → ∃ r ∈ P, f r = value (letter T) w)
    (n : ℕ) (nil : ∀ X : Mat n R, (∀ i j, X i j ∈ P) → IsNilpotent X) :
    MatrixNil n (WordGrading.aug T) := by
  intro X hx
  choose Y hy he using fun i j => lift_positive T f P hw (X i j) (hx i j)
  have e : f.mapMatrix (Matrix.of Y) = X := Matrix.ext he
  rw [← e]
  exact (nil (Matrix.of Y) hy).map f.mapMatrix

variable {h : ℕ} (hh : 4 ≤ h) (S : Schedule (2^h)) (d : ℕ) (kill : Prop)

open WordAlgebra in
def descend : (Codec.algebraTable (by omega) S d).Algebra (K:=ZMod 2) →+*
    Base (table hh S d kill) := by
  let W := Codec.algebraTable (by omega) S d
  let a := letter (table hh S d kill)
  let F := MonoidAlgebra.lift (ZMod 2) (FreeMonoid (Codec.Raw h)) (Base (table hh S d kill))
    (FreeMonoid.lift a)
  have ha : Span.Rules (table hh S d kill) a := rules _ unrestricted
  have H : W.ideal (K:=ZMod 2) ≤ TwoSidedIdeal.ker F := by
    apply TwoSidedIdeal.span_le.mpr
    rintro v (⟨b,c,hbc,rfl⟩ | ⟨b,hb,rfl⟩)
    · change F (monomial b - monomial c) = 0
      simp only [map_sub,F,monomial,MonoidAlgebra.lift_single,one_smul,FreeMonoid.lift_apply]
      exact sub_eq_zero.mpr (ha.replace (u:=b.toList) (v:=c.toList) hbc)
    · change F (monomial b) = 0
      simp only [F,monomial,MonoidAlgebra.lift_single,one_smul,FreeMonoid.lift_apply]
      exact ha.zero (u:=b.toList) (Or.inl hb)
  have resp : ∀ b c, (W.ideal (K:=ZMod 2)).ringCon b c → F b = F c := by
    intro b c hbc
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact H (((W.ideal (K:=ZMod 2)).rel_iff b c).mp hbc)
  exact {
    toFun := Quotient.lift F resp
    map_zero' := map_zero F
    map_one' := map_one F
    map_mul' := by rintro ⟨b⟩ ⟨c⟩; exact map_mul F b c
    map_add' := by rintro ⟨b⟩ ⟨c⟩; exact map_add F b c }

theorem descend_word (w : List (Codec.Raw h)) :
    descend hh S d kill ((Codec.algebraTable (by omega) S d).word (FreeMonoid.ofList w)) =
      value (letter (table hh S d kill)) w := by
  let a := letter (table hh S d kill)
  change MonoidAlgebra.lift (ZMod 2) (FreeMonoid (Codec.Raw h)) (Base (table hh S d kill))
    (FreeMonoid.lift a) (WordAlgebra.monomial (FreeMonoid.ofList w)) = _
  rw [WordAlgebra.monomial,MonoidAlgebra.lift_single,one_smul,FreeMonoid.lift_apply]
  rfl

variable {D : ℕ} {hD : 2 ≤ D} (B : SourceMachine.MachineHierarchy D hD)

/-- Matrix nilpotence at any starting height meeting the growth bounds.
The optional extra zero relations are allowed even when the hierarchy
itself has arbitrarily long surviving words. -/
theorem matrixNil (hh : B.threshold ≤ h) (growth : 10*(10000+1)*(10+1) < D)
    (n : ℕ) (kill : Prop := False) :
    MatrixNil n (WordGrading.aug (table (B.threshold_four.trans hh)
      (B.schedule h hh) (10000*(D*h)) kill)) := by
  apply descend_nil _ (descend (B.threshold_four.trans hh) (B.schedule h hh)
    (10000*(D*h)) kill) (B.positiveSpan hh (ZMod 2)) _ n
  · exact B.positive_matrix_nilpotent hh (ZMod 2) growth
  intro w hw
  refine ⟨DirectCancellation.eval (B.letters hh (ZMod 2)) w,
    Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩,?_⟩
  rw [B.eval_letters]
  exact descend_word _ _ _ _ w

end
end ShortGroups.Colored
