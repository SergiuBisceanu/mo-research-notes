import ShortGroups.WordGrowth
import ShortGroups.Relocation
import ShortGroups.Kazhdan

/-!
The degree quotients, grading and separating linear functionals of a
word algebra give the cyclic transfers. The finite presentations and
the finite-index argument are independent of nilpotence.
-/
namespace ShortGroups.WordGrading
noncomputable section
open Transfer PowerWitness Steinberg Steinberg.Congruence Steinberg.Congruence.Offsets
open OddPhases OAI.SourceBurnside.Kernel
open GroupApproximation
variable {A : Type} (T : Table A)
universe v

theorem finite_relations [Finite A] : (Span.Presentation.relations T unrestricted).Finite := by
  let W := {w : List A // w.length ≤ 2}
  letI : Finite W := (List.finite_length_le A 2).to_subtype
  let f (w : W) := (w.val.map (Span.Presentation.letterVar 0)).prod
  let i : (W × W) ⊕ W ⊕ A → Span.Presentation.Free A 0 :=
    Sum.elim (fun p => f p.1 - f p.2)
      (Sum.elim f (fun a =>
        Span.mask (Span.Presentation.bitVar A 0) unrestricted a * Span.Presentation.letterVar 0 a -
          Span.Presentation.letterVar 0 a))
  apply (Set.finite_range i).subset
  rintro _ ⟨x,y,h,rfl⟩
  cases h with
  | replace h => exact ⟨.inl (⟨_,(T.size h).2.1⟩,⟨_,(T.size (T.reverse h)).2.1⟩),rfl⟩
  | zero h => exact ⟨.inr (.inl ⟨_,(T.zero_size h).2⟩), by simp [i,f]⟩
  | sign a => exact ⟨.inr (.inr a),rfl⟩
  | _ => omega

theorem fp [Finite A] : FP (Base T) := by
  letI := Fintype.ofFinite A
  exact FP.of_relations (finite_relations T)

theorem kazhdan [Finite A] :
    HasKazhdanPropertyT.{0,v} (change 12 (aug T)).ker := by
  letI : Finite (St 12 (ZMod 2)) := finite_ring (by decide)
  exact Kazhdan.congruence (fp T) _

def HasPhases : Prop :=
  ∀ N, ∃ L, N < L ∧ Odd L ∧ Nonempty (OddPhases.Phases (rulebook T) L)

theorem bounded_phases (h : Bounded T) : HasPhases T := by
  obtain ⟨d,h⟩ := h
  intro N
  let t : Literal (fromTable T) (2*N+1) :=
    ⟨d+1,by omega,fun _ => 0,fun p w r live long => by
      have := h w ((fromTable T).factor p w r live)
      omega⟩
  exact ⟨2*N+1,by omega,⟨N,rfl⟩,⟨stabilize _ t⟩⟩

theorem tests : Cut.Tests T (letter T) :=
  Cut.tests_of_action _ (extend (Span.Words.rules T)) (extend_letter _)

theorem odd (h : HasPhases T) :
    OddComparison 12 (aug T) (degreeMap T) (cut T) := by
  letI := Span.Presentation.characteristic (base_preserves T)
  exact oddComparison (by decide) (Span.Presentation.rules T unrestricted) (tests T)
    _ (degree_word T) _ (truncates T) h _

theorem units (nil : MatrixNil 1 (aug T)) (b : Base T) (hb : aug T b = 1) : IsUnit b := by
  let X : Mat 1 (Base T) := Matrix.diagonal (fun _ => b - 1)
  have he : ∀ i j, aug T (X i j) = 0 := by
    intro i j
    rw [Subsingleton.elim j i]
    simp [X,hb]
  obtain ⟨n,hn⟩ := nil X he
  have hn' : IsNilpotent (b - 1) := by
    refine ⟨n,?_⟩
    have H := congrArg (fun z : Mat 1 (Base T) => z 0 0) hn
    simpa [X,Matrix.diagonal_pow] using H
  simpa using hn'.isUnit_add_one

theorem stable_of_pad {R : Type} [Ring R]
    (step : ∀ n : ℕ, 12 ≤ n → Function.Injective (padSteinberg (n := n) (R := R))) :
    Function.Injective (stable (R := R) (n := 12)) := by
  apply stable_injective_iff.mpr
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    intro x y he
    have hi : enlarge (R := R) (le_refl 12) = MonoidHom.id _ := by
      apply OAI.SourceBurnside.Steinberg.hom_ext
      intro p b
      rw [enlarge,OAI.SourceBurnside.Steinberg.coordinateMap_x]
      rfl
    rw [hi] at he
    exact he
  | succ m hm ih =>
    intro x y h
    apply ih
    apply step m hm
    exact (pad_standard hm x).trans (h.trans (pad_standard hm y).symm)

def system [Finite A] (phases : HasPhases T)
    (nil : MatrixNil 12 (aug T))
    (inj : Function.Injective (stable (R := Base T) (n := 12))) :
    Truncations.System where
  R := Base T
  char := Span.Presentation.characteristic (base_preserves T)
  f := aug T
  Q := Trunc T
  π := cut T
  sep := separated T
  nil := nil
  G := Tails (Base T)
  laws := (grading T).transfers _ (by decide) inj (odd T phases)

end
end ShortGroups.WordGrading
