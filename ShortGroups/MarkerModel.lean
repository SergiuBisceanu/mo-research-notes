import ShortGroups.Markers
import ShortGroups.FixedVector

/-!
The marker algebra has a representation separating the word for every
non-nilpotent packet. Put the same two-row representation at each vertex
of the reader tree. The top letters act on coefficients, the bottom
letters concatenate a free word, and the four control letters act as
in the path model.
-/

namespace ShortGroups.Markers

noncomputable section

open Reader PowerWitness

local notation "𝕜" => ZMod 2

variable {A L : Type} [Fintype A] [DecidableEq L] (T : Transfer.Table A) (σ : A → L)

section Realization

variable {D : Type} [Ring D]

/-- Realize a reader with the given X operators by actual images of the
letters in the presentation. -/
theorem realize (f : Rows A (Base T) →+* D) (d : Data L D)
    (link : ∀ l, f (PowerWitness.choose (letter T) σ l) = d.X l) (laws : Laws d) :
    ∃ g : Alphabet A L → D, Valid T σ g ∧ track σ g = d := by
  let top : Base T →+* D := f.comp MonoidAlgebra.singleOneRingHom
  let bot : A → D := fun a => f (MonoidAlgebra.single (FreeMonoid.of a) 1)
  let ctrl : Fin 4 → D := fun i =>
    if i = 0 then d.left else if i = 1 then d.right else if i = 2 then d.P else d.Q
  let g : Alphabet A L → D :=
    Sum.elim (Sum.elim (top ∘ letter T) bot) (Sum.elim ctrl d.s)
  have terms (l : L) : (track σ g).X l = d.X l := by
    rw [← link l, PowerWitness.choose, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (if σ a = l then top (letter T a) * bot a else 0) = _
    by_cases h : σ a = l
    · simp only [if_pos h, top, bot, RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply,
        ← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    · simp only [if_neg h, MonoidAlgebra.single_zero, map_zero]
  have same : track σ g = d := by
    have e : (track σ g).X = d.X := funext terms
    change Data.mk (track σ g).X d.s d.left d.right d.P d.Q = d
    rw [e]
  refine ⟨g, ⟨?_,?_,same.symm ▸ laws⟩,same⟩
  · have rules : Span.Rules T (letter T) := Span.Presentation.rules T unrestricted
    change Span.Rules T (top ∘ letter T)
    constructor
    · intro u v h
      simpa only [map_list_prod, List.map_map] using congrArg top (rules.replace h)
    · intro u h
      simpa only [map_list_prod, List.map_map, map_zero] using congrArg top (rules.zero h)
  · intro a b
    change bot a * top (letter T b) = top (letter T b) * bot a
    simp only [bot, top, RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply,
      ← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]

end Realization

section Diagonal

variable {V : Type} [AddCommGroup V] [Module 𝕜 V]

private def constant (L : Type) : End 𝕜 V →+* End 𝕜 (Space L V) where
  toFun x := diag fun _ => x
  map_zero' := by ext v u; rfl
  map_one' := by ext v u; rfl
  map_add' x y := by ext v u; rfl
  map_mul' x y := by ext v u; rfl

theorem path_model (w : List L) (ρ : Rows A (Base T) →ₐ[𝕜] End 𝕜 V) (q : End 𝕜 V)
    (hq : q ≠ 0) (fix : ρ (PowerWitness.packet (letter T) σ w) * q = q) :
    ∃ g : Alphabet A L → End 𝕜 (Space L V), Valid T σ g ∧ run (track σ g) w ≠ 0 := by
  let Y : L → End 𝕜 V := ρ ∘ PowerWitness.choose (letter T) σ
  have fixed : (w.map Y).prod * q = q := by
    simpa only [PowerWitness.packet, map_list_prod, List.map_map, Y] using fix
  obtain ⟨g,hg,e⟩ := realize T σ ((constant L).comp ρ.toRingHom)
    (path Y q w) (fun _ => rfl) (path_laws fixed)
  exact ⟨g,hg,by rw [e]; exact path_ne Y hq w⟩

end Diagonal

/-- A nonzero value of the marked word in some representation. -/
theorem nonzero_model (w : List L) (hw : 0 < w.length)
    (live : ¬ IsNilpotent (PowerWitness.packet (letter T) σ w)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V)
      (g : Alphabet A L → Module.End 𝕜 (Space L V)),
      Valid T σ g ∧ Reader.run (track σ g) w ≠ 0 := by
  obtain ⟨V,v,m,ρ,q,nz,fix⟩ := FixedVector.packet_representation (letter T) σ hw live
  exact ⟨V,v,m,path_model T σ w ρ q nz fix⟩

end

end ShortGroups.Markers
