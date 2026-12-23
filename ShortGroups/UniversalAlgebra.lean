import ShortGroups.HigmanModel
import ShortGroups.FiniteAlgebras

/-!
The four extra letters in the embedding argument.

The relations aL = c - d, cx = gₓc, dx = d, cBb = dBb = 1 imply
aLwBb = g_w - 1. Thus the group relators tested by the machine hold in
the algebra. The representation on stack coordinates proves the converse.
-/

namespace ShortGroups.Higman.Device
noncomputable section

variable {H X A : Type} [Group H] (S : Device H X A)
local notation "𝕜" => ZMod 2

abbrev Letters (X A : Type) := A ⊕ X ⊕ Fin 4
abbrev Tests := (↥S.rewrites ⊕ ↥S.zeros) ⊕ (X ⊕ X) ⊕ (X ⊕ X) ⊕ Unit ⊕ Unit ⊕ Unit

variable {R : Type} [Ring R]
def tape (g : Letters X A → R) (i : A) := g (.inl i)
def names (g : Letters X A → R) (x : X) := g (.inr (.inl x))
def extra (g : Letters X A → R) (i : Fin 4) := g (.inr (.inr i))

def test (g : Letters X A → R) : S.Tests → R
  | .inl (.inl p) => (p.val.1.map (tape g)).prod - (p.val.2.map (tape g)).prod
  | .inl (.inr p) => (p.val.map (tape g)).prod
  | .inr (.inl (.inl x)) => names g x * names g (S.bar x) - 1
  | .inr (.inl (.inr x)) => names g (S.bar x) * names g x - 1
  | .inr (.inr (.inl (.inl x))) =>
    extra g 2 * tape g (S.letter x) - names g x * extra g 2
  | .inr (.inr (.inl (.inr x))) => extra g 3 * tape g (S.letter x) - extra g 3
  | .inr (.inr (.inr (.inl _))) =>
    extra g 0 * (S.L.map (tape g)).prod - (extra g 2 - extra g 3)
  | .inr (.inr (.inr (.inr (.inl _)))) =>
    extra g 2 * (S.B.map (tape g)).prod * extra g 1 - 1
  | .inr (.inr (.inr (.inr (.inr _)))) =>
    extra g 3 * (S.B.map (tape g)).prod * extra g 1 - 1

def equations : Set (FP.Free (Letters X A)) :=
  Set.range (S.test (FreeAlgebra.ι 𝕜))

theorem finite [Finite X] : S.equations.Finite := by
  letI : Finite ↥S.rewrites := S.frew.to_subtype
  letI : Finite ↥S.zeros := S.fzero.to_subtype
  exact Set.finite_range _

def Laws (g : Letters X A → R) := ∀ i, S.test g i = 0

section Evaluation
variable [Algebra 𝕜 R] (g : Letters X A → R)

theorem substitute (i : S.Tests) :
    FreeAlgebra.lift 𝕜 g (S.test (FreeAlgebra.ι 𝕜) i) = S.test g i := by
  rcases i with (p|p) | (x|x) | (x|x) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    simp [test, names, extra, map_list_prod,List.map_map,Function.comp_def,tape] <;> rfl

theorem laws_iff : S.Laws g ↔ FP.Satisfies g S.equations := by
  constructor
  · intro h _ hmem
    obtain ⟨i,rfl⟩ := hmem
    rw [substitute,h i]
  · intro h i
    rw [← substitute]
    exact h _ ⟨i,rfl⟩

end Evaluation

section Relations

variable {g : Letters X A → R} (h : S.Laws g)
include h

theorem start_zero (w : List X) (hw : S.accept w) :
    (S.L.map (tape g)).prod * tailWord (tape g) S.letter S.B w = 0 := by
  apply S.complete _ _ _ _ _ hw
  · intro u v huv
    exact sub_eq_zero.mp (h (.inl (.inl ⟨(u,v),huv⟩)))
  · intro u hu
    exact h (.inl (.inr ⟨u,hu⟩))

theorem pass (w : List X) :
    extra g 2 * (w.map (tape g ∘ S.letter)).prod =
      (w.map (names g)).prod * extra g 2 ∧
    extra g 3 * (w.map (tape g ∘ S.letter)).prod = extra g 3 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have c : extra g 2 * tape g (S.letter x) = names g x * extra g 2 :=
      sub_eq_zero.mp (h (.inr (.inr (.inl (.inl x)))))
    have d : extra g 3 * tape g (S.letter x) = extra g 3 :=
      sub_eq_zero.mp (h (.inr (.inr (.inl (.inr x)))))
    simp only [List.map_cons, Function.comp_apply, List.prod_cons]
    rw [←mul_assoc,c,mul_assoc,ih.1,←mul_assoc,←mul_assoc (extra g 3),d,ih.2]
    exact ⟨rfl,rfl⟩

theorem word_eq (w : List X) :
    extra g 0 * ((S.L.map (tape g)).prod * tailWord (tape g) S.letter S.B w) * extra g 1 =
      (w.map (names g)).prod - 1 := by
  have a : extra g 0 * (S.L.map (tape g)).prod = extra g 2 - extra g 3 :=
    sub_eq_zero.mp (h (.inr (.inr (.inr (.inl ())))))
  have c : extra g 2 * (S.B.map (tape g)).prod * extra g 1 = 1 :=
    sub_eq_zero.mp (h (.inr (.inr (.inr (.inr (.inl ()))))))
  have d : extra g 3 * (S.B.map (tape g)).prod * extra g 1 = 1 :=
    sub_eq_zero.mp (h (.inr (.inr (.inr (.inr (.inr ()))))))
  obtain ⟨hw,hw'⟩ := S.pass h w
  rw [←mul_assoc,a,tailWord,←mul_assoc,sub_mul,hw,hw',sub_mul,sub_mul,
    mul_assoc (w.map (names g)).prod,mul_assoc (w.map (names g)).prod,c,d,mul_one]

theorem accepts (w : List X) (hw : S.accept w) : (w.map (names g)).prod = 1 := by
  apply sub_eq_zero.mp
  rw [← S.word_eq h w,S.start_zero h w hw,mul_zero,zero_mul]

end Relations

/-- The extra symbols act by a, b, c and d in that order. -/
def model : Letters X A → S.Op :=
  Sum.elim (S.left ∘ S.gen) (Sum.elim (S.translate ∘ S.eval)
    (fun i => if i = 0 then S.record else if i = 1 then S.store else
      if i = 2 then S.emit else S.echo))

theorem model_tape (u : List A) :
    (u.map (tape S.model)).prod = S.left (u.map S.gen).prod := by
  rw [map_list_prod,List.map_map]
  rfl

theorem model_laws : S.Laws S.model := by
  intro i
  rcases i with (p|p) | (x|x) | (x|x) | ⟨⟩ | ⟨⟩ | ⟨⟩
  · rw [test,model_tape,model_tape,S.rew _ _ p.property,sub_self]
  · rw [test,model_tape,S.kill _ p.property,left_zero]
  · change S.translate (S.eval x) * S.translate (S.eval (S.bar x)) - 1 = 0
    rw [←map_mul,S.inv,mul_inv_cancel,map_one,sub_self]
  · change S.translate (S.eval (S.bar x)) * S.translate (S.eval x) - 1 = 0
    rw [←map_mul,S.inv,inv_mul_cancel,map_one,sub_self]
  · apply sub_eq_zero.mpr
    exact S.observe_prefix S.read x (S.eval x) (fun w => by simp [read])
  · apply sub_eq_zero.mpr
    have e := S.observe_prefix (fun _ => 1) x 1 (fun _ => (one_mul _).symm)
    rw [map_one,one_mul] at e
    exact e
  · rw [test,model_tape,sub_eq_zero]
    exact S.record_mark
  · rw [test,model_tape,sub_eq_zero]
    exact S.observe_bottom S.read (by simp [read])
  · rw [test,model_tape,sub_eq_zero]
    exact S.observe_bottom (fun _ => 1) rfl

abbrev Ambient := FP.Quot S.equations
def generators := FP.letters S.equations

theorem laws : S.Laws S.generators :=
  (S.laws_iff _).mpr (FP.letters_satisfy _)

def unit (x : X) : S.Ambientˣ where
  val := names S.generators x
  inv := names S.generators (S.bar x)
  val_inv := sub_eq_zero.mp (S.laws (.inr (.inl (.inl x))))
  inv_val := sub_eq_zero.mp (S.laws (.inr (.inl (.inr x))))

theorem unit_bar (x : X) : S.unit (S.bar x) = (S.unit x)⁻¹ := Units.ext rfl

theorem prod_unit (w : List X) :
    ((w.map S.unit).prod : S.Ambientˣ).val = (w.map (names S.generators)).prod := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,List.prod_cons,Units.val_mul,ih,List.map_cons,List.prod_cons]
    rfl

theorem unit_accept (w : List X) (hw : S.accept w) : (w.map S.unit).prod = 1 := by
  apply Units.ext
  rw [prod_unit,Units.val_one]
  exact S.accepts S.laws _ hw

def rep : S.Ambient →ₐ[𝕜] S.Op := FP.descend ((S.laws_iff _).mp S.model_laws)

theorem rep_unit (x : X) :
    S.rep (names S.generators x) = S.translate (S.eval x) :=
  FP.descend_letter ((S.laws_iff _).mp S.model_laws) (.inr (.inl x))

theorem rep_word (w : List X) :
    S.rep (w.map (names S.generators)).prod = S.translate (w.map S.eval).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,rep_unit,ih]

theorem unit_sound (w : List X) (hw : (w.map S.unit).prod = 1) :
    (w.map S.eval).prod = 1 := by
  apply S.faithful
  rw [← S.rep_word,← prod_unit,hw,Units.val_one,map_one,map_one]

/-- Recognition of defining relations suffices for a faithful realization
of the group by units of a finitely presented associative algebra. -/
theorem realize [Fintype X] [Fintype A] :
    ∃ (V : Type) (_ : Fintype V) (r : Set (FreeAlgebra 𝕜 V)),
      r.Finite ∧ ∃ g : X → ((TwoSidedIdeal.span r).ringCon.Quotient)ˣ,
        (∀ x, g (S.bar x) = (g x)⁻¹) ∧
        (∀ w, S.accept w → (w.map g).prod = 1) ∧
        (∀ w : List X, (w.map g).prod = 1 → (w.map S.eval).prod = 1) :=
  ⟨Letters X A,inferInstance,S.equations,S.finite,S.unit,S.unit_bar,S.unit_accept,S.unit_sound⟩


end
end ShortGroups.Higman.Device
