import ShortGroups.OrderProblem

/-!
The word problem for a fixed finite presentation. Each of finitely many
group elements can be replaced once and for all by a word on the displayed
generators. Only the resulting substitution has to be effective.
-/

namespace ShortGroups.WordProblem

variable {n : ℕ} {p : SyntaxAt n}

abbrev Word (p : SyntaxAt n) := List (Fin p.1.val × Bool)

def value (p : SyntaxAt n) (w : Word p) : groupOf p :=
  PresentedGroup.mk (Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))) (FreeGroup.mk w)

theorem onto (p : SyntaxAt n) : Function.Surjective (value p) := by
  intro x
  obtain ⟨z,hz⟩ := PresentedGroup.mk_surjective
    (Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))) x
  exact ⟨z.toWord, by rw [value,FreeGroup.mk_toWord]; exact hz⟩

theorem value_append (u v : Word p) : value p (u ++ v) = value p u * value p v := by
  rw [value, ← FreeGroup.mul_mk, map_mul]
  rfl

theorem value_inverse (w : Word p) : value p (FreeGroup.invRev w) = (value p w)⁻¹ := by
  rw [value, ← FreeGroup.inv_mk, map_inv]
  rfl

def Printed (f : List Bool → groupOf p) : Prop :=
  ∃ w : List Bool → Word p, Primrec w ∧ ∀ q, value p (w q) = f q

namespace Printed

variable {f g : List Bool → groupOf p}

theorem constant (x : groupOf p) : Printed (fun _ => x) := by
  obtain ⟨w, hw⟩ := onto p x
  exact ⟨_, Primrec.const w, fun _ => hw⟩

theorem mul (hf : Printed f) (hg : Printed g) : Printed (fun q => f q * g q) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, Primrec.list_append.comp hu hv, fun q => by rw [value_append, eu, ev]⟩

theorem inv (hf : Printed f) : Printed (fun q => (f q)⁻¹) := by
  obtain ⟨w, hw, ew⟩ := hf
  have inv_pr : Primrec (fun l : Word p => FreeGroup.invRev l) := by
    open Primrec in
    exact list_reverse.comp (list_map Primrec.id
      ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))))
  exact ⟨_, inv_pr.comp hw, fun q => by rw [value_inverse, ew]⟩

theorem bracket (hf : Printed f) (hg : Printed g) : Printed (fun q => ⁅f q, g q⁆) := by
  simp only [commutatorElement_def]
  exact ((hf.mul hg).mul hf.inv).mul hg.inv

theorem substitute {A : Type} [Finite A] [Primcodable A] (a : A → groupOf p)
    {w : List Bool → List A} (hw : Primrec w) :
    Printed (fun q => ((w q).map a).prod) := by
  choose replace hr using fun z => onto p (a z)
  have print : Primrec (fun q => (w q).flatMap replace) :=
    Primrec.list_flatMap (g := fun _ => replace) hw
      ((Primrec.dom_finite replace).comp Primrec.snd)
  refine ⟨_,print,fun q => ?_⟩
  change value p ((w q).flatMap replace) = ((w q).map a).prod
  induction w q with
  | nil => rfl
  | cons z l ih => rw [List.flatMap_cons, value_append, hr, ih, List.map_cons, List.prod_cons]

/-- A primitive-recursive many-one reduction, evaluated on the actual
alphabet of the finite presentation. -/
theorem reduction (hf : Printed f) (test : ∀ q, f q = 1 ↔ Interpreter.U q ≠ none) :
    ∃ r : Nat.Partrec.Code → Word p, Primrec r ∧
      ∀ c, value p (r c) = 1 ↔ (c.eval 0).Dom := by
  obtain ⟨w, hw, ew⟩ := hf
  refine ⟨_, hw.comp OrderProblem.tag_pr, fun c => ?_⟩
  rw [ew, test, Option.ne_none_iff_exists', OrderProblem.halts]

theorem undecidable (hf : Printed f) (test : ∀ q, f q = 1 ↔ Interpreter.U q ≠ none) :
    ¬ComputablePred (fun w : Word p => value p w = 1) := by
  obtain ⟨r, hr, er⟩ := hf.reduction test
  intro h
  obtain ⟨b, hb, eb⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hb.comp hr.to_comp, funext fun c => ?_⟩
  rw [← er c]
  exact congrFun eb _

end Printed

/-- Change from the convenient alphabet in the construction to the generators
of the given presentation. No effective description of the isomorphism is needed. -/
theorem of_commutator {D A : Type} [Group D] [Finite A] [Primcodable A]
    (e : Nonempty (D ≃* groupOf p)) (a : A → D) {w : List Bool → List A}
    (hw : Primrec w) (b c : D)
    (test : ∀ q, ⁅⁅b, ((w q).map a).prod⁆, c⁆ = 1 ↔ Interpreter.U q ≠ none) :
    ¬ComputablePred (fun l : Word p => value p l = 1) := by
  obtain ⟨φ⟩ := e
  have middle := Printed.substitute (φ ∘ a) hw
  apply (((Printed.constant (φ b)).bracket middle).bracket (Printed.constant (φ c))).undecidable
  intro q
  rw [← test, ← φ.map_eq_one_iff]
  simp only [commutatorElement_def, map_mul, map_inv, map_list_prod, List.map_map]

/-- Omit the final x₁₀(1) from the order witness. This leaves x₀₁ of the
entire product, with no second transvection. -/
def word (H : ℕ) (q : List Bool) : OrderProblem.Word :=
  (OrderProblem.pair (OrderProblem.signs H q)).1

theorem word_pr (H : ℕ) : Primrec (word H) := by
  open Primrec in
  refine (list_reverse.comp (list_tail.comp (list_reverse.comp
    (OrderProblem.spell_pr.comp (OrderProblem.signs_pr H))))).of_eq ?_
  intro q
  simp [OrderProblem.spell, OrderProblem.atom, word]

open Steinberg

variable {R : Type} [Ring R]

theorem eval_word (H : ℕ) (s : Input.Sign → R) (q : List Bool) :
    OrderProblem.eval (OrderProblem.generator s) (word H q) =
      (roots 5 R).x PowerWitness.upper ((OrderProblem.signs H q).map s).prod :=
  (OrderProblem.eval_pair s _).1

/-- Two root commutators sandwich the product between the markers.
Injectivity on root (2,3) turns vanishing into the group word problem. -/
theorem of_roots (e : Nonempty (St 5 R ≃* groupOf p)) (H : ℕ)
    (s : Input.Sign → R) (LQ Rm : R)
    (test : ∀ q : List Bool, LQ * ((OrderProblem.signs H q).map s).prod * Rm = 0 ↔
      Interpreter.U q ≠ none) :
    ¬ComputablePred (fun w : Word p => value p w = 1) := by
  apply of_commutator e (OrderProblem.readName (OrderProblem.generator s)) (word_pr H)
    ((roots 5 R).x ⟨2,0,by decide⟩ LQ) ((roots 5 R).x ⟨1,3,by decide⟩ Rm)
  intro q
  rw [← OrderProblem.eval, eval_word, PowerWitness.upper,
    root_commutator (n := 5) 2 0 1 (by decide) (by decide) (by decide),
    root_commutator (n := 5) 2 1 3 (by decide) (by decide) (by decide),
    ← (roots 5 R).at_zero ⟨2,3,by decide⟩, (root_injective _).eq_iff]
  exact test q

end ShortGroups.WordProblem
