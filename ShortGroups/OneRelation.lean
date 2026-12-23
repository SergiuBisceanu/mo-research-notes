import ShortGroups.NovikovBoone
import ShortGroups.Collapse

/-!
One relation in a fixed group. The marker algebra supplies the test and
the second tensor factor supplies the unit group to be preserved. Only
the signed word for the involution depends on the program.
-/

namespace ShortGroups.OneRelation

noncomputable section

open Steinberg Steinberg.Collapse
open scoped TensorProduct

local notation "𝕜" => ZMod 2
local notation "T₀" => (universalRules.levels.T 0)
local notation "σ₀" => (fun a => universalRules.levels.view 0 a 0)
local instance : Fintype (universalRules.levels.cell 0) := universalRules.levels.finite 0

abbrev D := Markers.RingOf T₀ σ₀

def marker (p : List Bool) : D :=
  Markers.u T₀ σ₀ (OrderProblem.signs universalRules.levels.H p)

theorem marker_iff (p : List Bool) : marker p = 0 ↔ Interpreter.U p ≠ none :=
  Markers.marker_iff p

theorem halting_undecidable : ¬ComputablePred (fun p => Interpreter.U p ≠ none) := by
  intro h
  obtain ⟨b, hb, eb⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hb.comp OrderProblem.tag_pr.to_comp, funext fun c => ?_⟩
  rw [← OrderProblem.halts c, ← Option.ne_none_iff_exists']
  exact congrFun eb _

theorem nontrivial_D : Nontrivial D := by
  by_contra h
  haveI : Subsingleton D := not_nontrivial_iff_subsingleton.mp h
  apply halting_undecidable
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, Computable.const true, funext fun p => propext ?_⟩
  exact iff_of_true ((marker_iff p).mp (Subsingleton.elim _ _)) rfl

variable (A : Type*) [Ring A] [Algebra 𝕜 A]

abbrev B := D ⊗[𝕜] A
abbrev Ambient := Gamma (B A)
def relation (p : List Bool) : Ambient A := r (left D A (marker p))
abbrev Quotient (p : List Bool) := Result (left D A (marker p))

theorem commute (p q : List Bool) : Commute (relation A p) (relation A q) :=
  pairwise_commute _ _

theorem involution (p : List Bool) : relation A p ^ 2 = 1 := by
  rw [pow_two]
  exact square _

theorem copy_injective : Function.Injective (rightCopy D A) := by
  haveI := nontrivial_D
  intro g h e
  apply Units.ext
  apply right_injective D A
  exact congrArg Units.val (Collapse.copy_injective (B := B A) e)

section Outcomes

variable [Nontrivial A]

theorem nonidentity (p : List Bool) : relation A p ≠ 1 := by
  haveI := nontrivial_D
  haveI : Nontrivial (B A) := (left_injective D A).nontrivial
  exact Collapse.nonidentity _

theorem order_two (p : List Bool) : orderOf (relation A p) = 2 :=
  orderOf_eq_prime (involution A p) (nonidentity A p)

theorem collapse_iff (p : List Bool) :
    Subsingleton (Quotient A p) ↔ Interpreter.U p ≠ none :=
  (tensor_collapse_iff D A _).trans (marker_iff p)

theorem normal_iff (p : List Bool) :
    Subgroup.normalClosure {relation A p} = ⊤ ↔ Interpreter.U p ≠ none := by
  rw [← collapse_iff A p]
  refine ⟨fun h => ?_,QuotientGroup.subgroup_eq_top_of_subsingleton _⟩
  change Subsingleton (Ambient A ⧸ Subgroup.normalClosure {relation A p})
  rw [h]
  exact QuotientGroup.subsingleton_quotient_top

/-- The same map of Aˣ works in every noncollapsing quotient. -/
theorem survives {p : List Bool} (h : Interpreter.U p = none) :
    Function.Injective ((impose (left D A (marker p))).comp (rightCopy D A)) :=
  tensor_survives D A (fun e => (marker_iff p).mp e h)

theorem undecidable :
    ¬ComputablePred (fun p => Subsingleton (Quotient A p)) :=
  fun h => halting_undecidable (h.of_eq (collapse_iff A))

end Outcomes

section Words

open OrderProblem

/-- An extra name for x₀₁(1), in addition to the nine names used to
write a product with prescribed left and right factors. -/
abbrev Letter := Option Name
abbrev Signed := List (Letter × Bool)

theorem letter_count : Fintype.card Letter = 10 := by
  simp [Letter]

def liftLetter (z : Name × Bool) : Letter × Bool := (some z.1,z.2)

def word (p : List Bool) : Signed :=
  (none,true) :: (bracket (atom none) (WordProblem.word universalRules.levels.H p)).map liftLetter

theorem word_pr : Primrec word := by
  open Primrec in
  have inv : Primrec OrderProblem.inverse :=
    list_map (g := fun _ => OrderProblem.flip) list_reverse
      ((dom_finite OrderProblem.flip).comp snd)
  have w := WordProblem.word_pr universalRules.levels.H
  have b : Primrec (fun p => bracket (atom none) (WordProblem.word universalRules.levels.H p)) :=
    list_append.comp (list_append.comp (list_append.comp (const (atom none)) w)
      (const (OrderProblem.inverse (atom none)))) (inv.comp w)
  exact list_cons.comp (const (none,true)) (list_map (g := fun _ => liftLetter) b
    ((dom_finite liftLetter).comp snd))

variable {R : Type*} [Ring R]

/-- Starting with the right factor instead of 1 accumulates s(w)R.
The first row of the recursion is now row 2. A last commutator
with x₀₂(L) then gives x₀₁(Ls(w)R). -/
def weighted (L M : R) (s : Input.Sign → R) : Name → St 5 R
  | none => (roots 5 R).x ⟨0,2,by decide⟩ L
  | some (false,none) => (roots 5 R).x OrderProblem.row M
  | some (true,none) => (roots 5 R).x firstRoot M
  | some (false,some z) => (roots 5 R).x ⟨2,0,by decide⟩ (s z)
  | some (true,some z) => (roots 5 R).x ⟨0,2,by decide⟩ (s z)

def name (L M : R) (s : Input.Sign → R) : Letter → St 5 R
  | none => (roots 5 R).x firstRoot 1
  | some a => weighted L M s a

def read {X G : Type*} [Group G] (g : X → G) (w : List (X × Bool)) : G :=
  (w.map fun z => if z.2 then g z.1 else (g z.1)⁻¹).prod

private theorem read_bracket {G : Type*} [Group G] (g : Name → G) (a : Name)
    (w : OrderProblem.Word) : read g (bracket (atom a) w) = ⁅g a, read g w⁆ := by
  let f := fun z : Name × Bool => if z.2 then g z.1 else (g z.1)⁻¹
  have inv (z : Name × Bool) : f (OrderProblem.flip z) = (f z)⁻¹ := by
    rcases z with ⟨_,_|_⟩ <;> simp [f,OrderProblem.flip]
  have pos : f (a,true) = g a := rfl
  change (List.map f _).prod = ⁅g a, (w.map f).prod⁆
  simp [bracket, atom, OrderProblem.inverse, List.prod_inv_reverse, Function.comp_def,
    inv, pos, commutatorElement_def, mul_assoc]

private theorem weighted_pair (L M : R) (s : Input.Sign → R) (l : List Input.Sign) :
    read (weighted L M s) (OrderProblem.pair l).1 =
      (roots 5 R).x OrderProblem.row ((l.map s).prod * M) ∧
    read (weighted L M s) (OrderProblem.pair l).2 =
      (roots 5 R).x firstRoot ((l.map s).prod * M) := by
  induction l with
  | nil => simp [OrderProblem.pair, OrderProblem.start, atom, read, weighted]
  | cons z l ih =>
    rw [show OrderProblem.pair (z :: l) = step z (OrderProblem.pair l) from rfl]
    simp only [step, read_bracket, weighted, ih.1, ih.2, List.map_cons, List.prod_cons, mul_assoc]
    exact ⟨root_commutator (n := 5) (R := R) 2 0 1 (by decide) (by decide) (by decide) _ _,
      root_commutator (n := 5) (R := R) 0 2 1 (by decide) (by decide) (by decide) _ _⟩

theorem read_word (L M : R) (s : Input.Sign → R) (p : List Bool) :
    read (name L M s) (word p) = (roots 5 R).x firstRoot
      (1 + L * ((OrderProblem.signs universalRules.levels.H p).map s).prod * M) := by
  have e (w : OrderProblem.Word) :
      read (name L M s) ((none,true) :: w.map liftLetter) =
      (roots 5 R).x firstRoot 1 * read (weighted L M s) w := by
    simp [read, liftLetter, Function.comp_def, name]
  rw [word, e, read_bracket, WordProblem.word, (weighted_pair L M s _).1, weighted,
    OrderProblem.row, root_commutator (n := 5) 0 2 1 (by decide) (by decide) (by decide),
    Family.add, ← mul_assoc]
  rfl

end Words

private def coeff := Shift.coeff 𝕜 (E (B A))

private def channel : D →ₐ[𝕜] Shift.Extension 𝕜 (E (B A)) :=
  (coeff A).comp ((includeB (B A)).comp (left D A))

/-- Absorb the free letters into the fixed end markers. -/
def alphabet : Letter → Ambient A :=
  let d := Markers.reader T₀ σ₀
  name (coeff A (letter (B A) false) * channel A (d.left * d.Q))
    (channel A d.right * coeff A (letter (B A) true)) (channel A ∘ d.s)

private theorem map_word {X Y Z : Type*} [Ring X] [Ring Y] [Ring Z]
    [Algebra 𝕜 X] [Algebra 𝕜 Y] [Algebra 𝕜 Z]
    (g : X →ₐ[𝕜] Y) (f : Y →ₐ[𝕜] Z) (b c : Y) (L M : X) (s : Input.Sign → X)
    (p : List Bool) :
    read (name (f b * f (g L)) (f (g M) * f c) ((f.comp g) ∘ s)) (word p) =
      (roots 5 Z).x firstRoot (f (1 + b * g
        (L * ((OrderProblem.signs universalRules.levels.H p).map s).prod * M) * c)) := by
  rw [read_word]
  simp only [map_add, map_one, map_mul, map_list_prod, List.map_map,
    Function.comp_def, AlgHom.comp_apply, mul_assoc]

theorem read_relation (p : List Bool) :
    read (alphabet A) (word p) = relation A p := by
  let d := Markers.reader T₀ σ₀
  exact map_word ((includeB (B A)).comp (left D A)) (coeff A)
    (letter (B A) false) (letter (B A) true) (d.left * d.Q) d.right d.s p

/-- The input to this problem is a signed word on ten fixed names. -/
def TrivialAfter (w : Signed) : Prop :=
  Subsingleton (Ambient A ⧸ Subgroup.normalClosure {read (alphabet A) w})

theorem reduction [Nontrivial A] (p : List Bool) :
    TrivialAfter A (word p) ↔ Interpreter.U p ≠ none := by
  rw [TrivialAfter,read_relation]
  exact collapse_iff A p

/-- Even a decision procedure required to be correct only on the indicated
family of commuting involutions would decide halting. -/
theorem undecidable_on_family [Nontrivial A] {C : Signed → Prop}
    (correct : ∀ p, C (word p) ↔ TrivialAfter A (word p)) : ¬ComputablePred C := by
  intro h
  obtain ⟨b, hb, eb⟩ := ComputablePred.computable_iff.mp h
  apply halting_undecidable
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hb.comp word_pr.to_comp, funext fun p => ?_⟩
  rw [← reduction A p, ← correct p]
  exact congrFun eb _

theorem words_undecidable [Nontrivial A] : ¬ComputablePred (TrivialAfter A) :=
  undecidable_on_family A (fun _ => Iff.rfl)

theorem normal_undecidable [Nontrivial A] :
    ¬ComputablePred (fun w : Signed => Subgroup.normalClosure {read (alphabet A) w} = ⊤) := by
  apply undecidable_on_family A
  intro p
  rw [read_relation, normal_iff, reduction]

end

end ShortGroups.OneRelation
