import ShortGroups.PowerWitness

/-!
The order problem for a fixed alphabet. A program is printed as a word,
without any operations on the quotient ring. The same word works for
the Steinberg generators and for their images acting on columns.
-/

namespace ShortGroups.OrderProblem

open Nat.Partrec (Code)
open Input (Sign)
open Steinberg PowerWitness

section Print

open Primrec

private theorem replicate_pr (b : Bool) : Primrec (fun n => List.replicate n b) := by
  refine (list_map (g := fun _ _ => b) list_range (const b)).of_eq ?_
  intro n
  rw [List.map_const', List.length_range]

theorem tag_pr : Primrec Interpreter.tag :=
  list_append.comp ((replicate_pr true).comp Primrec.encode) (const [false])

def size (p : List Bool) := 2 ^ (p.length + 4)

private theorem size_pr : Primrec size :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) (nat_add.comp list_length (const 4))

/-- The factor on the bottom tape is the residue of 1 − 2^H.
Reduce 2^H before subtracting so the natural subtraction is exact. -/
def address (H : ℕ) (p : List Bool) (i : ℕ) :=
  ((1 + size p - 2^H % size p) * i) % size p

theorem address_eq (H : ℕ) (p : List Bool) (i : ℕ) :
    address H p i = ((1 - 2^H : ZMod (2 ^ (p.length + 4))) * i).val := by
  have lt := Nat.mod_lt (2 ^ H) (show 0 < size p from by unfold size; positivity)
  letI : NeZero (size p) := ⟨by unfold size; positivity⟩
  have e : (↑(2 ^ H % size p) : ZMod (size p)) = (2 : ZMod (size p)) ^ H := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat]
  unfold address
  rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_one, ZMod.natCast_self, add_zero, e]

private theorem address_pr (H : ℕ) : Primrec₂ (address H) := by
  have n : Primrec (fun a : List Bool × ℕ => size a.1) := size_pr.comp fst
  exact nat_mod.comp (nat_mul.comp (nat_sub.comp (nat_add.comp (const 1) n)
    (nat_mod.comp (const (2^H)) n)) snd) n

def signAt (H : ℕ) (p : List Bool) (i : ℕ) : Sign :=
  let j := address H p i
  if j = 0 then none else some ((Input.pad p (p.length + 4))[j-1]?.getD false)

private theorem signAt_pr (H : ℕ) : Primrec₂ (signAt H) := by
  have pad : Primrec (fun p : List Bool => Input.pad p (p.length + 4)) :=
    list_append.comp (list_append.comp .id (const [true])) ((replicate_pr false).comp
      (nat_sub.comp size_pr (nat_add.comp list_length (const 2))))
  have j := (address_pr H).comp fst snd
  exact Primrec.ite (Primrec.eq.comp j (const 0)) (const none) (option_some.comp
    (option_getD.comp (list_getElem?.comp (pad.comp fst) (nat_sub.comp j (const 1)))
      (const false)))

def signs (H : ℕ) (p : List Bool) : List Sign :=
  (List.range (size p)).map (signAt H p)

theorem signs_pr (H : ℕ) : Primrec (signs H) :=
  list_map (list_range.comp size_pr) (signAt_pr H)

theorem signs_eq {H : ℕ} (hH : 4 ≤ H) (p : List Bool) :
    signs H p = period (Sampling.encode hH (Input.packet p (p.length + 4))) := by
  unfold signs period size
  apply List.map_congr_left
  intro i _
  simp only [signAt, address_eq, ZMod.val_eq_zero, Sampling.encode_formula, Input.packet]

end Print

/-- The extra name is x₁₀(1). Each of the two rows has a unit name and
one name for each of the three packet signs. -/
abbrev Name := Option (Bool × Option Sign)
abbrev Word := List (Name × Bool)

theorem name_count : Fintype.card Name = 9 := by simp [Name, Sign]

def atom (a : Name) : Word := [(a,true)]
def flip (z : Name × Bool) := (z.1, !z.2)
def inverse (u : Word) : Word := u.reverse.map flip
def bracket (u v : Word) : Word := u ++ v ++ inverse u ++ inverse v

section Evaluate

variable {G K : Type} [Group G] [Group K] (g : Name → G)

def readName (z : Name × Bool) := if z.2 then g z.1 else (g z.1)⁻¹
def eval (u : Word) := (u.map (readName g)).prod

theorem eval_atom (a : Name) : eval g (atom a) = g a := by
  simp [eval, atom, readName]

theorem eval_append (u v : Word) : eval g (u ++ v) = eval g u * eval g v := by
  simp [eval]

theorem eval_inverse (u : Word) : eval g (inverse u) = (eval g u)⁻¹ := by
  have e (z : Name × Bool) : readName g (flip z) = (readName g z)⁻¹ := by
    rcases z with ⟨a,_|_⟩ <;> simp [readName, flip]
  simp [eval, inverse, List.prod_inv_reverse, Function.comp_def, e]

theorem eval_bracket (u v : Word) : eval g (bracket u v) = ⁅eval g u, eval g v⁆ := by
  simp only [bracket, eval_append, eval_inverse, commutatorElement_def]

theorem eval_map (f : G →* K) (u : Word) : eval (f ∘ g) u = f (eval g u) := by
  have e : readName (f ∘ g) = f ∘ readName g := by
    funext z
    simp [readName, apply_ite f]
  rw [eval, eval, map_list_prod, List.map_map, e]

end Evaluate

def start : Word × Word := (atom (some (false,none)), atom (some (true,none)))

def step (s : Sign) (v : Word × Word) : Word × Word :=
  (bracket (atom (some (false,some s))) v.2, bracket (atom (some (true,some s))) v.1)

def pair (l : List Sign) := l.foldr step start
def spell (l : List Sign) : Word := (pair l).1 ++ atom none

section Recursion

open Primrec

private theorem inverse_pr : Primrec inverse :=
  list_map (g := fun _ => flip) list_reverse ((dom_finite flip).comp snd)

private theorem bracket_pr : Primrec₂ bracket :=
  list_append.comp (list_append.comp (list_append.comp fst snd) (inverse_pr.comp fst))
    (inverse_pr.comp snd)

private theorem step_pr : Primrec₂ step := by
  have a (b : Bool) : Primrec (fun s : Sign => atom (some (b,some s))) := dom_finite _
  exact (bracket_pr.comp ((a false).comp fst) (snd.comp snd)).pair
    (bracket_pr.comp ((a true).comp fst) (fst.comp snd))

theorem spell_pr : Primrec spell := by
  have h : Primrec pair :=
    list_foldr (h := fun _ x => step x.1 x.2) Primrec.id (const start)
      (step_pr.comp (fst.comp snd) (snd.comp snd))
  exact list_append.comp (fst.comp h) (const (atom none))

end Recursion

noncomputable section

section Roots

variable {R : Type} [Ring R] (X : Sign → R)

def row : Root 5 := ⟨2,1,by decide⟩

def generator : Name → St 5 R
  | none => (roots 5 R).x PowerWitness.lower 1
  | some (false,none) => (roots 5 R).x PowerWitness.upper 1
  | some (true,none) => (roots 5 R).x row 1
  | some (false,some s) => (roots 5 R).x ⟨0,2,by decide⟩ (X s)
  | some (true,some s) => (roots 5 R).x ⟨2,0,by decide⟩ (X s)

/-- With two rows available, multiplication by the next letter is
a single root commutator on either row. -/
theorem eval_pair (l : List Sign) :
    eval (generator X) (pair l).1 = (roots 5 R).x PowerWitness.upper (l.map X).prod ∧
    eval (generator X) (pair l).2 = (roots 5 R).x row (l.map X).prod := by
  induction l with
  | nil => simp [pair, start, eval_atom, generator]
  | cons s l ih =>
    rw [show pair (s :: l) = step s (pair l) from rfl]
    simp only [step, eval_bracket, eval_atom, generator, ih.1, ih.2, List.map_cons,
      List.prod_cons]
    exact ⟨root_commutator (n := 5) (R := R) 0 2 1 (by decide) (by decide) (by decide) _ _,
      root_commutator (n := 5) (R := R) 2 0 1 (by decide) (by decide) (by decide) _ _⟩

theorem eval_spell (l : List Sign) :
    eval (generator X) (spell l) = element (l.map X).prod := by
  rw [spell, eval_append, (eval_pair X l).1, eval_atom]
  rfl

end Roots

abbrev FixedRing := Algebra universalRules.levels

def symbols : Sign → FixedRing :=
  letI := universalRules.levels.finite 0
  choose (letter (universalRules.levels.T 0)) (fun a => universalRules.levels.view 0 a 0)

def steinberg := generator symbols
def matrices := (action 5 FixedRing).lift ∘ steinberg

def word (c : Code) := spell (signs universalRules.levels.H (Interpreter.tag c))

theorem word_pr : Primrec word :=
  spell_pr.comp ((signs_pr universalRules.levels.H).comp tag_pr)

theorem eval_word (c : Code) :
    eval steinberg (word c) = element (witness (Interpreter.tag c)) := by
  rw [word, steinberg, eval_spell, signs_eq universalRules.levels.height]
  rfl

theorem matrix_word (c : Code) :
    eval matrices (word c) = matrix (witness (Interpreter.tag c)) := by
  rw [matrices, eval_map, eval_word]
  rfl

theorem halts (c : Code) : (∃ t, Interpreter.U (Interpreter.tag c) = some t) ↔
    (c.eval 0).Dom := by
  have h := Interpreter.halts (Interpreter.tag c ++ [])
  rw [Interpreter.program_tag, Interpreter.data_tag, List.append_nil] at h
  exact h

theorem order_iff (c : Code) :
    IsOfFinOrder (eval steinberg (word c)) ↔ (c.eval 0).Dom := by
  rw [eval_word, (witness_order _).1, halts]

theorem matrix_order_iff (c : Code) :
    IsOfFinOrder (eval matrices (word c)) ↔ (c.eval 0).Dom := by
  rw [matrix_word, (witness_order _).2, halts]

private theorem undecidable {p : Word → Prop} (e : ∀ c, p (word c) ↔ (c.eval 0).Dom) :
    ¬ComputablePred p := by
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hf.comp word_pr.to_comp, funext fun c => propext ?_⟩
  rw [← e, he]

theorem undecidable_steinberg :
    ¬ComputablePred (fun w : Word => IsOfFinOrder (eval steinberg w)) :=
  undecidable order_iff

theorem undecidable_matrix :
    ¬ComputablePred (fun w : Word => IsOfFinOrder (eval matrices w)) :=
  undecidable matrix_order_iff

section Subgroups

variable {G : Type} [Group G] (g : Name → G)

abbrev generated := Subgroup.closure (Set.range g)

def inside (a : Name) : generated g :=
  ⟨g a, Subgroup.subset_closure ⟨a,rfl⟩⟩

theorem fg : Group.FG (generated g) := Group.closure_finite_fg _

theorem eval_inside (w : Word) :
    (generated g).subtype (eval (inside g) w) = eval g w :=
  (eval_map (inside g) (generated g).subtype w).symm

/-- The signed words exhaust the group under consideration. -/
theorem onto : Function.Surjective (eval (inside g)) := by
  intro x
  have rep : ∃ w, eval g w = x.val := by
    refine Subgroup.closure_induction (p := fun y _ => ∃ w, eval g w = y)
      ?_ ⟨[],rfl⟩ ?_ ?_ x.property
    · rintro _ ⟨a,rfl⟩
      exact ⟨atom a,eval_atom _ _⟩
    · rintro _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨u ++ v,eval_append _ _ _⟩
    · rintro _ _ ⟨u,rfl⟩
      exact ⟨inverse u,eval_inverse _ _⟩
  obtain ⟨w, hw⟩ := rep
  exact ⟨w, Subtype.ext ((eval_inside g w).trans hw)⟩

theorem inside_iff (w : Word) :
    IsOfFinOrder (eval (inside g) w) ↔ IsOfFinOrder (eval g w) := by
  rw [← eval_inside g, (generated g).subtype_injective.isOfFinOrder_iff]

theorem undecidable_steinberg_subgroup :
    ¬ComputablePred (fun w : Word => IsOfFinOrder (eval (inside steinberg) w)) :=
  fun h => undecidable_steinberg (h.of_eq (inside_iff steinberg))

theorem undecidable_matrix_subgroup :
    ¬ComputablePred (fun w : Word => IsOfFinOrder (eval (inside matrices) w)) :=
  fun h => undecidable_matrix (h.of_eq (inside_iff matrices))

/-- Any generating alphabet (including the inverses) gives the same
obstruction. Only finitely many replacement words must be chosen. -/
theorem change_alphabet {A : Type} [Primcodable A] (a : A → G)
    (covers : ∀ x, ∃ l : List A, (l.map a).prod = x)
    (hard : ¬ComputablePred (fun w : Word => IsOfFinOrder (eval g w))) :
    ¬ComputablePred (fun l : List A => IsOfFinOrder (l.map a).prod) := by
  choose replace hr using fun z => covers (readName g z)
  have print : Primrec (fun w : Word => w.flatMap replace) :=
    Primrec.list_flatMap (g := fun _ => replace) Primrec.id
      ((Primrec.dom_finite replace).comp Primrec.snd)
  have value (w : Word) : ((w.flatMap replace).map a).prod = eval g w := by
    induction w with
    | nil => rfl
    | cons z w ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, hr, ih]
      rfl
  intro h
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp h
  apply hard
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, hf.comp print.to_comp, funext fun w => ?_⟩
  rw [← value w]
  exact congrFun he _

end Subgroups

end
end ShortGroups.OrderProblem
