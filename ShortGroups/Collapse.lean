import ShortGroups.Shift
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic

/-!
One normal relation in a fixed Steinberg group. The input is an arbitrary
unital associative algebra B over the two-element field. Two free letters
b,c give a commuting family x₀₁(1 + buc). Factoring out the member at u
kills the whole group if u = 0 and preserves the same copy of Bˣ otherwise.
-/

namespace ShortGroups.Steinberg.Collapse

open Shift

local notation "𝕜" => ZMod 2

section Sandwich

variable (B : Type*) [Ring B] [Algebra 𝕜 B]

/-- Index the regular representations by finite lists of linear functionals.
This leaves room to store each scalar coordinate at a separate address. -/
abbrev V := List (Module.Dual 𝕜 B) → B

def regular : B →ₐ[𝕜] Module.End 𝕜 (V B) where
  toFun a :=
    { toFun := fun v i => a * v i
      map_add' := by intro v w; funext i; exact mul_add a _ _
      map_smul' := by intro r v; funext i; exact mul_smul_comm _ _ _ }
  map_one' := by ext v i; exact one_mul _
  map_zero' := by ext v i; exact zero_mul _
  map_add' := by intro a d; ext v i; exact add_mul a d _
  map_mul' := by intro a d; ext v i; exact mul_assoc a d _
  commutes' := by intro r; ext v i; exact Algebra.smul_def r (v i) |>.symm

theorem regular_injective : Function.Injective (regular B) := by
  intro a d h
  have e : a * 1 = d * 1 :=
    congrArg (fun f : Module.End 𝕜 (V B) => f (fun _ => 1) []) h
  rwa [mul_one, mul_one] at e

/-- Write each scalar as a multiple of 1 in its own copy of B. -/
def store : Module.End 𝕜 (V B) where
  toFun v
    | [] => 0
    | φ :: i => φ (v i) • (1:B)
  map_add' v w := by
    funext l
    cases l with
    | nil => exact (zero_add _).symm
    | cons φ i => exact (congrArg (· • (1:B)) (φ.map_add (v i) (w i))).trans (add_smul _ _ _)
  map_smul' r v := by
    funext l
    cases l with
    | nil => exact (smul_zero r).symm
    | cons φ i => exact (congrArg (· • (1:B)) (φ.map_smul r (v i))).trans (mul_smul _ _ _)

variable {B}

private theorem stored {u : B} (v : V B) (φ : Module.Dual 𝕜 B) (l : List (Module.Dual 𝕜 B)) :
    (regular B u * store B) v (φ :: l) = φ (v l) • u := by
  change u * (φ (v l) • (1:B)) = _
  rw [mul_smul_comm, mul_one]

/-- Nonzero u makes the composition of storage with the action of u injective. -/
theorem stored_injective {u : B} (hu : u ≠ 0) :
    Function.Injective (regular B u * store B : Module.End 𝕜 (V B)) := by
  intro v w eq
  funext l
  apply Module.eval_apply_injective 𝕜
  apply LinearMap.ext
  intro φ
  have e := congrFun eq (φ :: l)
  rw [stored, stored] at e
  have h : (φ (v l) - φ (w l)) • u = 0 := by rw [sub_smul, e, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hu)

/-- The inverse on the image extends to a linear operator on the whole space. -/
theorem sandwich {u : B} (hu : u ≠ 0) :
    ∃ b c : Module.End 𝕜 (V B), b * regular B u * c = 1 := by
  obtain ⟨b, hb⟩ := LinearMap.exists_leftInverse_of_injective
    (regular B u * store B : Module.End 𝕜 (V B))
    (LinearMap.ker_eq_bot.mpr (stored_injective hu))
  exact ⟨b,store B,(mul_assoc _ _ _).trans hb⟩

end Sandwich

section FreeLetters

variable (B : Type*) [Ring B] [Algebra 𝕜 B]

private abbrev F := FreeAlgebra 𝕜 (B ⊕ Bool)
private def gen (a : B) : F B := FreeAlgebra.ι 𝕜 (Sum.inl a)

/-- Only the old algebra operations are identified. The letters indexed by
Bool remain free, including with respect to the old generators. -/
inductive Rel : F B → F B → Prop
  | zero : Rel (gen B 0) 0
  | one : Rel (gen B 1) 1
  | add (a d : B) : Rel (gen B (a+d)) (gen B a+gen B d)
  | mul (a d : B) : Rel (gen B (a*d)) (gen B a*gen B d)
  | scalar (r : 𝕜) : Rel (gen B (algebraMap 𝕜 B r)) (algebraMap 𝕜 (F B) r)

/-- B with two freely adjoined noncommuting letters. -/
abbrev E := RingQuot (Rel B)

def includeB : B →ₐ[𝕜] E B where
  toFun a := RingQuot.mkAlgHom 𝕜 (Rel B) (gen B a)
  map_zero' := (RingQuot.mkAlgHom_rel 𝕜 (Rel.zero (B := B))).trans (map_zero _)
  map_one' := (RingQuot.mkAlgHom_rel 𝕜 (Rel.one (B := B))).trans (map_one _)
  map_add' a d := (RingQuot.mkAlgHom_rel 𝕜 (Rel.add (B := B) a d)).trans (map_add _ _ _)
  map_mul' a d := (RingQuot.mkAlgHom_rel 𝕜 (Rel.mul (B := B) a d)).trans (map_mul _ _ _)
  commutes' r := (RingQuot.mkAlgHom_rel 𝕜 (Rel.scalar (B := B) r)).trans (AlgHom.commutes _ _)

def letter (i : Bool) : E B :=
  RingQuot.mkAlgHom 𝕜 (Rel B) (FreeAlgebra.ι 𝕜 (Sum.inr i))

variable {B} {A : Type*} [Ring A] [Algebra 𝕜 A]

private def raw (f : B →ₐ[𝕜] A) (b c : A) : F B →ₐ[𝕜] A :=
  FreeAlgebra.lift 𝕜 (Sum.elim f (fun i => if i then c else b))

private theorem respects (f : B →ₐ[𝕜] A) (b c : A) {x y : F B} (h : Rel B x y) :
    raw f b c x = raw f b c y := by
  cases h <;> simp only [raw, gen, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
    map_zero, map_one, map_add, map_mul, AlgHom.commutes]

/-- Existence in the universal property of the two free letters. -/
def specialize (f : B →ₐ[𝕜] A) (b c : A) : E B →ₐ[𝕜] A :=
  RingQuot.liftAlgHom 𝕜 ⟨raw f b c, fun _ _ h => respects f b c h⟩

theorem specialize_include (f : B →ₐ[𝕜] A) (b c : A) (a : B) :
    specialize f b c (includeB B a) = f a := by
  change specialize f b c (RingQuot.mkAlgHom 𝕜 (Rel B) (gen B a)) = _
  rw [specialize, RingQuot.liftAlgHom_mkAlgHom_apply, raw, gen, FreeAlgebra.lift_ι_apply]
  rfl

theorem specialize_letter (f : B →ₐ[𝕜] A) (b c : A) (i : Bool) :
    specialize f b c (letter B i) = if i then c else b := by
  rw [specialize, letter, RingQuot.liftAlgHom_mkAlgHom_apply, raw, FreeAlgebra.lift_ι_apply]
  rfl

/-- Uniqueness in the same universal property. -/
theorem specialize_ext {f g : E B →ₐ[𝕜] A} (h : ∀ a, f (includeB B a) = g (includeB B a))
    (l : ∀ i, f (letter B i) = g (letter B i)) : f = g := by
  apply RingQuot.ringQuot_ext' 𝕜
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | inl a => exact h a
  | inr i => exact l i

theorem include_injective : Function.Injective (includeB B) :=
  Function.LeftInverse.injective (g := specialize (AlgHom.id 𝕜 B) 0 0)
    (specialize_include (AlgHom.id 𝕜 B) 0 0)

def parameter (u : B) : E B := 1 + letter B false * includeB B u * letter B true

theorem parameter_ne_zero [Nontrivial B] (u : B) : parameter u ≠ 0 := by
  intro h
  have e := congrArg (specialize (AlgHom.id 𝕜 B) 0 0) h
  simp [parameter, specialize_letter] at e

theorem parameter_zero : parameter (0:B) = 1 := by
  simp [parameter]

end FreeLetters

section OneRelation

variable {B : Type*} [Ring B] [Algebra 𝕜 B]

/-- Adjoin the equation b u c = 1 to the algebra presentation. -/
def Equation (u : B) (x y : E B) : Prop :=
  x = letter B false * includeB B u * letter B true ∧ y = 1

abbrev Target (u : B) := RingQuot (Equation u)

def specialQuotient (u : B) : E B →ₐ[𝕜] Target u := RingQuot.mkAlgHom 𝕜 (Equation u)

theorem reduce_parameter (u : B) : specialQuotient u (parameter u) = 0 := by
  have ht : specialQuotient u (letter B false * includeB B u * letter B true) = specialQuotient u 1 :=
    RingQuot.mkAlgHom_rel 𝕜 (s := Equation u) ⟨rfl,rfl⟩
  rw [parameter, map_add, ht, map_one]
  exact neg_eq_iff_add_eq_zero.mp (neg_two (1:Target u))

/-- The original algebra survives when u is nonzero. -/
theorem preserve_algebra {u : B} (hu : u ≠ 0) :
    Function.Injective ((specialQuotient u).comp (includeB B)) := by
  obtain ⟨b,c,h⟩ := sandwich hu
  let f := specialize (regular B) b c
  have respectsEq : ∀ ⦃x y : E B⦄, Equation u x y → f x = f y := by
    rintro x y ⟨rfl,rfl⟩
    simp only [f, map_mul, specialize_letter, specialize_include,
      Bool.false_eq_true, if_false, if_true, h, map_one]
  let lift := RingQuot.liftAlgHom 𝕜 ⟨f,respectsEq⟩
  intro a d eq
  have e := congrArg lift eq
  simp only [AlgHom.comp_apply, specialQuotient, lift, RingQuot.liftAlgHom_mkAlgHom_apply,
    f, specialize_include] at e
  exact regular_injective B e

end OneRelation

section NormalGeneration

variable {T G : Type*} [Ring T] [Group G]

def firstRoot : Root 5 := ⟨0,1,by decide⟩

private theorem kill_row (f : Family 5 T G) (h : f.x firstRoot 1 = 1)
    (j : Fin 5) (hj : 0 ≠ j) : f.x ⟨0,j,hj⟩ 1 = 1 := by
  by_cases e : 1 = j
  · subst j; exact h
  have step := f.bracket 0 1 j (by decide) e hj 1 1
  unfold firstRoot at h
  rw [h, one_mul] at step
  simpa [commutatorElement_def] using step.symm

private theorem kill_outside (f : Family 5 T G) (h : f.x firstRoot 1 = 1)
    (i j : Fin 5) (ij : i ≠ j) (hj : 0 ≠ j) (a : T) : f.x ⟨i,j,ij⟩ a = 1 := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨k,hk,hkj⟩ := Family.spare (n := 5) (by decide) 0 j
    rw [← one_mul a, ← f.bracket 0 k j hk hkj ij, kill_row f h]
    simp [commutatorElement_def]
  rw [← mul_one a, ← f.bracket i 0 j hi hj ij, kill_row f h]
  simp [commutatorElement_def]

theorem kill_all (f : Family 5 T G) (h : f.x firstRoot 1 = 1)
    (p : Root 5) (a : T) : f.x p a = 1 := by
  obtain ⟨i,j,hij⟩ := p
  by_cases hj : 0 = j
  · subst j
    obtain ⟨k,hik,hk⟩ := Family.spare (n := 5) (by decide) i 0
    rw [← mul_one a, ← f.bracket i k 0 hik hk hij, kill_outside f h i k hik hk.symm]
    simp [commutatorElement_def]
  exact kill_outside f h i j hij hj a

/-- The single root x₀₁(1) normally generates the whole Steinberg group. -/
theorem normally_generates (φ : St 5 T →* G)
    (h : φ ((roots 5 T).x firstRoot 1) = 1) : φ = 1 := by
  apply hom_ext
  exact fun p a => kill_all ((roots 5 T).map φ) h p a

end NormalGeneration

section Quotient

variable (B : Type*) [Ring B] [Algebra 𝕜 B]

/-- The same ambient group for every choice of u. -/
abbrev Gamma := S 𝕜 (E B)

variable {B}

def r (u : B) : Gamma B := (roots 5 (Extension 𝕜 (E B))).x firstRoot (coeff 𝕜 (E B) (parameter u))

theorem pairwise_commute (u v : B) : Commute (r u) (r v) :=
  (roots 5 _).commute firstRoot firstRoot firstRoot.ne.symm firstRoot.ne _ _

theorem square (u : B) : r u * r u = 1 := by
  have h (a : Extension 𝕜 (E B)) : a+a=0 := neg_eq_iff_add_eq_zero.mp (neg_two _)
  rw [r, ← Family.add, h, Family.at_zero]

theorem nonidentity [Nontrivial B] (u : B) : r u ≠ 1 := by
  intro h
  have e := root_injective firstRoot
    (h.trans ((roots 5 (Extension 𝕜 (E B))).at_zero firstRoot).symm)
  exact parameter_ne_zero u (coeff_injective 𝕜 (E B) (e.trans (map_zero _).symm))

def N (u : B) : Subgroup (Gamma B) := Subgroup.normalClosure {r u}

instance normal (u : B) : (N u).Normal := by unfold N; infer_instance

abbrev Result (u : B) := Gamma B ⧸ N u

def impose (u : B) : Gamma B →* Result u := QuotientGroup.mk' (N u)

theorem impose_kills (u : B) : impose u (r u) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))

/-- The zero parameter case collapses the entire group. -/
theorem collapse : Subsingleton (Result (0 : B)) := by
  have eq : impose (0 : B) = 1 := by
    apply normally_generates
    simpa only [r, parameter_zero, map_one] using impose_kills (0 : B)
  have every (x : Result (0 : B)) : x = 1 := by
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (N (0 : B)) x
    change impose (0 : B) g = x at hg
    rw [← hg, eq]
    rfl
  exact ⟨fun x y => (every x).trans (every y).symm⟩

/-- A fixed copy of the unit group, independent of the imposed parameter. -/
def copy (B : Type*) [Ring B] [Algebra 𝕜 B] : Bˣ →* Gamma B :=
  (embed 𝕜 (E B)).comp (Units.map (includeB B).toMonoidHom)

theorem copy_injective : Function.Injective (copy B) := by
  intro g h eq
  have e := embed_injective 𝕜 (E B) eq
  exact Units.ext (include_injective (congrArg Units.val e))

theorem induced_kills (u : B) :
    Shift.induced (k := 𝕜) (E := E B) (F := Target u) (specialQuotient u) (r u) = 1 := by
  rw [r, induced_root, extend_coeff, reduce_parameter, map_zero, Family.at_zero]

/-- The map to the shift group of the algebra with b u c = 1
factors through the one-relator group quotient. -/
def witness (u : B) : Result u →* S 𝕜 (Target u) :=
  QuotientGroup.lift (N u) (Shift.induced (specialQuotient u))
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (induced_kills u)))

theorem witness_copy (u : B) (g : Bˣ) :
    witness u (impose u (copy B g)) = embed 𝕜 (Target u)
      (Units.map ((specialQuotient u).comp (includeB B)).toMonoidHom g) := by
  rw [witness, impose, QuotientGroup.mk'_apply, QuotientGroup.lift_mk',
    copy, MonoidHom.comp_apply, natural]
  rfl

/-- For nonzero u, the quotient is injective on the original copy of Bˣ. -/
theorem survives {u : B} (hu : u ≠ 0) :
    Function.Injective ((impose u).comp (copy B)) := by
  intro g h eq
  have e := congrArg (witness u) eq
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, witness_copy, witness_copy] at e
  have e' := embed_injective 𝕜 (Target u) e
  exact Units.ext (preserve_algebra hu (congrArg Units.val e'))

/-- The nonzero case leaves a nontrivial quotient even if Bˣ is trivial. -/
theorem first_survives {u : B} (hu : u ≠ 0) : impose u (r 0) ≠ 1 := by
  intro h
  have e := congrArg (witness u) h
  rw [map_one, witness, impose, QuotientGroup.mk'_apply, QuotientGroup.lift_mk',
    r, induced_root, extend_coeff, parameter_zero, map_one] at e
  have e' := root_injective firstRoot
    (e.trans ((roots 5 (Extension 𝕜 (Target u))).at_zero firstRoot).symm)
  have he : (1 : Target u) = 0 :=
    coeff_injective 𝕜 (Target u) (e'.trans (map_zero _).symm)
  have hz : (1:B) = 0 := preserve_algebra hu (by rw [map_one, map_zero, he])
  exact hu (by rw [← mul_one u, hz, mul_zero])

theorem collapse_iff (u : B) : Subsingleton (Result u) ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact first_survives hu (h.elim _ _)
  · rintro rfl
    exact collapse

/-- In particular, any group embedded once into Bˣ survives simultaneously
in the quotients by all members of the family with nonzero parameter. -/
theorem survives_subgroup {G : Type*} [Group G] (i : G →* Bˣ) (hi : Function.Injective i)
    {u : B} (hu : u ≠ 0) :
    Function.Injective ((impose u).comp ((copy B).comp i)) :=
  (survives hu).comp hi

end Quotient

section TensorFactors

open scoped TensorProduct

variable (D A : Type*) [Ring D] [Ring A] [Algebra 𝕜 D] [Algebra 𝕜 A]

/-- The paper places its test words in the first factor and the group
to be preserved in the second. -/
def left : D →ₐ[𝕜] D ⊗[𝕜] A := Algebra.TensorProduct.includeLeft

def right : A →ₐ[𝕜] D ⊗[𝕜] A := Algebra.TensorProduct.includeRight

theorem left_injective [Nontrivial A] : Function.Injective (left D A) :=
  Algebra.TensorProduct.includeLeft_injective (algebraMap 𝕜 A).injective

theorem right_injective [Nontrivial D] : Function.Injective (right D A) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap 𝕜 D).injective

/-- This copy of Aˣ is fixed before the choice of a word in D. -/
def rightCopy : Aˣ →* Gamma (D ⊗[𝕜] A) :=
  (copy _).comp (Units.map (right D A).toMonoidHom)

theorem tensor_collapse_iff [Nontrivial A] (u : D) :
    Subsingleton (Result (left D A u)) ↔ u = 0 := by
  rw [collapse_iff, ← map_zero (left D A), (left_injective D A).eq_iff]

theorem tensor_survives [Nontrivial A] {u : D} (hu : u ≠ 0) :
    Function.Injective ((impose (left D A u)).comp (rightCopy D A)) := by
  haveI : Nontrivial D := ⟨u,0,hu⟩
  have h : left D A u ≠ 0 := fun e => hu (left_injective D A (e.trans (map_zero _).symm))
  exact survives_subgroup (Units.map (right D A).toMonoidHom)
    (Units.map_injective (right_injective D A)) h

end TensorFactors

end ShortGroups.Steinberg.Collapse
