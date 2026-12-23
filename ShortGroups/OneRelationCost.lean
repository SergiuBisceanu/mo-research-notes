import ShortGroups.Higman
import ShortGroups.Dictionary
import ShortGroups.Data

/-!
For the qualitative reduction one may use any sufficiently long period.
Here we choose a power of two within a constant factor of the input length,
so the dictionary bound applies to the actual program length.
-/

namespace ShortGroups.OneRelation.Short
noncomputable section

open Steinberg Steinberg.Collapse PowerWitness
open Input (Sign)
local notation "𝕜" => ZMod 2
local notation "T₀" => (universalRules.levels.T 0)
local notation "σ₀" => (fun a => universalRules.levels.view 0 a 0)
local instance : Fintype (universalRules.levels.cell 0) := universalRules.levels.finite 0

def width (p : List Bool) := Nat.log 2 (p.length + 2) + 4

section Print

open Primrec

private theorem replicate_pr (b : Bool) : Primrec (fun n => List.replicate n b) := by
  refine (list_map (g := fun _ _ => b) list_range (const b)).of_eq ?_
  intro n
  rw [List.map_const', List.length_range]

def size (p : List Bool) := 2 ^ (width p)

private theorem size_pr : Primrec size :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) (nat_add.comp
    (Search.Raw.log_pr.comp (nat_add.comp list_length (const 2))) (const 4))

/-- The factor on the bottom tape is the residue of 1 − 2^H.
Reduce 2^H before subtracting so the natural subtraction is exact. -/
def address (H : ℕ) (p : List Bool) (i : ℕ) :=
  ((1 + size p - 2^H % size p) * i) % size p

theorem address_eq (H : ℕ) (p : List Bool) (i : ℕ) :
    address H p i = ((1 - 2^H : ZMod (2 ^ (width p))) * i).val := by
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
  if j = 0 then none else some ((Input.pad p (width p))[j-1]?.getD false)

private theorem signAt_pr (H : ℕ) : Primrec₂ (signAt H) := by
  have pad : Primrec (fun p : List Bool => Input.pad p (width p)) :=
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
    signs H p = period (Sampling.encode hH (Input.packet p (width p))) := by
  unfold signs period size
  apply List.map_congr_left
  intro i _
  simp only [signAt, address_eq, ZMod.val_eq_zero, Sampling.encode_formula, Input.packet]


end Print

theorem short (H : ℕ) {m : ℕ} (hm : 2 ≤ m) {p : List Bool} (fit : p.length ≤ m) :
    (signs H p).length ≤ 32*m := by
  rw [signs,List.length_map,List.length_range,size,width,pow_add]
  have h := Nat.pow_log_le_self 2 (show p.length+2 ≠ 0 by omega)
  omega

def tag (p : List Bool) : D :=
  Markers.u T₀ σ₀ (signs universalRules.levels.H p)

theorem tag_iff (p : List Bool) : tag p = 0 ↔ Interpreter.U p ≠ none := by
  have fit : p.length+2 ≤ 2^(width p) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  rw [tag,signs_eq universalRules.levels.height,Markers.zero_iff _ _ _ (by rw [period_length]; positivity)]
  change IsNilpotent (program universalRules.levels p (width p)) ↔ _
  have h : universalRules.M p = none ↔ Interpreter.U p = none :=
    Raw.Standard.Wiring.exists_rules.choose_spec p
  rw [program_nilpotent universalRules.implements fit (by unfold width; omega),ne_eq,←h]
  cases universalRules.M p <;> simp

variable (A : Type) [Ring A] [Algebra 𝕜 A]

def invol (p : List Bool) : Ambient A := r (left D A (tag p))
abbrev Target (p : List Bool) := Result (left D A (tag p))

theorem commute (p q : List Bool) : Commute (invol A p) (invol A q) :=
  pairwise_commute _ _

section
variable [Nontrivial A]

theorem order_two (p : List Bool) : orderOf (invol A p) = 2 := by
  haveI := nontrivial_D
  haveI : Nontrivial (B A) := (left_injective D A).nontrivial
  exact orderOf_eq_prime (by rw [pow_two]; exact square _) (Collapse.nonidentity _)

theorem collapses (p : List Bool) :
    Subsingleton (Target A p) ↔ Interpreter.U p ≠ none :=
  (tensor_collapse_iff D A _).trans (tag_iff p)

theorem survives {p : List Bool} (h : Interpreter.U p = none) :
    Function.Injective ((impose (left D A (tag p))).comp (rightCopy D A)) :=
  tensor_survives D A (fun e => (tag_iff p).mp e h)

end

private def L :=
  let d := Markers.reader T₀ σ₀
  let f := Shift.coeff 𝕜 (E (B A))
  f (letter (B A) false) * f (includeB (B A) (left D A (d.left*d.Q)))

private def M :=
  let d := Markers.reader T₀ σ₀
  let f := Shift.coeff 𝕜 (E (B A))
  f (includeB (B A) (left D A d.right)) * f (letter (B A) true)

private def s (i : Sign) :=
  Shift.coeff 𝕜 (E (B A)) (includeB (B A) (left D A ((Markers.reader T₀ σ₀).s i)))

private theorem map_entry {X Y Z : Type} [Ring X] [Ring Y] [Ring Z]
    [Algebra 𝕜 X] [Algebra 𝕜 Y] [Algebra 𝕜 Z]
    (g : X →ₐ[𝕜] Y) (f : Y →ₐ[𝕜] Z) (b c : Y) (L M : X) (s : Sign → X)
    (w : List Sign) :
    (roots 5 Z).x firstRoot (f (1 + b * g (L * (w.map s).prod * M) * c)) =
    (roots 5 Z).x firstRoot
      (1 + (f b * f (g L)) * (w.map (fun i => f (g (s i)))).prod * (f (g M) * f c)) := by
  simp only [map_add,map_one,map_mul,map_list_prod,List.map_map,Function.comp_def,mul_assoc]

theorem entry (p : List Bool) : invol A p =
    (roots 5 _).x firstRoot (1 + L A * ((signs universalRules.levels.H p).map (s A)).prod * M A) := by
  let d := Markers.reader T₀ σ₀
  exact map_entry ((includeB (B A)).comp (left D A)) (Shift.coeff 𝕜 (E (B A)))
    (letter (B A) false) (letter (B A) true) (d.left*d.Q) d.right d.s
    (signs universalRules.levels.H p)

/-- Every quotient in the family, including the infinite ones, has a
presentation of the stated length. No decision about halting is needed. -/
theorem bound (h : FP A) :
    ∃ C : ℕ, ∀ {m}, 2 ≤ m → ∀ p : List Bool, p.length ≤ m →
      ∃ b, b * Nat.log 2 m ≤ C*m ∧ ∃ q : SyntaxAt b, cost q ≤ b ∧
        Nonempty (Target A p ≃* groupOf q) := by
  obtain ⟨_,_,_,⟨e⟩⟩ := h.ambient
  obtain ⟨C,hC⟩ := Dictionary.root e (roots 5 _) firstRoot (L A) (M A) (s A) 32
  refine ⟨C,?_⟩
  intro m hm p hp
  have hh := hC hm _ (short universalRules.levels.H hm hp)
  rw [← entry] at hh
  exact hh

open WordProblem

private theorem commutators {R : Type} [Ring R] (L M x : R) :
    let F := (roots 5 R).x
    F firstRoot (1 + L * x * M) = F firstRoot 1 *
      ⁅⁅F ⟨0,2,by decide⟩ 1,
        ⁅⁅F ⟨2,0,by decide⟩ L,F PowerWitness.upper x⁆,F ⟨1,3,by decide⟩ M⁆⁆,
        F ⟨3,1,by decide⟩ 1⁆ := by
  dsimp only [PowerWitness.upper,firstRoot]
  rw [root_commutator (n:=5) 2 0 1 (by decide) (by decide) (by decide),
    root_commutator (n:=5) 2 1 3 (by decide) (by decide) (by decide),
    root_commutator (n:=5) 0 2 3 (by decide) (by decide) (by decide),
    root_commutator (n:=5) 0 3 1 (by decide) (by decide) (by decide),
    one_mul, mul_one, Family.add]

private theorem print_root {n : ℕ} {p : SyntaxAt n} {R : Type} [Ring R]
    (e : St 5 R ≃* groupOf p) (L M : R) (s : Sign → R) (H : ℕ) :
    Printed (fun q => e ((roots 5 R).x firstRoot
      (1 + L * ((signs H q).map s).prod * M))) := by
  let w := fun q => (OrderProblem.pair (signs H q)).1
  have hw : Primrec w := by
    open Primrec in
    refine (list_reverse.comp (list_tail.comp (list_reverse.comp
      (OrderProblem.spell_pr.comp (signs_pr H))))).of_eq ?_
    intro q
    simp [OrderProblem.spell,OrderProblem.atom,w]
  have base : Printed (fun q => e ((roots 5 R).x PowerWitness.upper
      ((signs H q).map s).prod)) := by
    have eq (q) : e ((roots 5 R).x PowerWitness.upper ((signs H q).map s).prod) =
        ((w q).map (e ∘ OrderProblem.readName (OrderProblem.generator s))).prod := by
      rw [← (OrderProblem.eval_pair s (signs H q)).1,OrderProblem.eval,map_list_prod,List.map_map]
    exact (funext eq).symm ▸ Printed.substitute _ hw
  simp only [commutators,map_mul,map_commutatorElement]
  exact (Printed.constant _).mul (((Printed.constant _).bracket
    (((Printed.constant _).bracket base).bracket (Printed.constant _))).bracket (Printed.constant _))

/-- The extra relation is still primitive recursive over the original
presentation, before introducing the abbreviations used in the bound. -/
theorem print {n : ℕ} {p : SyntaxAt n} (e : Ambient A ≃* groupOf p) :
    Printed (fun q => e (invol A q)) := by
  simp only [entry]
  exact print_root e (L A) (M A) (s A) universalRules.levels.H

open Higman
universe v

private theorem eq_quotient {n : ℕ} {p : SyntaxAt n} (e : Ambient A ≃* groupOf p)
    (q : List Bool) :
    ∃ d : Target A q ≃* (groupOf p ⧸ Subgroup.normalClosure {e (invol A q)}),
      ∀ x, d (impose (left D A (tag q)) x) =
        QuotientGroup.mk' (Subgroup.normalClosure {e (invol A q)}) (e x) := by
  have hn := Subgroup.map_normalClosure {invol A q} e.toMonoidHom e.surjective
  rw [Set.image_singleton] at hn
  exact ⟨QuotientGroup.congr _ _ e hn,fun _ => rfl⟩

private theorem normal [Nontrivial A] {n : ℕ} {p : SyntaxAt n} (e : Ambient A ≃* groupOf p)
    (q : List Bool) :
    Subgroup.normalClosure {e (invol A q)} = ⊤ ↔ Interpreter.U q ≠ none := by
  obtain ⟨d,_⟩ := eq_quotient A e q
  rw [← collapses A q]
  let N := Subgroup.normalClosure {e (invol A q)}
  have iff : Subsingleton (groupOf p ⧸ N) ↔ Subsingleton (Target A q) :=
    ⟨fun _ => d.injective.subsingleton,fun _ => d.symm.injective.subsingleton⟩
  rw [← iff]
  refine ⟨fun h => ?_,QuotientGroup.subgroup_eq_top_of_subsingleton _⟩
  unfold N
  rw [h]
  exact QuotientGroup.subsingleton_quotient_top

set_option maxHeartbeats 600000 in
/-- A single family of commuting involutions with the embedding,
computability and length assertions simultaneously. In the last clause
q is the input and b bounds the total relator length of the quotient. -/
theorem one_relation_short :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧ commutator (groupOf p) = ⊤ ∧
      GroupApproximation.HasKazhdanPropertyT.{0,v} (groupOf p) ∧
      ¬ComputablePred (fun w : Word p => Subgroup.normalClosure {value p w} = ⊤) ∧
      ∃ w : List Bool → Word p, Primrec w ∧
        (∀ q, orderOf (value p (w q)) = 2) ∧
        (∀ q t, Commute (value p (w q)) (value p (w t))) ∧
        (∀ q, Subgroup.normalClosure {value p (w q)} = ⊤ ↔ Interpreter.U q ≠ none) ∧
        (∀ (H : Type) [Group H], Recursive H →
          ∃ j : H →* groupOf p, Function.Injective j ∧
            ∀ q, Interpreter.U q = none →
              Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {value p (w q)})).comp j)) ∧
        ∃ C : ℕ, ∀ {m}, 2 ≤ m → ∀ q : List Bool, q.length ≤ m →
          ∃ b, b * Nat.log 2 m ≤ C*m ∧ ∃ t : SyntaxAt b, cost t ≤ b ∧
            Nonempty ((groupOf p ⧸ Subgroup.normalClosure {value p (w q)}) ≃* groupOf t) := by
  obtain ⟨A,_,_,_,ha,univ⟩ := universal_algebra
  obtain ⟨n,p,hp,⟨e⟩⟩ := ha.ambient
  obtain ⟨w,pr,hw⟩ := print A e
  refine ⟨n,p,hp,?_,?_,normal_presentation e,w,pr,?_,?_,?_,?_,?_⟩
  · have h : commutator (Ambient A) = ⊤ := perfect (by decide)
    have h' := congrArg (Subgroup.map e.toMonoidHom) h
    rw [commutator_def,Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective] at h'
    exact h'
  · apply GroupApproximation.HasKazhdanPropertyT.of_surjective e.toMonoidHom e.surjective
    exact Kazhdan.rank_five ((FP.marker.tensor ha).adjoin.tensor FP.shift_ring)
  · intro q
    rw [hw,e.orderOf_eq,order_two]
  · intro q t
    rw [hw,hw]
    exact (commute A q t).map e
  · intro q
    rw [hw, normal A e]
  · intro H _ h
    obtain ⟨i,hi⟩ := univ H h
    refine ⟨e.toMonoidHom.comp ((rightCopy D A).comp i),
      e.injective.comp ((copy_injective A).comp hi),?_⟩
    intro q hq
    rw [hw]
    have hn := Subgroup.map_normalClosure {invol A q} e.toMonoidHom e.surjective
    rw [Set.image_singleton] at hn
    let eq := QuotientGroup.congr _ _ e hn
    exact eq.injective.comp ((survives A hq).comp hi)
  · obtain ⟨C,hC⟩ := bound A ha
    refine ⟨C,?_⟩
    intro m hm q hq
    obtain ⟨b,hb,t,ht,⟨g⟩⟩ := hC hm q hq
    obtain ⟨d,_⟩ := eq_quotient A e q
    rw [hw]
    exact ⟨b,hb,t,ht,⟨d.symm.trans g⟩⟩


end
end ShortGroups.OneRelation.Short
