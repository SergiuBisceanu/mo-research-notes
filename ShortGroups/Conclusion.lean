import ShortGroups.Link
import ShortGroups.Parse
import ShortGroups.Beaver

/-!
Local parsing criteria for the raw alphabet and a specialization to
the padded numerical clock. The proof in FixedRules uses the general
version in UniversalRules, with a binary machine and a slower clock.
Driver supplies the unconditional binary-machine implementation.
-/

namespace ShortGroups.Raw
open Block Label Transfer Readout Interpreter
noncomputable section

variable {h : ℕ} (hh : 16 ≤ h) (D : Design h)

/-- The format conditions on a single cell or a neighbouring
pair, given canonical representatives. These checks are independent of
the program, the track period and the halting test. -/
structure Syntax : Prop where
  start : ∀ a, ¬ D.test.unary a → (alphabet hh).layout.cut (put hh a) →
    (alphabet hh).mark (put hh a) ≠ .idle → D.plan.K.plan.first (Parse.freeze hh (put hh a))
  finish : ∀ a b, ¬ D.test.unary a → ¬ D.test.unary b → ¬ D.test.pair a b →
    (alphabet hh).layout.cut (put hh b) →
    ((alphabet hh).mark (put hh a) = .head ∨ (alphabet hh).mark (put hh a) = .right) →
    D.plan.K.plan.last (Parse.freeze hh (put hh a))
  inside : ∀ a b, ¬ D.test.unary a → ¬ D.test.unary b → ¬ D.test.pair a b →
    ¬ (alphabet hh).layout.cut (put hh b) →
    (alphabet hh).mark (put hh a) ≠ .idle → (alphabet hh).mark (put hh b) ≠ .idle →
    D.plan.join (Parse.freeze hh (put hh a)) (Parse.freeze hh (put hh b))
  position : ∀ b a s q r, ¬ D.test.unary b →
    (alphabet hh).label (put hh b) = .head a s q r →
    (∃ i l, q = .travel i l) ∨ D.plan.K.plan.last (Parse.freeze hh (put hh b))
  pad : ∀ a s, ¬ D.test.unary a → (alphabet hh).mark (put hh a) ≠ .idle →
    200*h ≤ ((alphabet hh).layout.pos (put hh a)).val →
    ((alphabet hh).label (put hh a)).read s = false

variable {hh D} {g : ℕ} {W : Table (Cell g)} {M : Machine} {z : Prop}
    (loc : Design.Local hh D W)

include loc in
private theorem unpack_one {x : Cell h} (e : ¬ (checked M hh (D.tests hh) z).zero [x]) :
    ∃ a, x = put hh a ∧ ¬ D.test.unary a := by
  have good : (alphabet hh).unaryOK x := by
    by_contra no
    exact e ((alphabet hh).unary _ _ _ no)
  obtain ⟨a,rfl⟩ := unpack hh good
  refine ⟨a,rfl,fun bad => e ?_⟩
  exact loc.forward.zero (a := [a]) (Or.inr (Or.inl ⟨a,rfl,Or.inr bad⟩))

include loc in
private theorem unpack_two {a b : Letter h}
    (e : ¬ (checked M hh (D.tests hh) z).zero [put hh a,put hh b]) : ¬D.test.pair a b :=
  fun bad => e (loc.forward.zero (a := [a,b]) (Or.inr (Or.inr ⟨a,b,rfl,bad⟩)))

include loc in
theorem parse_rules (form : Syntax hh D) : Parse.Rules hh D.plan M (D.tests hh) z where
  table := Parse.includes loc.shape loc.slots.switches loc.forward
  geom := loc.shape
  start := by
    intro x e
    obtain ⟨a,rfl,ok⟩ := unpack_one loc e
    exact form.start a ok
  finish := by
    intro x y e f t
    obtain ⟨a,rfl,ok⟩ := unpack_one loc e
    obtain ⟨b,rfl,yes⟩ := unpack_one loc f
    exact form.finish a b ok yes (unpack_two loc t)
  inside := by
    intro x y e f t
    obtain ⟨a,rfl,ok⟩ := unpack_one loc e
    obtain ⟨b,rfl,yes⟩ := unpack_one loc f
    exact form.inside a b ok yes (unpack_two loc t)
  position := by
    intro x a s q r e
    obtain ⟨b,rfl,ok⟩ := unpack_one loc e
    exact form.position b a s q r ok
  pad := by
    intro x s e
    obtain ⟨a,rfl,ok⟩ := unpack_one loc e
    exact form.pad a s ok

/-- This is an existence problem about a family of finite predicates.
In particular its last two fields contain no bound on a group order,
no decision procedure for a group, and no global simulation statement. -/
structure Compiler where
  H : ℕ
  height : 16 ≤ H
  design : ∀ h, Design h
  syntaxOK : ∀ j, Syntax (wide height j) (design _)
  checks : ∀ j, Sound height design j

namespace Compiler
variable (c : Compiler)
include c

def certificate : Checks c.height (tests c.design) where
  change j := change (c.checks j)
  detect j := detect (c.checks j)
  readout j := reading (c.checks j)
  parse := by
    intro j a p b act st mid fin hz shape len
    change ¬ ((R c.height c.design).T j).Exposed _ at hz
    rw [realize_table] at hz
    change ∃ y u, Acquire.Spelling ((R c.height c.design).T j) _ y ∧
        Blocks (spells (alphabet (wide c.height j)).tag) y (u : List (Cell (width c.H (j+1))))
    rw [realize_table]
    exact (parse_rules (c.checks j) (c.syntaxOK j)).parse act st mid fin hz shape len (width_succ _ _)

theorem bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      busy V (n * Nat.log 2 n / a) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy V (b * n * Nat.log 2 n) :=
  Invariance.comparison (implements c.certificate) ev uv

theorem states (driver : Beaver.Driver U) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      Beaver.S (n/a) ≤ perfectOrder n ∧ perfectOrder n ≤ maxOrder n ∧
      maxOrder n ≤ Beaver.S (b*n) :=
  Beaver.comparison (implements c.certificate) Invariance.padded_universal driver

theorem degree :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (Search.halts n)) :=
  Block.degree c.certificate

theorem perfect_degree :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Search.halts n)) :=
  Block.perfect_degree c.certificate

theorem majorant {f : ℕ → ℕ} (bound : ∀ n, maxOrder n ≤ f n) :
    TuringReducible (fun n => Part.some (Search.halts n)) (fun n => Part.some (f n)) :=
  Rules.lower_degree (implements c.certificate) deadline.choose_spec bound

end Compiler
end
end ShortGroups.Raw
