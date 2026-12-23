import ShortGroups.ColoredKernels
import ShortGroups.WordSystem

/-!
The colored hierarchy gives a single computable family, with uniform
word problem, and an undecidable finiteness problem on this family.
The polynomial estimate concerns the actual printed presentations.
-/

namespace ShortGroups.Colored
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open OAI.SourceBurnside.FiniteTable.Codec OAI.SourceBurnside.SourceMachine
open OAI.SourceBurnside.Structured.Device
open Search.Raw Steinberg.Congruence WordGrading GroupApproximation
open Nat.Partrec (Code)
universe v

structure Hierarchy where
  D : ℕ
  C : ℕ
  a : List Bool → List Bool
  h : List Bool → ℕ
  pa : Primrec a
  ph : Primrec h
  hh : ∀ p, 4 ≤ h p
  hbound : ∀ p, h p ≤ C * (Nat.log 2 (p.length+2) + 1)
  fit : ∀ p, RawFit.Fits β g D (h p) (a p).length
  hdpos : ∀ p, 0 < 10000*(D*h p)
  nil : ∀ p, MatrixNil 12 (aug (baseTable (hh p) (a p) (fit p) (hdpos p)))
  inj : ∀ p, Function.Injective (stable
    (R := PowerWitness.Base (baseTable (hh p) (a p) (fit p) (hdpos p))) (n := 12))
  phases : ∀ p, HasPhases (baseTable (hh p) (a p) (fit p) (hdpos p))
  bounded : ∀ p, Bounded (baseTable (hh p) (a p) (fit p) (hdpos p)) ↔ Interpreter.U p ≠ none
  long : ∀ p t, Interpreter.U p = some t → C * (h p + 1) ≤ t →
    ∃ w, (baseTable (hh p) (a p) (fit p) (hdpos p)).Survives w ∧ t ≤ w.length

namespace Hierarchy

variable (H : Hierarchy)

abbrev T (p : List Bool) := baseTable (H.hh p) (H.a p) (H.fit p) (H.hdpos p)

def model (p : List Bool) : Truncations.System :=
  system (H.T p) (H.phases p) (H.nil p) (H.inj p)

def pres (p : List Bool) : Σ n, SyntaxAt n :=
  let e := kernelOut_spec (H.hh p) (H.a p) (H.fit p) (H.hdpos p)
  ⟨e.choose,e.choose_spec.choose⟩

theorem spec (p : List Bool) :
    kernelOut H.D (H.a p,H.h p) = view (H.pres p).2 ∧
    Nonempty ((H.model p).K ≃* groupOf (H.pres p).2) ∧
    cost (H.pres p).2 ≤ (H.pres p).1 ∧ (H.pres p).1 ≤ budget (H.h p) :=
  (kernelOut_spec (H.hh p) (H.a p) (H.fit p) (H.hdpos p)).choose_spec.choose_spec

theorem print : Primrec (fun p => view (H.pres p).2) :=
  ((kernelOut_pr H.D).comp (H.pa.pair H.ph)).of_eq fun p => (H.spec p).1

def iso (p : List Bool) : (H.model p).K ≃* groupOf (H.pres p).2 :=
  (H.spec p).2.1.some

theorem ring_finite (p : List Bool) : Finite (H.model p).R ↔ Interpreter.U p ≠ none :=
  (WordGrading.finite_iff (T := H.T p)).trans (H.bounded p)

theorem switches (p : List Bool) :
    Finite (groupOf (H.pres p).2) ↔ Interpreter.U p ≠ none := by
  rw [← H.ring_finite,← Truncations.System.finite_iff]
  exact ⟨fun _ => Finite.of_injective _ (H.iso p).injective,
    fun _ => Finite.of_injective _ (H.iso p).symm.injective⟩

theorem property_T (p : List Bool) :
    HasKazhdanPropertyT.{0,v} (groupOf (H.pres p).2) :=
  HasKazhdanPropertyT.of_surjective (H.iso p).toMonoidHom (H.iso p).surjective
    (WordGrading.kazhdan (H.T p))

theorem two (p : List Bool) : IsPGroup 2 (groupOf (H.pres p).2) :=
  (H.model p).two.of_equiv (H.iso p)

theorem residual (p : List Bool) : Balls.RF (groupOf (H.pres p).2) := by
  intro x y ne
  obtain ⟨G,g,f,q,hq⟩ := (H.model p).rf _ _ ((H.iso p).symm.injective.ne ne)
  exact ⟨G,g,f,q.comp (H.iso p).symm.toMonoidHom,hq⟩

def family : Balls.Family :=
  Truncations.family
    (fun c => H.model (Interpreter.tag c)) (fun c => H.pres (Interpreter.tag c))
    (H.print.comp OrderProblem.tag_pr).to_comp (fun c => H.iso (Interpreter.tag c))
    (fun c => (H.ring_finite _).trans (Option.ne_none_iff_exists'.trans (OrderProblem.halts c)))

theorem family_print : Primrec (fun c => view (H.family.pres c).2) :=
  H.print.comp OrderProblem.tag_pr

theorem family_property_T (c : Code) :
    HasKazhdanPropertyT.{0,v} (groupOf (H.family.pres c).2) :=
  H.property_T (Interpreter.tag c)

include H in
theorem degree : TuringEquivalent (fun n => Part.some (twoOrder n))
    (fun n => Part.some (Search.halts n)) := H.family.degree

theorem undecidable (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ c : Code, ∃ b : Bool, test (view (H.family.pres c).2) = Part.some b ∧
      (b = true ↔ Finite (groupOf (H.family.pres c).2)) :=
  H.family.no_finiteness_decider test ht

theorem one_query {f : ℕ → ℕ} (major : ∀ n, twoOrder n ≤ f n) (c : Code) :
    (c.eval 0).Dom ↔ (Balls.ball (H.family.pres c).2 (f (H.family.length c))).card ≤
      f (H.family.length c) :=
  H.family.one_query major c

def exponent := 2 * H.C * 10000 * 4

def coefficient := RankTwelve.constant * 2^4

theorem width {m : ℕ} (p : List Bool) (len : p.length ≤ m) :
    2^H.h p ≤ (m+2)^(2 * H.C) := by
  let k := Nat.log 2 (p.length+2)
  have e : 2^k ≤ p.length+2 := Nat.pow_log_le_self _ (by omega)
  have e' : 2^(k+1) ≤ (m+2)^2 := by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have b : H.h p ≤ (k+1) * H.C := by
    rw [Nat.mul_comm]
    exact H.hbound p
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) b).trans
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left e' _

theorem polynomial {m : ℕ} (p : List Bool) (len : p.length ≤ m) :
    budget (H.h p) ≤ coefficient * (m+2)^H.exponent := by
  apply (budget_le (H.width p len)).trans
  rw [coefficient,Nat.mul_assoc RankTwelve.constant,exponent,pow_mul (m+2) _ 4,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have pos : 1 ≤ (m+2)^(2*H.C*10000) := Nat.one_le_pow _ _ (by omega)
  omega

theorem cost_polynomial (p : List Bool) :
    cost (H.pres p).2 ≤ coefficient * (p.length+2)^H.exponent :=
  (H.spec p).2.2.1.trans ((H.spec p).2.2.2.trans (H.polynomial p le_rfl))

theorem large {p : List Bool} {t n : ℕ}
    (halt : Interpreter.U p = some t) (long : H.C * (H.h p + 1) ≤ t)
    (room : budget (H.h p) ≤ n) : 2^t ≤ twoOrder n := by
  obtain ⟨w,live,le⟩ := H.long p t halt long
  obtain ⟨i,ci,⟨ei⟩⟩ := presentation (H.hh p) (H.a p) (H.fit p) (H.hdpos p) room
  have fin := (H.ring_finite p).mpr (by rw [halt]; simp)
  exact (H.model p).size i ci ei fin (prefix_sums live le).some

end Hierarchy
end
end ShortGroups.Colored
