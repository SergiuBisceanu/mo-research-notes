import ShortGroups.Storage
import ShortGroups.Vendor.Machines.TimedExecution

/-!
The arithmetic description of a clause of the machine tableau. We use a
single input field. Its contents will include all four possible label words,
so the shape of the tableau does not depend on the kind of test requested.
-/

namespace ShortGroups.Raw.Standard.Wiring
open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open OAI.SourceBurnside.Structured.Device
open Arithmetic
noncomputable section

namespace Physical
open SourceMachine
set_option maxHeartbeats 2200000

def task : Task := ⟨0,true⟩

def Ready (a : List Bool) (h : ℕ) :=
  0 < h/2 ∧ RawFit.Fits β g 4 (h/2) a.length

variable {a : List Bool} {h : ℕ}

theorem Ready.pos (f : Ready a h) : 0 < 10000*(4*(h/2)) := by have := f.1; omega

def base (a : List Bool) (h : ℕ) : Base h := by
  classical
  exact if f : Ready a h then (sourceSchedule a f.2 f.pos).clause task
    else fun _ => ⟨fun _ => .certificate 0,fun _ => true⟩

theorem base_of (f : Ready a h) :
    base a h = (sourceSchedule a f.2 f.pos).clause task := by
  classical
  exact dif_pos f

private def dummy (q : ℕ) [NeZero q] : FiniteTable.Cell q :=
  ⟨⟨.core 0,.idle,⟨0,true,0⟩⟩,.idle,0,0,defaultHead⟩

private def literal : CellFormula.Expr (ι := Fin 7) :=
  ⟨fun _ => .constant 0,fun i => .constant (if i.val = 0 then 1 else 0)⟩

private lemma literal_eq (q : ℕ) [NeZero q] (v : Fin 7 → ℕ) :
    CellFormula.evaluate literal v = CellRepr.cellRecord (dummy q) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

private lemma literal_ready (v : Fin 7 → ℕ) (m : ℕ) (hm : 1 ≤ m) :
    CellFormula.Ready literal m v := by
  refine ⟨⟨fun _ => trivial,fun _ => trivial⟩,?_⟩
  change InitialFormula.binSize 1 ≤ m+1
  unfold InitialFormula.binSize
  simp only [one_ne_zero,if_false,Nat.size_one]
  omega

private def lookup (k c n i : Formula (Fin 7)) : ClauseFormula.Expr (ι:=Fin 7) :=
  let t := Formula.powTwo (.div k (.constant 5))
  let p := PredicateFormula.physical β g localCircuit.circuit localCircuit.output blankBits
    initialBits acceptBits bitEncoding t (.mul (.constant 4) t)
    (.mul (.constant 2) t) c n (.mul (.constant 4) k)
  p.clause literal i

variable {X : Type} {E : Env X} {H : X → ℕ} {A : X → List Bool}

theorem simple (ready : ∀ x, Ready (A x) (H x)) (size : E.Num H)
    (code : E.Num fun x => Codec.binaryValue (A x)) (len : E.Num fun x => (A x).length)
    (hlen : ∀ x, (A x).length ≤ E.cap x) (wide : ∀ x, 2 * H x ≤ E.cap x) :
    Simple E fun x => base (A x) (H x) := by
  obtain ⟨k,hk⟩ := size.div (E.const 2)
  obtain ⟨c,hc⟩ := code
  obtain ⟨n,hn⟩ := len
  have provides (i : ∀ x, Fin (count (H x))) (hi : E.Num fun x => (i x).val) :
      ∃ e : ClauseFormula.Expr (ι:=Fin 7), ∀ x,
        e.Exponents (E.cap x) (E.input x) ∧
        ClauseFormula.Represents e (E.input x) (base (A x) (H x) (i x)) := by
    obtain ⟨v,hv⟩ := hi
    refine ⟨lookup k c n v,fun x => ?_⟩
    have f := ready x
    have hp := wide x
    have pk := f.1
    have h1 : 1 ≤ E.cap x := by omega
    let T := Formula.powTwo (.div k (.constant 5))
    have ht : T.Exponents (E.cap x) (E.input x) :=
      ⟨⟨(hk x).1,trivial⟩,by simp only [Formula.eval,(hk x).2]; omega⟩
    have ev : T.eval (E.input x) = 2^((H x / 2)/5) := by simp only [T,Formula.eval,(hk x).2]
    let W := Formula.mul (.constant 4) T
    let O := Formula.mul (.constant 2) T
    let G := Formula.mul (.constant 4) k
    have hw : W.eval (E.input x) = 4*2^((H x / 2)/5) := by
      change 4*T.eval (E.input x) = _
      rw [ev]
    have ho : O.eval (E.input x) = (layout _ _ _ f.2).origin.val := by
      change 2*T.eval (E.input x) = 2*2^((H x / 2)/5)
      rw [ev]
    have hg : G.eval (E.input x) = 4*(H x/2) := by simp only [G,Formula.eval,(hk x).2]
    have ex := PredicateFormula.physical_exponents β g localCircuit.circuit localCircuit.output
      blankBits initialBits acceptBits bitEncoding (T:=T) (W:=W) (O:=O) (code:=c) (codeLength:=n)
      (H:=G) h1 ht ⟨trivial,ht⟩ ⟨trivial,ht⟩ (hc x).1 (hn x).1 ⟨trivial,(hk x).1⟩
      (by rw [(hn x).2]; exact hlen x) (by rw [hg]; omega)
    have rep := PredicateFormula.physical_exact (layout _ _ _ f.2) localCircuit.circuit localCircuit.output
      blankBits initialBits acceptBits bitEncoding (A x) f.pos f.2.2.2.2.1
      ev hw ho (hc x).2 (hn x).2 hg
    rw [base_of f]
    exact ⟨(ex literal (literal_ready _ _ h1)).2 v (hv x).1,
      (rep literal (dummy _) (literal_eq _ _)).2 v (i x) (hv x).2⟩
  constructor
  · intro i hi j l
    obtain ⟨e,he⟩ := provides i hi
    exact ⟨e.address j l,fun x => ⟨(he x).1.1 j l,congrFun ((he x).2.1 j) l⟩⟩
  · intro i hi r
    obtain ⟨e,he⟩ := provides i hi
    apply Env.bit_of_num
    refine ⟨e.truth r,fun x => ⟨(he x).1.2 r,?_⟩⟩
    rw [(he x).2.2 r]
    dsimp only
    cases (base (A x) (H x) (i x)).truth r <;> rfl

end Physical
end
end ShortGroups.Raw.Standard.Wiring
