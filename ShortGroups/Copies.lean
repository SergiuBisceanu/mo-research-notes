import ShortGroups.Physical
import ShortGroups.Protect

/-! Specialization and the meaning of one row of tests. -/
namespace ShortGroups.Raw.Standard.Wiring.Physical
open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open Arithmetic Label.Encoding

noncomputable section

set_option maxHeartbeats 2400000
open SourceMachine

private theorem agrees {n : ℕ} (a : Vec n) :
    Codec.binaryValue (List.ofFn a) = Label.Encoding.Codec.value a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Codec.binaryValue_bit]
  induction n generalizing i with
  | zero =>
    change (List.ofFn a).getD i false = Nat.testBit 0 i
    simp
  | succ n ih =>
    rw [List.ofFn_succ,Label.Encoding.Codec.next_value]
    cases i with
    | zero =>
      rw [Nat.bit_val,Nat.testBit_zero,Nat.mul_add_mod_self_left]
      cases a 0 <;> simp
    | succ i =>
      rw [Nat.testBit_bit_succ,←ih]
      simp [Fin.tail]

def input {m : ℕ} (a : List Bool) (r : Record m) :=
  RawPreparedInputs.semantic a m 1 true (List.ofFn r.packed)

theorem input_data {m : ℕ} (a : List Bool) (r : Record m) :
    input a r 5 = Label.Encoding.Codec.value r.packed := agrees _

theorem prepared {m n : ℕ} (r : Record m) (hm : 0 < 10000*m) (hn : 10000*m ≤ n) :
    candidateBits (r.data n) true hm hn (show 0<1 by decide) (by decide) =
      List.ofFn r.packed := by
  apply List.ext_getElem
  · rw [candidate_length,List.length_ofFn]
    simp
  intro i hi hj
  rw [List.getElem_ofFn]
  have lt : i < 10000*m := by simpa using hj
  have e := candidate_bit (r.data n) true hm hn (show 0<1 by decide) (by decide)
    false 0 (.inr rfl) ⟨i,lt⟩
  simpa only [Bool.false_eq_true,if_false,Fin.val_zero,Nat.zero_add,zero_mul,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using e

def verifies {h m : ℕ} (_a : List Bool) (r : Record m) (c : Base h) :=
  ∃ cert : Fin (count h) → Bool, ∀ i,
    (c i).truth (fun k => Addressable.bit
      (Addressable.Layout.assemble (r.data (count h)) cert ((c i).address k))) = true

private theorem all_clauses {a : List Bool} {h : ℕ} (f : Ready a h)
    (v : Address (count h) → Bool) :
    (∀ i, (base a h i).truth (fun k => Addressable.bit (v ((base a h i).address k))) = true) ↔
    ∀ i, ((layout _ _ _ f.2).clauseAt localCircuit.circuit localCircuit.output
      (sourceInitial a f.2 f.pos task) blankBits acceptBits i).Holds v := by
  rw [base_of f]
  let L := layout _ _ _ f.2
  rw [←Addressable.Layout.schedule_holds_iff L localCircuit.circuit localCircuit.output
    (sourceInitial a f.2 f.pos) blankBits acceptBits task v]
  constructor
  · intro pass i
    exact pass (Fin.castLE L.clause_fit i)
  · intro pass i
    by_cases valid : i.val < Tableau.Layout.clauseCount β g (2^((h/2)/5)) (4*2^((h/2)/5))
    · exact pass ⟨i.val,valid⟩
    · simp only [sourceSchedule,Addressable.Layout.schedule,dif_neg valid]
      rw [Addressable.Clause.compile_holds,Addressable.unit_holds]
      rfl

theorem launch (e : Arithmetic.Expr) :
    ∃ (a : List Bool) (m : ℕ), ∀ h ≥ m, Ready a h ∧
      ∀ (r : Record (2*h)), Even h →
        (verifies a r (base a h) ↔ (Arithmetic.Expr.checked e).eval (input a r) = 1) := by
  have he (a : List Bool) (n l : ℕ) (z : Bool) (data : List Bool) :
      (Arithmetic.Expr.checked e).Exponents (RawPreparedInputs.bound 4 n a data l)
        (RawPreparedInputs.semantic a n l z data) := by
    apply Arithmetic.Expr.enough
    change 10000*n + a.length ≤ _
    unfold RawPreparedInputs.bound RawLocalBody.limit
    omega
  obtain ⟨t,n0,hn,H⟩ := tableau_selfpoint 4 (by decide) _ he (Arithmetic.Expr.always e)
  let a := WrappedInput.specialize t t
  refine ⟨a,2*n0,fun h hh => ?_⟩
  obtain ⟨fit,eq⟩ := H (h/2) (by omega)
  have f : Ready a h := ⟨by omega,fit⟩
  refine ⟨f,fun r even => ?_⟩
  suffices general : ∀ (d : ℕ) (_ : d = 4*(h/2)) (s : Record d),
      verifies a s (base a h) ↔ (Arithmetic.Expr.checked e).eval (input a s) = 1 by
    obtain ⟨k,hk⟩ := even
    exact general _ (by omega) r
  rintro d rfl s
  unfold verifies input
  simp only [all_clauses f]
  rw [sourceInitial_input]
  have A := eq 1 (by decide) (by decide) true (s.data (count h))
  dsimp only at A
  rw [prepared s] at A
  exact A

end
end ShortGroups.Raw.Standard.Wiring.Physical
