import ShortGroups.FaultArithmetic

/-!
Arithmetizing the whole table without the halting monitor. The inputs
to a replacement share their immutable windows by construction of a
query. A pair of adjacent cells has a different zero predicate from a
single cell, including on malformed encodings.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Arithmetic
noncomputable section

variable {X : Type} {E : Env X} {h : X → ℕ} {hh : ∀ x, 16 ≤ h x}
    {P : ∀ x, Program (h x)} {q : ∀ x, Query (h x)}
    (M : Machine) (width : E.Num h) (cap : ∀ x, h x ≤ E.cap x)
    (mode : E.Bit fun x => (q x).mode) (arity : E.Bit fun x => (q x).arity)
    (readable : ∀ b s, Access E h hh (fun x => (q x).cell b s)) (evals : Run E h hh P q)

private theorem choice {b : X → Bool} {p q : X → Prop} (hb : E.Bit b)
    (hp : E.Test p) (hq : E.Test q) :
    E.Test fun x => if b x then p x else q x :=
  ((hb.toTest.and hp).or ((isFalse hb).and hq)).congr fun x => by cases b x <;> simp

include width cap readable evals

private theorem changeOne :
    E.Test fun x => (checked M (hh x) ((design (hh x) (P x)).tests (hh x)) False).replace
      [(q x).cell false false] [(q x).cell false true] := by
  let L := readable false false
  let R := readable false true
  have forward := L.single R width cap (P := P) (evals.test false false)
  have reverse := R.single L width cap (P := P) (evals.test false true)
  exact (L.canonical.and (R.canonical.and (forward.or reverse))).congr
    fun x => (replace_single (P x) (hh x) M (x := (q x).cell false false)
      (y := (q x).cell false true) rfl).symm

private theorem changePair :
    E.Test fun x => (checked M (hh x) ((design (hh x) (P x)).tests (hh x)) False).replace
      [(q x).cell false false,(q x).cell true false]
      [(q x).cell false true,(q x).cell true true] := by
  let L := readable false false
  let R := readable true false
  let S := readable false true
  let T := readable true true
  have forward := L.double R S T width cap (P := P) (evals.mask true false false false)
  have reverse := S.double T L R width cap (P := P) (evals.mask true true false true)
  exact (L.canonical.and (R.canonical.and (S.canonical.and (T.canonical.and
    (forward.or reverse))))).congr fun x => (replace_double (P x) (hh x) M
      (x := (q x).cell false false) (y := (q x).cell true false)
      (a := (q x).cell false true) (b := (q x).cell true true) rfl rfl).symm

include mode arity in
theorem accepts :
    E.Test fun x => (q x).accepts (checked M (hh x) ((design (hh x) (P x)).tests (hh x)) False) := by
  have zero1 := (readable false false).zeroOne M width cap (P := P) (evals.test false false)
  have zero2 := (readable false false).zeroPair (readable true false) M width cap P
  have move1 := changeOne M width cap readable evals
  have move2 := changePair M width cap readable evals
  refine (choice mode (choice arity zero2 zero1) (choice arity move2 move1)).congr ?_
  intro x
  unfold Query.accepts Query.word
  cases (q x).arity <;> simp

end
end ShortGroups.Raw.Standard.Fields
