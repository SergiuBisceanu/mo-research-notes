import ShortGroups.WordOps

/-! Arithmetic access to a variable position or interval of a packed word. -/

namespace ShortGroups.Arithmetic.Env

open Label.Encoding Codec OAI.SourceBurnside.Structured.Device
noncomputable section

def readBit {n : ℕ} (a : Vec n) (i : ℕ) := if hi : i < n then a ⟨i,hi⟩ else false

def slice {n : ℕ} (a : Vec n) (i k : ℕ) : Vec k := fun j => readBit a (i+j.val)

theorem slice_value {n i k : ℕ} (a : Vec n) (h : i+k ≤ n) :
    value (slice a i k) = value a / 2^i % 2^k := by
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc] at er
  subst n
  have eq : ∀ (m : ℕ) (b : Vec (i+m)), k ≤ m →
      value (slice b i k) = value b / 2^i % 2^k := by
    intro m b le
    rw [← val_right (m := i) (n := m), ← val_slice _ le]
    apply congrArg value
    funext j
    simp [slice,readBit,show i+j.val < i+m by omega,Fin.natAdd]
  exact eq (k+r) a (by omega)

variable {X : Type} {E : Env X} {n i k : X → ℕ} {a : ∀ x, Vec (n x)}

theorem Word.cut (u : E.Word a) (start : E.Num i) (len : E.Num k)
    (end_le : ∀ x, i x + k x ≤ n x) (cap : ∀ x, n x ≤ E.cap x) :
    E.Word fun x => slice (a x) (i x) (k x) := by
  have bound (x : X) := (end_le x).trans (cap x)
  exact ((Num.div u (start.pow (fun x => by have := bound x; omega))).mod
    (len.pow (fun x => by have := bound x; omega))).congr fun x => (slice_value _ (end_le x)).symm

theorem Word.atBit (u : E.Word a) (start : E.Num i) (len : E.Num n)
    (cap : ∀ x, n x ≤ E.cap x) : E.Bit fun x => readBit (a x) (i x) := by
  apply (start.lt len).splitTest
  · have cut := Word.cut (a := fun x : {x // i x < n x} => a x.val)
      (Num.restrict u _) (start.restrict _) ((E.restrict _).const 1)
      (fun x => x.property) (fun x => cap x.val)
    exact cut.bit
  · refine ((E.restrict _).fixed (false = true)).congr ?_
    intro x
    simp [readBit,x.property]

theorem Num.logTwo (len : E.Num n) : E.Num fun x => Nat.log 2 (n x) := by
  obtain ⟨a,ha⟩ := len
  refine ⟨.sub (.bitLength a) (.constant 1),fun x => ⟨⟨(ha x).1,trivial⟩,?_⟩⟩
  simp only [Formula.eval,(ha x).2]
  by_cases hx : n x = 0
  · simp [hx]
  rw [if_neg hx]
  have hi := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n x))
  have lo : ¬ (n x).size ≤ Nat.log 2 (n x) :=
    fun e => (Nat.pow_log_le_self 2 hx).not_gt (Nat.size_le.mp e)
  omega

end
end ShortGroups.Arithmetic.Env
