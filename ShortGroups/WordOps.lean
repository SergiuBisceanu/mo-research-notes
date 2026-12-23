import ShortGroups.Chunks
import ShortGroups.FieldTests
import Mathlib.Tactic.FinCases

namespace ShortGroups.Arithmetic
open Label Label.Encoding
noncomputable section
namespace Env
variable {X : Type} {E : Env X} {b : X → Bool}

theorem bit_of_num (n : E.Num fun x => (b x).toNat) : E.Bit b :=
  (n.eq (E.const 1)).congr fun x => by cases b x <;> decide

theorem bool (E : Env X) (v : Bool) : E.Bit fun _ => v := E.fixed (v = true)
theorem Bit.choice {p : X → Prop} [DecidablePred p] {c : X → Bool} (k : E.Test p)
    (l : E.Bit b) (r : E.Bit c) : E.Bit fun x => if p x then b x else c x :=
  bit_of_num ((k.ite l.toNum r.toNum).congr fun x => by split <;> rfl)

def Word (E : Env X) {n : X → ℕ} (a : ∀ x, Vec (n x)) := E.Num fun x => Codec.value (a x)

namespace Word
open Codec

variable {m n : X → ℕ} {a : ∀ x, Vec (m x)} {b : ∀ x, Vec (n x)}

theorem eq {a' : ∀ x, Vec (m x)} (u : E.Word a) (v : E.Word a') :
    E.Test fun x => a x = a' x :=
  (Num.eq u v).congr fun _ => value_inj.eq_iff

theorem join (u : E.Word a) (v : E.Word b) (p : E.Num fun x => 2^m x) :
    E.Word fun x => Fin.append (a x) (b x) :=
  (Num.add u (p.mul v)).congr fun _ => (cat _ _).symm

theorem single {b : X → Bool} (u : E.Bit b) :
    E.Word fun x => Codec.single.put (b x) :=
  u.toNum.congr fun x => by dsimp only; cases b x <;> rfl

theorem number {i : ∀ x, Fin (m x)} (u : E.Num fun x => (i x).val)
    (pos : ∀ x, 0 < m x) (le : ∀ x, m x ≤ 2^n x) :
    E.Word fun x => (Codec.number _ _ (pos x) (le x)).put (i x) :=
  u.congr fun x => (value_binary _ _ ((i x).isLt.trans_le (le x))).symm

theorem pad {A : X → Type} (c : ∀ x, Codec (A x) (m x)) {i : ∀ x, A x}
    (u : E.Word fun x => (c x).put (i x)) (le : ∀ x, m x ≤ n x) :
    E.Word fun x => ((c x).pad (le x)).put (i x) := by
  refine Num.congr u fun x => (val_ext _ _ (le x) ?_ ?_).symm
  · intro j
    simp [Codec.pad,j.isLt]
  · intro j hj
    simp [Codec.pad,not_lt.mpr hj]

theorem unpad (u : E.Word b) (le : ∀ x, m x ≤ n x) (p : E.Num fun x => 2^m x) :
    E.Word fun x i => b x (Fin.castLE (le x) i) :=
  (Num.mod u p).congr fun _ => (val_slice _ _).symm

variable {z : ∀ x, Vec (m x+n x)}
theorem lo (u : E.Word z) (p : E.Num fun x => 2^m x) :
    E.Word fun x (i : Fin (m x)) => z x (Fin.castAdd (n x) i) :=
  (Num.mod u p).congr fun x => (val_left (m:=m x) (n:=n x) _).symm

theorem hi (u : E.Word z) (p : E.Num fun x => 2^m x) :
    E.Word fun x (i : Fin (n x)) => z x (Fin.natAdd (m x) i) :=
  (Num.div u p).congr fun x => (val_right (m:=m x) (n:=n x) _).symm

theorem bit {b : ∀ _ : X, Vec 1} (u : E.Word b) : E.Bit fun x => b x 0 := by
  apply bit_of_num
  refine Num.congr u fun x => ?_
  rw [next_value,Nat.bit_val,show value (Fin.tail (b x)) = 0 from rfl, mul_zero,zero_add]

theorem index (u : E.Word b) (pos : ∀ x, 0 < m x) (le : ∀ x, m x ≤ 2^n x)
    (size : E.Num m) :
    E.Num fun x => ((Codec.number _ _ (pos x) (le x)).get (b x)).val := by
  refine ((Num.lt u size).ite u (E.const 0)).congr fun x => ?_
  simp only [Codec.number]
  split <;> simp_all

theorem triple {b : ∀ _ : X, Vec 3} (u : E.Word b) (j : Fin 3) : E.Bit fun x => b x j := by
  let d : E.Num fun _ => 2^1 := E.const 2
  have a := lo (m := fun _ => 1) (n := fun _ => 2) u d
  have t := hi (m := fun _ => 1) (n := fun _ => 2) u d
  have v := lo (m := fun _ => 1) (n := fun _ => 1) t d
  have w := hi (m := fun _ => 1) (n := fun _ => 1) t d
  fin_cases j
  · exact a.bit
  · exact v.bit
  · exact w.bit

theorem of_triple {b : ∀ _ : X, Vec 3} (u : ∀ j, E.Bit fun x => b x j) : E.Word b := by
  have e := (single (u 0)).join ((single (u 1)).join (single (u 2)) (E.const 2)) (E.const 2)
  refine Num.congr e fun x => congrArg value ?_
  funext j
  fin_cases j <;> rfl

end Word
end Env
end
end ShortGroups.Arithmetic
