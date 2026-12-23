import ShortGroups.Interpreter
import ShortGroups.Degree

/-!
Comparison at one and the same letter budget, including the restriction
to perfect groups. The compiler builds directly at that budget. Dividing
by a constant before taking the binary logarithm costs another constant.
-/
namespace ShortGroups
noncomputable section

open Classical in
def perfectOrder (n : ℕ) :=
  Finset.univ.sup fun p : SyntaxAt n =>
    if cost p ≤ n ∧ commutator (groupOf p) = ⊤ then Nat.card (groupOf p) else 0

theorem perfect_le {n : ℕ} (p : SyntaxAt n) (hp : cost p ≤ n)
    (h : commutator (groupOf p) = ⊤) : Nat.card (groupOf p) ≤ perfectOrder n := by
  unfold perfectOrder
  exact le_trans (by simp [hp,h]) (Finset.le_sup (Finset.mem_univ p))

theorem perfect_le_max (n : ℕ) : perfectOrder n ≤ maxOrder n := by
  apply Finset.sup_le
  intro p _
  split
  next h => exact order_le p h.1
  next => exact Nat.zero_le _

namespace Interpreter
open Span.Presentation

variable {R : Rules U} (I : R.Implements)
include I

theorem perfect_lower {b n m : ℕ} (hm : 16 ≤ m) (bits : b ≤ m * Nat.log 2 m)
    (room : scale (@Fintype.card _ (R.finite 0)) * m ≤ n) : busy U b ≤ perfectOrder n := by
  apply Finset.sup_le
  intro q _
  have len : (input q).length ≤ m * Nat.log 2 m := by
    simp only [input,List.length_ofFn]
    exact (Nat.le_of_lt_succ q.1.isLt).trans bits
  obtain ⟨D,h⟩ := Rules.realize_program I (fits len) (exponent_large hm).1
    ((linear_charge _ hm).trans room)
  cases eq : U (input q) with
  | none => exact Nat.zero_le _
  | some t => exact (D.time_le eq).trans (perfect_le D.presentation D.fits h)

omit I in
private theorem division {n s : ℕ} (hs : 0 < s) (hn : (16+2*s)*s ≤ n) :
    16 ≤ n / s ∧ n * Nat.log 2 n / (6*s) ≤ (n/s) * Nat.log 2 (n/s) := by
  let m := n / s
  have large : 16 + 2*s ≤ m := (Nat.le_div_iff_mul_le hs).mpr hn
  have hm : 16 ≤ m := by omega
  have h : n ≤ 2*s*m := by
    have le : s ≤ s*m := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    have bound : n % s < s := Nat.mod_lt n hs
    have eq : n % s + s * m = n := Nat.mod_add_div n s
    omega
  have small : n ≤ m*m := h.trans (Nat.mul_le_mul_right _ (by omega))
  have pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) hs) hn
  have log : Nat.log 2 n ≤ 3 * Nat.log 2 m := by
    have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have ls := Nat.mul_lt_mul_of_lt_of_lt lt lt
    rw [← pow_add] at ls
    have lg := Nat.log_lt_of_lt_pow pos.ne' (lt_of_le_of_lt small ls)
    have one := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ m)
    omega
  refine ⟨hm,Nat.div_le_of_le_mul ((Nat.mul_le_mul h log).trans ?_)⟩
  change 2*s*m * (3 * Nat.log 2 m) ≤ 6*s * (m * Nat.log 2 m)
  exact le_of_eq (by ring)

omit I in
private theorem search_bound (n : ℕ) (hn : 2 ≤ n) :
    maxOrder n ≤ busy U ((search.choose.length + 12) * n * Nat.log 2 n) := by
  refine (Search.simulated _ search.choose_spec hn).trans ?_
  have h : search.choose.length ≤ search.choose.length * n * Nat.log 2 n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans
      (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) hn))
  apply Executes.bound (tag := []) (fun xs t ht => ⟨t,ht,le_rfl⟩)
  rw [Nat.add_mul,Nat.add_mul,List.length_nil,Nat.zero_add]
  exact Nat.add_le_add_right h _

theorem comparison :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ n ≥ N,
      busy U (n * Nat.log 2 n / c) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy U (C * n * Nat.log 2 n) := by
  let s := scale (@Fintype.card _ (R.finite 0)) + 1
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨6*s,search.choose.length+12,by omega,by omega,2+(16+2*s)*s,fun n hn => ?_⟩
  obtain ⟨hm,fit⟩ := division (n := n) hs (by omega)
  refine ⟨perfect_lower I hm fit ?_,perfect_le_max n,search_bound n (by omega)⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.mul_div_le n s)

/-- One computable change of budget suffices for every n, including zero. -/
theorem perfect_majorant :
    ∃ A : ℕ, ∀ n, maxOrder n ≤ perfectOrder (A * (n + 16)) := by
  let c := search.choose.length + 12
  let s := scale (@Fintype.card _ (R.finite 0))
  refine ⟨s*c,fun n => ?_⟩
  let m := n+16
  have hm : 16 ≤ m := by omega
  have le : m ≤ c*m := Nat.le_mul_of_pos_left _ (by dsimp [c]; omega)
  apply (maxOrder_mono (Nat.le_add_right n 16)).trans
  apply (search_bound m (by omega)).trans
  rw [Nat.mul_assoc s c]
  exact perfect_lower I (hm.trans le) (Nat.mul_le_mul_left _ (Nat.log_mono_right le)) le_rfl

theorem perfect_lower_degree :
    TuringReducible (fun n => Part.some (Search.halts n)) (fun n => Part.some (perfectOrder n)) := by
  obtain ⟨A,hA⟩ := perfect_majorant I
  have h : Computable (fun n => A * (n + 16)) :=
    (Primrec.nat_mul.comp (Primrec.const A)
      (Primrec.nat_add.comp .id (Primrec.const 16))).to_comp
  exact TuringReducible.trans (Rules.lower_degree I deadline.choose_spec hA)
    (Search.Relative.oracle.pre h)

end Interpreter
end
end ShortGroups
