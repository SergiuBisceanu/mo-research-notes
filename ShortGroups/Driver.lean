import ShortGroups.BinaryLink
import ShortGroups.BinaryPrinter
import ShortGroups.Runner

/-!
The variable control stores a sequence of nodes and emits a fixed block
for each bit. The block size, the header, and the states of the interpreter
all depend only on the chosen clock.
-/

namespace ShortGroups.Beaver

open Turing Printer Binary

private noncomputable def overhead (d k : ℕ) :=
  1 + 4 * Fintype.card (Node d) + (Fintype.card (Node d) + 3 + k * 2)

private theorem cost (n w d : ℕ) (Λ : Type) [Fintype Λ] :
    Fintype.card (Linked (Print.Label n w d) Λ) ≤
      overhead d (Fintype.card Λ) * Fintype.card (State n w) := by
  let m := Fintype.card (State n w)
  have size : m = (n+1) + Fintype.card (Node w) := by
    simp [m,Fintype.card_sum]
  have pos : 0 < m := by omega
  have data : Fintype.card (Node w) ≤ m := by omega
  let a := Fintype.card (Node d)
  let b := a + 3 + Fintype.card Λ * 2
  have sel : n+1 ≤ 1 * m := by omega
  have send : 4 * (Fintype.card (Node w) * a) ≤ 4 * a * m := by
    rw [Nat.mul_comm (Fintype.card (Node w)), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ data
  have fixed : b ≤ b * m := Nat.le_mul_of_pos_right _ pos
  conv_lhs => simp only [Linked,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  apply le_trans (Nat.add_le_add_right (Print.count n w d) _)
  change _ ≤ (1 + 4 * a + b) * m
  rw [Nat.add_mul,Nat.add_mul]
  change n+1 + (4 * (Fintype.card (Node w) * a) + (a + 3)) + Fintype.card Λ * 2 ≤ _
  dsimp only [b] at fixed ⊢
  omega

/-- Realise any partial recursive clock on blank binary tape.
The overhead is uniform in the program, the chunk size and the number of chunks. -/
theorem driver {V : Machine} (h : Invariance.Effective V) : Driver V := by
  obtain ⟨Λ,fin,inh,M,pre,code,run⟩ := writes h
  let d := pre.length + (code false).length + (code true).length
  let head : Node d := ⟨pre, by dsimp [d]; omega⟩
  let emit (b : Bool) : Node d := ⟨code b, by cases b <;> dsimp [d] <;> omega⟩
  refine ⟨overhead d (Fintype.card Λ), by unfold overhead; omega, ?_⟩
  intro n w parts hp
  have prep := Print.printed parts head emit hp
  obtain ⟨t,runTable⟩ := attach _ M prep (by simp [tick,Print.program])
  refine ⟨_,t,cost n w d Λ,?_⟩
  intro p collected s ev
  rw [collect_from parts hp 0 n (Nat.zero_add _),List.drop_zero,Option.some.injEq] at collected
  subst p
  obtain ⟨c,hc,i,hi,mark⟩ := run _ _ ev
  obtain ⟨k,hk,le⟩ := runTable c hc i mark
  exact ⟨k,hk,hi.trans le⟩

theorem driver_U : Driver Interpreter.U := driver Invariance.padded_effective

end ShortGroups.Beaver
