import ShortGroups.ColoredNil
import ShortGroups.ColoredGrowth
import ShortGroups.Stability
import ShortGroups.ColoredIteration
import ShortGroups.ParallelStop
import ShortGroups.Runner

/-!
At the logarithmic height supplied by the compiler, the block length
already covers the time tested two levels later.
-/
namespace ShortGroups.Parameter.Compiled
noncomputable section
open OAI.SourceBurnside Colored WordGrading Steinberg.Congruence
open OAI.SourceBurnside.Kernel

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D) (hD : 2 ≤ D)

def bottom (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h) :=
  baseTable ((B.threshold_four p).trans hh) (B.program p) (B.fits p h hh)
    (B.data_pos hD p hh)

theorem nil (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h)
    (growth : 10*(10000+1)*(10+1) < D)
    (finite : M.value p ≠ none → Bounded (B.bottom hD p h hh)) (n : ℕ) :
    MatrixNil n (aug (B.bottom hD p h hh)) := by
  by_cases inf : M.value p = none
  · exact Colored.matrixNil (B.nonhalt hD p inf) hh growth n False
  · exact matrix_nil (finite inf) n

theorem stable_inj {A : Type} (T : Transfer.Table A) (hn : MatrixNil 1 (aug T)) :
    Function.Injective (stable (R := PowerWitness.Base T) (n := 12)) := by
  letI : CharP (PowerWitness.Base T) 2 := WordGrading.baseChar T
  exact stable_of_pad (fun _ hn' => Stability.pad_injective hn' (aug T) (units T hn))

include B hD in
theorem hierarchy (faithful : ∀ p, M.value p = none ↔ Interpreter.U p = none)
    (time : Executes M.value Interpreter.U []) (growth : 10*(10000+1)*(10+1) < D) :
    Nonempty Colored.Hierarchy := by
  obtain ⟨c,hc⟩ := B.threshold_bound
  let L := 2000000 * D
  let C := c + L + 1
  let S := fun p => B.iterate hD p (B.threshold p) le_rfl
  have hn := fun p => B.nil hD p (B.threshold p) le_rfl growth (S p).bounded.mpr
  refine ⟨⟨D,C,B.program,B.threshold,B.program_pr,B.threshold_pr,B.threshold_four,?_,
    fun p => B.fits p _ le_rfl,fun p => B.data_pos hD p le_rfl,
    fun p => hn p 12,fun p => stable_inj _ (hn p 1),
    fun p => (S p).phases, fun p => (S p).bounded.trans (not_congr (faithful p)),?_⟩⟩
  · intro p
    exact (hc p).trans (Nat.mul_le_mul_right _ (by unfold C; omega))
  · intro p t ht ht'
    obtain ⟨s,hs,hle⟩ := time p t ht
    have low : 2000000 * (D * B.threshold p) < t := by
      rw [← mul_assoc]
      exact lt_of_lt_of_le ((Nat.mul_lt_mul_of_pos_right (show L < C by unfold C; omega)
        (lt_of_lt_of_le (by decide : 0 < 4) (B.threshold_four p))).trans_le
        (Nat.mul_le_mul_left _ (Nat.le_succ _))) ht'
    obtain ⟨w,hw,hlen⟩ := (S p).long hs (low.trans_le hle)
    exact ⟨w,hw,hle.trans hlen⟩

theorem exists_hierarchy : Nonempty Colored.Hierarchy := by
  obtain ⟨M,faithful,time⟩ := Clock.runner Invariance.padded_effective
  obtain ⟨P⟩ := compiled M 3000000
  exact P.hierarchy (by decide) faithful time (by decide)
end
end ShortGroups.Parameter.Compiled
