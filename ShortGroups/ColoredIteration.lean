import ShortGroups.ColoredSteps
import ShortGroups.ParameterLayer

/-!
Run the one-level comparison at the successive heights h, Dh, D²h, ....
Only the timing comparison depends on the program.
-/

namespace ShortGroups.Parameter.Compiled
open OAI.SourceBurnside OAI.SourceBurnside.Structured
open TimedTape SourceMachine Addressable LocalSyntax FiniteTable

noncomputable section

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D) (hD : 2 ≤ D)
    (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h)

def widthAt (D h j : ℕ) := Nat.rec (motive := fun _ => ℕ) h (fun _ z => D*z) j

include hD in
theorem width_ge (j : ℕ) : h ≤ widthAt D h j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D))

def levels (j : ℕ) := B.current hD p (widthAt D h j) (hh.trans (width_ge hD h j))

theorem idle :
    ∃ w, (B.current hD p h hh).Survives w ∧ 1 ≤ w.length := by
  have h4 : 4 ≤ h := (B.threshold_four p).trans hh
  have hq : 1 < 2^h := Nat.one_lt_two_pow_iff.mpr (by omega)
  let r : Fin (2^h) := ⟨1,hq⟩
  refine ⟨[Codec.encode (idleCore r)],?_,by simp⟩
  apply (Colored.survives h4 _ _ _).mpr
  exact (Codec.survives_encode_iff h4 [idleCore r]).mpr
    (idleCore_survives _ _ _ (by change (1 : ℕ) ≠ 0; omega))

include hh in
theorem ample_width : 2000000 * (D * (D*h)) ≤ 2^h := by
  have E : 1000000 * D * h ≤ 2^(h/5) := by
    refine le_trans ?_ (B.margin p h hh).le
    apply Nat.mul_le_mul
    · exact le_trans (by unfold inputScale; omega) (le_max_left _ _)
    · exact le_trans (by omega) (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  have he : 2 * D ≤ 2^(h/5) := by
    have H := (B.threshold_four p).trans hh
    have L := Nat.le_mul_of_pos_right (1000000 * D) (by omega : 0 < h)
    omega
  rw [show 2000000 * (D * (D*h)) = (1000000 * D * h) * (2 * D) by ring]
  apply (Nat.mul_le_mul E he).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def iterate :
    Colored.Steps D 2000000 (M.value p) (widthAt D h) (B.levels hD p h hh) where
  grow := hD
  kpos := by decide
  start := le_trans (by decide : 1 ≤ 4) ((B.threshold_four p).trans hh)
  next _ := rfl
  ample j := B.ample_width p _ (hh.trans (width_ge hD h j))
  layer j := B.layer hD p _ (hh.trans (width_ge hD h j))
  stop j t he le := B.stop hD p _ (hh.trans (width_ge hD h j)) ((M.byTime ..).mpr ⟨t,le,he⟩)
  idle j := B.idle hD p _ (hh.trans (width_ge hD h j))
  expand j early w hw pos := by
    have test : M.stopped p (2000000 * (D*widthAt D h j)) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨t,le,ht⟩ := (M.byTime ..).mp he
      exact (early t ht).not_ge le
    refine ⟨_,B.expand hD p _ (hh.trans (width_ge hD h j)) test w hw,?_⟩
    rw [embedding_length]
    exact ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
      le_trans (by omega) (Nat.le_mul_of_pos_right _ pos)⟩

end
end ShortGroups.Parameter.Compiled
