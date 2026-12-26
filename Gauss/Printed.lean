import Gauss.Transcription
/-! Read through state 30 using only the transition norms printed on the page.
This separate short induction avoids assuming a unit on the unwritten line. -/
namespace Gauss.Reconstruction.Printed
open Gauss.Descent Gauss.Ledger
variable {alt : Bool} {i : ℕ}

/-- The arithmetic rules and the convention fixing all output signs. -/
structure Chain (T V : ℕ → Triple) (D : ℕ → ℤ) : Prop where
  start : T 1 = ⟨3,-1,0⟩
  step : ∀ i, 1 ≤ i → i ≤ 29 → Step (T i) (T (i+1)) (V i) (D i)
  positive : ∀ i, 1 ≤ i → i ≤ 29 → 0 < (T (i+1)).a

/-- The supplied data. 26 is allowed to be any norm below 84. -/
def Column (T : ℕ → Triple) : Prop :=
  |norm 41 (T 26)| < 84 ∧
  ∀ i, 1 ≤ i → i ≤ 29 → i ≠ 25 → |norm 41 (T (i+1))| = (record false (i+1)).M

/-- Agreement covers each factor, each signed divisor, and the 30 states, excluding the unit. -/
def Reads (alt : Bool) (T V : ℕ → Triple) (D : ℕ → ℤ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 29 →
    T i = (record alt i).t ∧ V i = (record alt i).v ∧
    D i = (record alt i).d ∧ T (i+1) = (record alt (i+1)).t

variable {T V : ℕ → Triple} {D : ℕ → ℤ}

theorem exists_reading (alt : Bool) :
    Chain (fun i => (record alt i).t) (fun i => (record alt i).v) (fun i => (record alt i).d) ∧
    Column (fun i => (record alt i).t) := by
  refine ⟨⟨by cases alt <;> decide, fun i hi hj => (checked alt hi (by omega : i ≤ 30)).link,
    fun i hi hj => (checked alt hi (by omega : i ≤ 30)).positive⟩, by cases alt <;> decide, ?_⟩
  intro i hi hj h
  exact (checked alt hi (by omega : i ≤ 30)).output.trans (same_norm alt (by omega))

theorem recover_prefix (h : Chain T V D) {n : ℕ} (hn : n ≤ 30)
    (hnorm : ∀ i, 1 ≤ i → i < n → |norm 41 (T (i+1))| = (record alt (i+1)).M)
    (hi : 1 ≤ i) (hj : i ≤ n) : T i = (record alt i).t := by
  induction i, hi using Nat.le_induction with
  | base => exact h.start.trans (by cases alt <;> decide)
  | succ i hi ih =>
    have hs := h.step i hi (by omega)
    rw [ih (by omega)] at hs
    exact (recover alt hi (by omega) hs (h.positive i hi (by omega)) (hnorm i hi hj)).2.2

theorem unique_reading (h : Chain T V D)
    (hnorm : ∀ i, 1 ≤ i → i ≤ 29 → |norm 41 (T (i+1))| = (record alt (i+1)).M) :
    Reads alt T V D := by
  intro i hi hj
  have hx := recover_prefix (alt := alt) h (le_refl 30)
    (fun j ha hb => hnorm j ha (by omega)) hi (by omega)
  have hs := h.step i hi hj
  rw [hx] at hs
  exact ⟨hx,recover alt hi (by omega : i ≤ 30) hs (h.positive i hi hj) (hnorm i hi hj)⟩

/-- Main identification theorem for the incomplete norm column. -/
theorem two_readings (h : Chain T V D) (hc : Column T) :
    Reads false T V D ∨ Reads true T V D := by
  have hx : T 25 = alt25.t := by
    have H := recover_prefix (alt := false) h (by decide : 25 ≤ 30)
      (fun j ha hb => hc.2 j ha (by omega) (by omega)) (by decide : 1 ≤ 25)
      (le_refl 25)
    exact H.trans (by decide)
  have hs := h.step 25 (by decide) (by decide)
  rw [hx] at hs
  have hz : |norm 41 (T (26+1))| = 56 :=
    (hc.2 26 (by decide) (by decide) (by decide)).trans (by decide)
  have hm := missing_norm hs (h.positive 25 (by decide) (by decide)) hc.1
    (h.step 26 (by decide) (by decide)) hz
  rcases hm with hm|hm
  · left
    apply unique_reading h
    intro i hi hj
    by_cases he : i = 25
    · subst i; exact hm.trans (by decide)
    exact hc.2 i hi hj he
  · right
    apply unique_reading h
    intro i hi hj
    by_cases he : i = 25
    · subst i; exact hm.trans (by decide)
    rw [same_norm true (by omega)]
    exact hc.2 i hi hj he


theorem through_thirty (h : Chain T V D) (hc : Column T) :
    T 30 = (record false 30).t ∧ V 29 = Ending.l ∧ |D 29| = 2 := by
  rcases two_readings h hc with h|h <;>
    rw [(h 29 (by decide) (by decide)).2.2.2,
        (h 29 (by decide) (by decide)).2.1, (h 29 (by decide) (by decide)).2.2.1] <;> decide

end Gauss.Reconstruction.Printed
