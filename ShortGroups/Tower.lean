import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! A level records the lengths of surviving words, including the empty word.
The two directions require different information. Encoding a clean word gives
the lower bound. Extracting a word from an arbitrary state gives finiteness. -/

namespace ShortGroups

def width (H j : ℕ) := H * 2^j
def blockSize (H j : ℕ) := 2 ^ width H j + 1

theorem width_succ (H j : ℕ) : width H (j+1) = 2 * width H j := by
  simp only [width, pow_succ]
  ring

theorem large_width (H j : ℕ) (h : 4 ≤ H) : j + 4 ≤ width H j := by
  induction j with
  | zero => simpa [width] using h
  | succ j ih => rw [width_succ]; omega

theorem fragment_length (n : ℕ) (hn : 4 ≤ n) : 2 * n ≤ 2^n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

/-- 'hit t' means the machine first stops at time t. The death test
can be delayed until a whole period, with both delimiters, is visible. -/
structure Tower (hit : ℕ → Prop) where
  H : ℕ
  height : 4 ≤ H
  period : ℕ
  live : ℕ → ℕ → Prop
  seed : ∀ j, (j = 0 ∨ ∀ t, hit t → width H j < t) →
    live j (2 ^ width H j - 1)
  encode : ∀ j n, live (j+1) n → live j (blockSize H j * n)
  extract : ∀ j n, live j n → ∃ m, live (j+1) m ∧ n ≤ blockSize H j * (m + 6)
  stop : ∀ j t, hit t → t ≤ width H (j+1) → 2 * period ≤ width H (j+1) →
    ∀ n, live (j+1) n → n = 0

namespace Tower

variable {hit : ℕ → Prop} (T : Tower hit)

def boundedAt (j : ℕ) := ∃ B, ∀ n, T.live j n → n ≤ B

theorem descend (j : ℕ) (h : T.boundedAt (j+1)) : T.boundedAt j := by
  obtain ⟨B,hB⟩ := h
  refine ⟨blockSize T.H j * (B+6), fun n hn => ?_⟩
  obtain ⟨m, hm, le⟩ := T.extract j n hn
  exact le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hB m hm) _))

theorem descend_all (j : ℕ) (h : T.boundedAt j) : T.boundedAt 0 := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (T.descend j h)

theorem lift_to_base (j n : ℕ) (h : T.live j n) : ∃ r, T.live 0 r ∧ n ≤ r := by
  induction j generalizing n with
  | zero => exact ⟨n,h,le_rfl⟩
  | succ j ih =>
    obtain ⟨r, hr, hle⟩ := ih _ (T.encode j n h)
    exact ⟨r,hr,le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hle⟩

theorem bounded_iff : T.boundedAt 0 ↔ ∃ t, hit t := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra ht
    obtain ⟨r,hr,le⟩ := T.lift_to_base B _ (T.seed B (Or.inr
      (fun t h => (ht ⟨t,h⟩).elim)))
    have hw := large_width _ B T.height
    have := fragment_length (width T.H B) (by omega)
    have := hB r hr
    omega
  · rintro ⟨t,ht⟩
    let j := t + 2 * T.period
    have h := large_width _ (j+1) T.height
    have h' : t ≤ width T.H (j+1) ∧ 2 * T.period ≤ width T.H (j+1) := by
      unfold j at *
      omega
    exact T.descend_all (j+1) ⟨0,fun n hn => (T.stop j t ht h'.1 h'.2 n hn).le⟩

/-- The last level below the stopping time already supplies enough letters.
At level zero the local stopping test is disabled. -/
theorem long_word (t : ℕ) (first : ∀ s, hit s → t ≤ s) :
    ∃ r, T.live 0 r ∧ t ≤ r := by
  have hex : ∃ j, t ≤ width T.H (j+1) := by
    have := large_width _ (t+1) T.height
    exact ⟨t, by omega⟩
  let j := Nat.find hex
  have bound : t ≤ width T.H (j+1) := Nat.find_spec hex
  have free : j = 0 ∨ ∀ s, hit s → width T.H j < s := by
    by_cases hz : j = 0
    · exact Or.inl hz
    · right
      have hj : j-1 < Nat.find hex := by change j-1 < j; omega
      have prev := Nat.find_min hex hj
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at prev
      exact fun s hs => lt_of_lt_of_le (Nat.lt_of_not_ge prev) (first s hs)
  obtain ⟨r,hr,le⟩ := T.lift_to_base j _ (T.seed j free)
  rw [width_succ] at bound
  have hw := large_width _ j T.height
  exact ⟨r,hr, bound.trans ((fragment_length _ (by omega)).trans le)⟩

end Tower
end ShortGroups
