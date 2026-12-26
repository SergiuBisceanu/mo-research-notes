import Gauss.CubicCriterion

/-!
# The representation criterion without a choice of representation

A determinant comparing two representations of the same prime must vanish
after one sign change. This lets us pass from the representation given by
the Jacobi sum to any representation by the same norm form.
-/

namespace Gauss.Cubic

private lemma determinant_zero {p a b c d : ℤ}
    (h₁ : a ^ 2 + 3 * b ^ 2 = p) (h₂ : c ^ 2 + 3 * d ^ 2 = p)
    (hd : p ∣ a*d - c*b) : a*d - c*b = 0 := by
  have he : (a*c + 3*b*d) ^ 2 + 3*(a*d - c*b) ^ 2 = p ^ 2 := by
    calc
      _ = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := by ring
      _ = p ^ 2 := by rw [h₁, h₂, sq]
  by_contra hn
  have hs := sq_pos_of_ne_zero hn
  have hl := Int.le_of_dvd hs (pow_dvd_pow_of_dvd hd 2)
  linarith [sq_nonneg (a*c + 3*b*d)]

/-- Representations of a prime by X² + 3Y² agree up to the two signs. -/
theorem representation_unique {p : ℕ} [Fact p.Prime] {a b c d : ℤ}
    (h₁ : a ^ 2 + 3 * b ^ 2 = p) (h₂ : c ^ 2 + 3 * d ^ 2 = p) :
    (a = c ∨ a = -c) ∧ (b = d ∨ b = -d) := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have he : (a*d - c*b) * (a*d + c*b) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * h₁ - b ^ 2 * h₂
  have hd : (p : ℤ) ∣ (a*d - c*b) * (a*d + c*b) := ⟨_, he⟩
  have hz : (a*d - c*b) * (a*d + c*b) = 0 := by
    rcases hp.dvd_or_dvd hd with h | h
    · exact mul_eq_zero_of_left (determinant_zero h₁ h₂ h) _
    · have h₂' : (-c) ^ 2 + 3 * d ^ 2 = p := by simpa using h₂
      rw [← sub_neg_eq_add, ← neg_mul] at h ⊢
      exact mul_eq_zero_of_right _ (determinant_zero h₁ h₂' h)
  rw [he] at hz
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp.ne_zero)
  exact ⟨sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith), sq_eq_sq_iff_eq_or_eq_neg.mp hb.symm⟩

/-- Gauss's criterion in the form X² + 27Y². -/
theorem cubic_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p) (h : p % 3 = 1) :
    (∃ x : ZMod p, x ^ 3 = 2) ↔ ∃ a b : ℤ, a ^ 2 + 27 * b ^ 2 = p := by
  obtain ⟨a,b,hn,hc⟩ := split_rep p hp h
  rw [hc]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨a, k, by linear_combination hn⟩
  · rintro ⟨c,d,hd⟩
    have h' : c ^ 2 + 3 * (3*d) ^ 2 = p := by linear_combination hd
    rcases (representation_unique hn h').2 with he | he <;> omega

end Gauss.Cubic
