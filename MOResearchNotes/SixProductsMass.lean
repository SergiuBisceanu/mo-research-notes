import MOResearchNotes.SixProductsCounts

/-! The divisor involution and the ramified factor at 3 convert Humbert's
factorized mass into the divisor sum of the theorem. -/

namespace MOResearchNotes.SixProducts
open Finset

private theorem residue_three (a : ℕ) : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega

theorem chi3_mul (a b : ℕ) : chi3 (a*b) = chi3 a * chi3 b := by
  unfold chi3
  rw [Nat.mul_mod]
  rcases residue_three a with ha | ha | ha <;>
    rcases residue_three b with hb | hb | hb <;> simp [ha,hb]

private theorem chi3_sq {d : ℕ} (h : ¬ 3 ∣ d) : chi3 d ^ 2 = 1 := by
  have hn := mt Nat.dvd_of_mod_eq_zero h
  rcases residue_three d with hd | hd | hd <;> simp_all [chi3]

private theorem flip_sum (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ d ∈ n.divisors, f d (n/d)) = ∑ d ∈ n.divisors, f (n/d) d := by
  rw [← Nat.sum_div_divisors n (fun d => f d (n/d))]
  exact sum_congr rfl fun d hd => by
    obtain ⟨hd',hn⟩ := Nat.mem_divisors.mp hd
    rw [Nat.div_div_self hd' hn]

private theorem omit_ramified (v m : ℕ) (hm : ¬3 ∣ m) (f : ℕ → ℚ) :
    (∑ d ∈ (3^v*m).divisors, f d * chi3 d) = ∑ d ∈ m.divisors, f d * chi3 d := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hn0 : 3^v*m ≠ 0 := mul_ne_zero (by positivity) hm0
  refine (sum_subset (Nat.divisors_subset_of_dvd hn0 (dvd_mul_left m (3^v))) ?_).symm
  intro d hd hdm
  have hdvd : 3 ∣ d := by
    by_contra h3
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right v
    exact hdm (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left (Nat.mem_divisors.mp hd).1,hm0⟩)
  simp [chi3, Nat.mod_eq_zero_of_dvd hdvd]

/-- The factor on the right of equation (6), with natural-number cofactors. -/
def factorizedMass (v m : ℕ) : ℚ :=
  ((3 : ℚ)^(v+1) - chi3 m) / 2 * ∑ d ∈ m.divisors, (m/d : ℕ) * (chi3 d : ℚ)

theorem mainTerm_factorized (v m : ℕ) (hm : ¬3 ∣ m) :
    mainTerm (3^v*m) = factorizedMass v m := by
  let n := 3^v*m
  let S : ℚ := ∑ d ∈ m.divisors, (m/d : ℕ) * (chi3 d : ℚ)
  have first : (∑ d ∈ n.divisors, (d : ℚ) * chi3 (n/d)) = (3:ℚ)^v * S := by
    rw [flip_sum n (fun d k => (d : ℚ) * chi3 k),
      omit_ramified v m hm (fun d => (n/d : ℕ))]
    unfold S
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    dsimp [n]
    rw [Nat.mul_div_assoc _ (Nat.mem_divisors.mp hd).1]
    push_cast
    ring
  have second : (∑ d ∈ n.divisors, (d : ℚ) * chi3 d) = chi3 m * S := by
    rw [omit_ramified v m hm (fun d => (d : ℚ))]
    unfold S
    rw [flip_sum m (fun d _ => (d : ℚ) * chi3 d), Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    obtain ⟨hmul,_⟩ := Nat.mem_divisors.mp hd
    have hchi : chi3 (m/d) = chi3 m * chi3 d := by
      have hh := chi3_mul (m/d) d
      rw [Nat.div_mul_cancel hmul] at hh
      rw [hh]
      have hsq := chi3_sq (fun h => hm (dvd_trans h hmul))
      calc chi3 (m/d) = chi3 (m/d) * (chi3 d ^ 2) := by rw [hsq,mul_one]
           _ = _ := by ring
    rw [hchi]
    push_cast
    ring
  change (∑ d ∈ n.divisors, (d : ℚ) * (3 * chi3 (n/d) - chi3 d)) / 2 =
    ((3:ℚ)^(v+1)-chi3 m)/2 * S
  have split : (∑ d ∈ n.divisors, (d : ℚ) * (3 * chi3 (n/d) - chi3 d)) =
      3 * (∑ d ∈ n.divisors, (d : ℚ) * chi3 (n/d)) - ∑ d ∈ n.divisors, (d : ℚ) * chi3 d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro _ _; ring
  rw [split,first,second,pow_succ]
  ring

/-- The arithmetic consequence of the two pole computations after cancelling
π². Here μ is the projective special linear group mass. -/
theorem mass_of_residue (v m : ℕ) (hm : ¬3 ∣ m) (μ : ℚ)
    (residue : μ / 2 * (4 / (3 * ((3 : ℚ)^v * m))) =
      (1 / 6) * (1 - chi3 m / (3 : ℚ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℚ) / d) :
    6 * μ = mainTerm (3^v*m) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have hco : (∑ d ∈ m.divisors, (m/d : ℕ) * (chi3 d : ℚ)) =
      (m : ℚ) * ∑ d ∈ m.divisors, (chi3 d : ℚ) / d := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hdiv hd0]
    ring
  rw [mainTerm_factorized v m hm, factorizedMass, hco, pow_succ]
  rw [pow_succ] at residue
  linear_combination (norm := (field_simp [hmQ]; ring)) (9 * (3 : ℚ)^v * m) * residue

/-- This exposes the two remaining inputs separately: the index comparison
for the chamber and the common residue of the Epstein and Euler series. -/
theorem chamber_mass_of_residue (v m : ℕ) (hm : ¬3 ∣ m) (μ : ℚ)
    (indices : (chamberSix (3^v*m) : ℚ) = 36 * μ)
    (residue : μ / 2 * (4 / (3 * ((3 : ℚ)^v * m))) =
      (1 / 6) * (1 - chi3 m / (3 : ℚ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℚ) / d) :
    (chamberSix (3^v*m) : ℚ) = 6 * mainTerm (3^v*m) := by
  linarith [mass_of_residue v m hm μ residue]

end MOResearchNotes.SixProducts
