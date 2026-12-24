import MOResearchNotes.SixProductsMass

/-! Mordell's ternary correction by sorting Selling's parameters.
For determinant n we group the reduced forms [A,±2B,C] by |B|. -/
namespace MOResearchNotes.SixProductsMordell

def ternary (a b c : ℕ) := a*b+a*c+b*c

/-- In a reduced unsigned form [A,2B,C] we have 2B ≤ A ≤ C.
Its Selling parameters are (B,A-B,C-B). -/
theorem reduced_coordinates {A B C : ℕ} (hB : 2*B ≤ A) (hC : A ≤ C) :
    B ≤ A-B ∧ A-B ≤ C-B ∧ B+(A-B) = A ∧ B+(C-B) = C ∧
    ternary B (A-B) (C-B) + B^2 = A*C := by
  have ha : B+(A-B)=A := by omega
  have hc : B+(C-B)=C := by omega
  refine ⟨by omega, by omega, ha, hc, ?_⟩
  conv_rhs => rw [← ha, ← hc]
  simp only [ternary]
  ring

theorem selling_coordinates {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    2*a ≤ a+b ∧ a+b ≤ a+c ∧ (a+b)-a=b ∧ (a+c)-a=c ∧
    (a+b)*(a+c) = ternary a b c + a^2 := by
  exact ⟨by omega, by omega, by omega, by omega, by unfold ternary; ring⟩

theorem selling_bound {a b c n : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hn : 0 < n) (he : ternary a b c = n) : a ≤ n ∧ b ≤ n ∧ c ≤ n := by
  have hb : 1 ≤ b := by
    by_contra! h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ternary, ha, hb] at he
    omega
  have := Nat.mul_le_mul_right c hb
  simp only [Nat.one_mul] at this
  unfold ternary at he
  omega

/-- Six times the total Hurwitz weight of the sign choices for a sorted triple.
The diagonal square lattice contributes 3 and the hexagonal lattice contributes 2. -/
def weight (a b c : ℕ) :=
  if a ≤ b ∧ b ≤ c then
    if a = 0 then (if b = c then 3 else 6)
    else if a = b ∧ b = c then 2
    else if a = b ∨ b = c then 6 else 12
  else 0

def cube (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1), f a b c

private theorem swap₁₂ (n) (f : ℕ → ℕ → ℕ → ℕ) :
    cube n (fun a b c => f b a c) = cube n f := by
  unfold cube
  rw [Finset.sum_comm]

private theorem swap₂₃ (n) (f : ℕ → ℕ → ℕ → ℕ) :
    cube n (fun a b c => f a c b) = cube n f := by
  unfold cube
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

private theorem cube_add (n) (f g : ℕ → ℕ → ℕ → ℕ) :
    cube n (fun a b c => f a b c + g a b c) = cube n f + cube n g := by
  simp [cube, Finset.sum_add_distrib]

private theorem cube_scale (n k) (f : ℕ → ℕ → ℕ → ℕ) :
    cube n (fun a b c => k * f a b c) = k * cube n f := by
  simp [cube, Finset.mul_sum]

private def symmSum (f : ℕ → ℕ → ℕ → ℕ) (a b c : ℕ) :=
  f a b c + f b a c + f a c b + f c a b + f b c a + f c b a

private theorem cube_symm (n) (f : ℕ → ℕ → ℕ → ℕ) :
    cube n (symmSum f) = 6*cube n f := by
  have h₁ := swap₁₂ n f
  have h₂ := swap₂₃ n f
  have h₃ := swap₂₃ n (fun a b c => f b a c)
  have h₄ := swap₁₂ n (fun a b c => f a c b)
  have h₅ := swap₁₂ n (fun a b c => f c a b)
  unfold symmSum
  simp only [cube_add]
  rw [h₅, h₃, h₄, h₁, h₂]
  omega

private def formWeight (n a b c : ℕ) :=
  if ternary a b c = n then weight a b c else 0

/-- The factor 6 clears the classical 1/2 and 1/3 weights.
The two coordinate lemmas identify this finite sum with reduced binary forms:
a positive determinant forces each nonzero Selling coordinate to be at most n. -/
def sixHurwitz (n : ℕ) := cube n (formWeight n)

private def pos (n a b c : ℕ) :=
  if 0 < a ∧ 0 < b ∧ 0 < c ∧ ternary a b c = n then 1 else 0

private def face (n a b c : ℕ) :=
  if a = 0 ∧ b*c = n then 1 else 0

private def multiplicity (a b c : ℕ) :=
  12 * (if 0 < a ∧ 0 < b ∧ 0 < c then 1 else 0) +
    6 * ((if a=0 then 1 else 0) + (if b=0 then 1 else 0) + (if c=0 then 1 else 0))

private theorem sorted_weight (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    symmSum weight a b c = multiplicity a b c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hbc
  cases a <;> cases j <;> cases k <;>
    simp (disch := omega) only [symmSum, weight, multiplicity, if_pos, if_neg, true_or, or_true, true_and, and_true] <;> norm_num

private theorem raw_weight (a b c : ℕ) : symmSum weight a b c = multiplicity a b c := by
  have swapAB (x y z : ℕ) : symmSum weight x y z = symmSum weight y x z := by
    unfold symmSum; ac_rfl
  have swapBC (x y z : ℕ) : symmSum weight x y z = symmSum weight x z y := by
    unfold symmSum; ac_rfl
  have mAB (x y z : ℕ) : multiplicity x y z = multiplicity y x z := by
    simp [multiplicity, and_left_comm, add_comm, add_left_comm]
  have mBC (x y z : ℕ) : multiplicity x y z = multiplicity x z y := by
    simp [multiplicity, and_comm, add_comm, add_left_comm]
  rcases le_total a b with hab|hba
  · rcases le_total b c with hbc|hcb
    · exact sorted_weight _ _ _ hab hbc
    · rw [swapBC a b c,mBC a b c]
      rcases le_total a c with hac|hca
      · exact sorted_weight _ _ _ hac hcb
      · rw [swapAB a c b,mAB a c b]; exact sorted_weight _ _ _ hca hab
  · rw [swapAB a b c,mAB a b c]
    rcases le_total a c with hac|hca
    · exact sorted_weight _ _ _ hba hac
    · rw [swapBC b a c,mBC b a c]
      rcases le_total b c with hbc|hcb
      · exact sorted_weight _ _ _ hbc hca
      · rw [swapAB b c a,mAB b c a]; exact sorted_weight _ _ _ hcb hba

private theorem pointwise {n : ℕ} (_hn : 0 < n) (a b c : ℕ) :
    symmSum (formWeight n) a b c =
      12 * pos n a b c + 6 * (face n a b c + face n b c a + face n c a b) := by
  have f (x y z : ℕ) : face n x y z =
      if ternary x y z=n then (if x=0 then 1 else 0) else 0 := by
    by_cases h : x=0 <;> simp [face,ternary,h]
  have q0 : ternary b a c = ternary a b c := by unfold ternary; ac_rfl
  have q1 : ternary a c b = ternary a b c := by unfold ternary; ac_rfl
  have q2 : ternary c a b = ternary a b c := by unfold ternary; ac_rfl
  have q3 : ternary b c a = ternary a b c := by unfold ternary; ac_rfl
  have q4 : ternary c b a = ternary a b c := by unfold ternary; ac_rfl
  simp only [symmSum, formWeight, f, pos, q0, q1, q2, q3, q4]
  by_cases h : ternary a b c = n
  · simpa only [h, if_true, and_true, symmSum, multiplicity] using raw_weight a b c
  · simp [h]

/-- At every positive determinant the reduced-form sum is twice the ordered
positive triple count plus three times the number of ordered factorizations. -/
theorem mordell {n : ℕ} (hn : 0 < n) : sixHurwitz n =
    2 * cube n (pos n) + 3 * cube n (face n) := by
  have e : symmSum (formWeight n) = fun a b c =>
      12 * pos n a b c + 6 * (face n a b c + face n b c a + face n c a b) := by
    funext a b c
    exact pointwise hn a b c
  have q := congrArg (cube n) e
  have h₃ := swap₂₃ n (fun a b c => face n b a c)
  have h₄ := swap₁₂ n (fun a b c => face n a c b)
  have h₁ := swap₁₂ n (face n)
  have h₂ := swap₂₃ n (face n)
  simp only [cube_symm, cube_add, cube_scale] at q
  unfold sixHurwitz
  omega

open Finset
open MOResearchNotes.SixProducts

private theorem range_split (n : ℕ) : range (n+1) = insert 0 (Icc 1 n) := by
  ext a
  simp only [mem_range, mem_insert, mem_Icc]
  omega

private theorem cube_positive (n : ℕ) : cube n (pos n) = positiveCount n 3 n := by
  rw [ternary_expansion]
  simp only [cube, range_split, sum_insert (by simp : 0 ∉ Icc 1 n)]
  simp only [pos, lt_irrefl, false_and, if_false, and_false, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro c hc
  have ha' : 0 < a := (mem_Icc.mp ha).1
  have hb' : 0 < b := (mem_Icc.mp hb).1
  have hc' : 0 < c := (mem_Icc.mp hc).1
  simp [ternary, ha', hb', hc']

private theorem cube_face {n : ℕ} (hn : 0 < n) : cube n (face n) = positiveCount n 2 n := by
  simp only [cube, range_split, sum_insert (by simp : 0 ∉ Icc 1 n)]
  simp [face, hn.ne, positiveCount, stratum, prefixPositive, accepts]
  omega

/-- Mordell's formula with the actual positive-triple and divisor counts. -/
theorem six_hurwitz_eq (n : ℕ) (hn : 0 < n) :
    sixHurwitz n = 2 * positiveCount n 3 n + 3*n.divisors.card := by
  rw [mordell hn, cube_positive, cube_face hn, two_count n hn]

/-- The boundary is determined by the ternary problem alone. No
four-variable mass formula is needed for this identity. -/
theorem boundary_count (n : ℕ) (hn : 0 < n) :
    closedCount n = positiveCount n 4 n + 2 * sixHurwitz n := by
  rw [closed_accounting n hn, six_hurwitz_eq n hn]
  ring

/-- In the average of the two counts every face already has the right
weight. Each of the six edges contributes an excess of 1/3 per point. -/
theorem chamber_midpoint (n : ℕ) (hn : 0 < n) :
    3 * (closedCount n + positiveCount n 4 n) = chamberSix n + 12 * n.divisors.card := by
  rw [closed_accounting n hn, chamber_accounting n hn]
  ring

/-- At every n>0, evaluating the Eisenstein Hermitian mass suffices for both
formulas. The Hurwitz number here is computed from reduced forms. -/
theorem formulas_of_hermitian_mass (n : ℕ) (hn : 0 < n)
    (hermitian : (chamberSix n : ℚ) = 6 * mainTerm n) :
    (positiveCount n 4 n : ℚ) = mainTerm n - sixHurwitz n + 2*n.divisors.card ∧
    (closedCount n : ℚ) = mainTerm n + sixHurwitz n + 2*n.divisors.card := by
  have gap := congrArg (Nat.cast : ℕ → ℚ) (boundary_count n hn)
  have mid := congrArg (Nat.cast : ℕ → ℚ) (chamber_midpoint n hn)
  push_cast at gap mid
  constructor <;> linarith

/-- The arithmetic formula for the open and closed chambers from the projective
index comparison and the common residue, with their normalizations exposed. -/
theorem six_products_formula_of_comparisons (v m : ℕ) (hm : ¬3 ∣ m) (μ : ℚ)
    (indices : (chamberSix (3^v*m) : ℚ) = 36 * μ)
    (residue : μ / 2 * (4 / (3 * ((3 : ℚ)^v * m))) =
      (1 / 6) * (1 - chi3 m / (3 : ℚ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℚ) / d) :
    let n := 3^v*m
    (positiveCount n 4 n : ℚ) = mainTerm n - sixHurwitz n + 2*n.divisors.card ∧
    (closedCount n : ℚ) = mainTerm n + sixHurwitz n + 2*n.divisors.card := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at hm)
  exact formulas_of_hermitian_mass _ (by positivity)
    (chamber_mass_of_residue v m hm μ indices residue)

end MOResearchNotes.SixProductsMordell
