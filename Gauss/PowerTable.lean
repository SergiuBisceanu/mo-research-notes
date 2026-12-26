import Gauss.Bridge

/-!
The power table in Proposition 2. All three rational quotients exist
from the first positive power on. The two errors in the limit curve
are evaluated on the same sequence of integer triples.
-/
namespace Gauss.Bridge
open Descent Filter Topology Limit
noncomputable section

private theorem scaled_square (m : ℤ) {s : ℝ} (hs : 1 ≤ s) :
    (m : ℝ) * s = 0 ∨ 1 ≤ ((m : ℝ) * s)^2 := by
  by_cases hm : m = 0
  · left; simp [hm]
  right
  have h : (1 : ℝ) ≤ (m : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ m^2 by
      rcases lt_or_gt_of_ne hm with h | h <;> nlinarith)
  rw [mul_pow]
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hs)

/-- If one coordinate vanishes, the other two contribute at least one
to the squared modulus of a complex conjugate. -/
private theorem two_terms {u v : ℝ} (hu : u = 0 ∨ 1 ≤ u^2) (hv : v = 0 ∨ 1 ≤ v^2)
    (ht : 1 < u + v) : 1 ≤ u^2 + v^2 - u*v := by
  rcases hu with rfl | hu
  · nlinarith
  rcases hv with rfl | hv
  · nlinarith
  nlinarith [sq_nonneg (u-v)]

variable {ν : ℝ} {n : ℤ} {t : Triple}

theorem unit_coefficients (hν : ν^3 = n) (hv : 1 ≤ ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) :
    t.a ≠ 0 ∧ t.b ≠ 0 ∧ t.c ≠ 0 := by
  let x := (t.a : ℝ)
  let y := (t.b : ℝ) * ν
  let z := (t.c : ℝ) * ν^2
  let Q := x^2 + y^2 + z^2 - x*y - y*z - z*x
  have he : (x+y+z)*Q = 1 := by
    have H := congrArg (Int.cast : ℤ → ℝ) hu
    unfold Descent.norm at H
    push_cast at H
    rw [← hν] at H
    unfold Q x y z
    linear_combination H
  have ht : 1 < x+y+z := hη
  have hQ : Q < 1 := by
    by_contra! h
    nlinarith
  have hx : x = 0 ∨ 1 ≤ x^2 := by simpa [x] using scaled_square t.a (s := 1) le_rfl
  have hy : y = 0 ∨ 1 ≤ y^2 := scaled_square t.b hv
  have hz : z = 0 ∨ 1 ≤ z^2 := scaled_square t.c (s := ν^2) (one_le_pow₀ hv)
  unfold Q at hQ
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_⟩
  · have e : x = 0 := by simp [x, ha]
    rw [e] at hQ ht
    linarith [two_terms hy hz (by linarith)]
  · have e : y = 0 := by simp [y, hb]
    rw [e] at hQ ht
    linarith [two_terms hz hx (by linarith)]
  · have e : z = 0 := by simp [z, hc]
    rw [e] at hQ ht
    linarith [two_terms hx hy (by linarith)]

theorem positive_row (hν : ν^3 = n) (hv : 1 ≤ ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) {j : ℕ} (hj : 0 < j) :
    let x := row n t j
    x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.c ≠ 0 := by
  apply unit_coefficients hν hv _ (row_norm hu j)
  rw [row_eval hν]
  exact one_lt_pow₀ hη hj.ne'

/-- The two-coordinate limit set, proved directly on the common rows. -/
theorem error_curve (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) :
    let i := fun k : ℕ => m*k+N
    let err := fun (Q : ℤ → Triple → ℝ) k =>
      error ν (radius (eval ν t) (i k)) (Q n (row n t (i k)))
    clusters (fun k => (err marginal k,err averaged k)) =
      Set.range (fun a : Real.Angle => (g a,h a)) := by
  obtain ⟨hr,φ,hφ,ht⟩ := progression_data hν hi hη hu m N hm
  have he := ht.mono fun _ hk => hk.errors.1
  have hf := ht.mono fun _ hk => hk.errors.2.1
  exact (clusters_congr (EventuallyEq.prodMk he hf)).trans (joint_clusters hr hφ)

end
end Gauss.Bridge
