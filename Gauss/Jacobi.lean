import Gauss.Products

/-!
Jacobi's cubic identity by a finite telescoping recurrence.

Write Pₙ = ∏ (1 − uʳ), 1 ≤ r ≤ n. The finitely supported coefficients are
  B(n,k) = (-1)ᵏ u^(k(k+1)/2) P₂ₙ₊₁ / (Pₙ₋ₖ Pₙ₊ₖ₊₁)    for k ≤ n.
The sum of (2k+1) B(n,k) equals Pₙ². Each Pⱼ tends to P ≠ 0, so its
reciprocals stay bounded and dominated convergence finishes the proof.
-/

open Filter Topology Finset
noncomputable section
namespace Gauss.Products
namespace FiniteCubic

variable {u : ℂ}

private theorem part_succ (u : ℂ) (n : ℕ) :
    part u (n+1) = part u n * (1 - u^(n+1)) := prod_range_succ _ _

private theorem factor_ne (hu : ‖u‖ < 1) (k : ℕ) : 1 - u^(k+1) ≠ 0 := by
  intro h
  have hn := pow_lt_one₀ (norm_nonneg u) hu (Nat.succ_ne_zero k)
  rw [← norm_pow, ← sub_eq_zero.mp h, norm_one] at hn
  exact lt_irrefl _ hn

private theorem part_inv (hu : ‖u‖ < 1) (k : ℕ) :
    (1-u^(k+1)) * (part u (k+1))⁻¹ = (part u k)⁻¹ := by
  rw [part_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ (factor_ne hu k), mul_one]

private theorem tri_succ (k : ℕ) : triangle (k+1) = triangle k + (k+1) := by
  have h : 2 * triangle (k+1) = (k+1)*(k+1+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  have h' : 2 * triangle k = k*(k+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  ring_nf at h h' ⊢
  omega

private def mono (u : ℂ) (k : ℕ) := (-1 : ℂ)^k * u^(triangle k)

private theorem mono_succ (u : ℂ) (k : ℕ) :
    mono u (k+1) = -u^(k+1) * mono u k := by
  rw [mono, mono, tri_succ, pow_add, pow_succ (-1 : ℂ)]
  ring

def B (u : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n then
    mono u k * part u (2*n+1) * (part u (n-k))⁻¹ * (part u (n+1+k))⁻¹
  else 0

/-- A common denominator for the two adjacent levels. -/
private def T (u : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n+1 then
    mono u k * part u (2*n+1) * (part u (n+1-k))⁻¹ * (part u (n+2+k))⁻¹
  else 0

private theorem b0 (hu : ‖u‖ < 1) (n k : ℕ) :
    B u n k = (1-u^(n+1-k))*(1-u^(n+2+k)) * T u n k := by
  by_cases hk : k ≤ n
  · rw [B, if_pos hk, T, if_pos (by omega : k ≤ n+1)]
    rw [show n+1-k = (n-k)+1 by omega, show n+2+k = (n+1+k)+1 by omega]
    conv_lhs =>
      rw [← part_inv hu (n-k), ← part_inv hu (n+1+k)]
    ring
  · simp [B, hk, show n+1-k = 0 by omega]

private theorem b1 (u : ℂ) (n k : ℕ) (hk : k ≤ n+1) :
    B u (n+1) k = (1-(u^(n+1))^2) * (1-u^(n+1-k)*u^(n+2+k)) * T u n k := by
  rw [B, if_pos hk, T, if_pos hk, show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
  rw [part_succ u (2*n+1+1), part_succ u (2*n+1), ← pow_mul, ← pow_add,
    show (n+1)*2 = 2*n+1+1 by omega, show n+1-k+(n+2+k) = 2*n+1+1+1 by omega]
  ring

private theorem t_succ (hu : ‖u‖ < 1) (n k : ℕ) (hk : k ≤ n) :
    (1 - u^(n+2+(k+1))) * T u n (k+1) =
    -u^(k+1) * (1-u^(n+1-k)) * T u n k := by
  rw [T, if_pos (by omega : k+1 ≤ n+1), T, if_pos (by omega : k ≤ n+1), mono_succ,
    show n+1-(k+1) = n-k by omega, show n+1-k = n-k+1 by omega,
    show n+2+(k+1) = n+2+k+1 by omega]
  conv_lhs =>
    rw [← mul_assoc, mul_comm (1 - u^(n+2+k+1)), mul_assoc, part_inv hu]
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_right_comm _ (1-u^(n-k+1)),
      mul_right_comm _ (1-u^(n-k+1)), mul_assoc _ (1-u^(n-k+1)), part_inv hu]

def weight (k : ℕ) : ℂ := 2*k+1

private def boundary (u : ℂ) (n k : ℕ) :=
  let Q := u^(n+1)
  let a := u^(n+1-k)
  let b := u^(n+2+k)
  let w := weight k
  ((w-2)*Q*(1-a) - w*(Q^2-a)) * ((1-b) * T u n k)

private theorem boundary_zero (u : ℂ) (n : ℕ) : boundary u n 0 = 0 := by
  simp only [boundary, weight, Nat.cast_zero, Nat.sub_zero]
  ring

private theorem boundary_end (u : ℂ) (n : ℕ) : boundary u n (n+2) = 0 := by
  simp [boundary, T]

private theorem boundary_next (hu : ‖u‖ < 1) (n k : ℕ) (hk : k ≤ n+1) :
    boundary u n (k+1) =
    (weight k * ((u^(n+1))^2-u^(n+2+k)) -
      (weight k+2)*u^(n+1)*(1-u^(n+2+k))) * (1-u^(n+1-k)) * T u n k := by
  by_cases hm : k ≤ n
  · simp only [boundary, t_succ hu n k hm, show weight (k+1) = weight k + 2 by
      unfold weight; push_cast; ring]
    have h₁ : u^(k+1) * u^(n+1-(k+1)) = u^(n+1) := by
      rw [← pow_add, show k+1+(n+1-(k+1)) = n+1 by omega]
    have h₂ : u^(k+1) * u^(n+1) = u^(n+2+k) := by
      rw [← pow_add, show k+1+(n+1) = n+2+k by omega]
    rw [← h₂]
    linear_combination
      ((weight k*u^(n+1) - (weight k+2)) * (1 - u^(n+1-k)) * T u n k) * h₁
  · obtain rfl : k = n+1 := by omega
    rw [boundary_end]
    simp

private theorem telescoping (hu : ‖u‖ < 1) (n k : ℕ) (hk : k ≤ n+1) :
    weight k * B u (n+1) k - (1-u^(n+1))^2 * (weight k * B u n k) =
    boundary u n k - boundary u n (k+1) := by
  rw [b1 u n k hk, b0 hu, boundary_next hu n k hk]
  unfold boundary
  ring

theorem finite_identity (hu : ‖u‖ < 1) (n : ℕ) :
    ∑ k ∈ range (n+1), weight k * B u n k = (part u n)^2 := by
  induction n with
  | zero =>
    have h := factor_ne hu 0
    simp [weight, B, mono, triangle, part, mul_inv_cancel₀ (show 1-u ≠ 0 by simpa using h)]
  | succ n ih =>
    have h := sum_congr (s₁ := range (n+2)) rfl (fun k hk ↦
      telescoping hu n k (by rw [mem_range] at hk; omega))
    rw [sum_range_sub', boundary_zero, boundary_end, sum_sub_distrib, ← mul_sum,
      sum_range_succ (fun k ↦ weight k * B u n k), ih] at h
    have hz : B u n (n+1) = 0 := by simp [B]
    rw [hz, mul_zero, add_zero, sub_zero, sub_eq_zero] at h
    rw [h, part_succ]
    ring

theorem product_ne (hu : ‖u‖ < 1) : P u ≠ 0 := by
  unfold P
  simp only [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -(u^(n+1)))
    (fun k ↦ factor_ne hu k) ?_
  simp only [norm_neg, norm_pow]
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg u) hu)

private theorem norm_mono (u : ℂ) (k : ℕ) :
    ‖weight k * mono u k‖ = ‖term u k‖ := by
  have h : weight k * mono u k = term u k := by unfold weight mono term; ring
  rw [h]

theorem summable_term (hu : ‖u‖ < 1) : Summable (fun k ↦ ‖term u k‖) := by
  have hs : Summable (fun k : ℕ ↦ (2*k+1 : ℝ) * ‖u‖^k) := by
    have hg := summable_geometric_of_lt_one (norm_nonneg u) hu
    have hx : Summable (fun k : ℕ ↦ (k : ℝ) * ‖u‖^k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖‖u‖‖ < 1 by simpa using hu)
    simpa only [add_mul, one_mul, mul_assoc] using (hx.mul_left 2).add hg
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ hs
  intro k
  have hk : k ≤ triangle k := by
    unfold triangle
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    cases k <;> nlinarith
  have hw : ‖(2 * k + 1 : ℂ)‖ = 2 * k + 1 := by
    rw [show (2*k+1 : ℂ) = ↑(2*k+1 : ℝ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hw]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hu.le hk) (by positivity)

private theorem coeff_limit (hu : ‖u‖ < 1) (k : ℕ) :
    Tendsto (fun n ↦ weight k * B u n k) atTop (𝓝 (term u k / P u)) := by
  have hl := part_limit hu
  have hn := product_ne hu
  have h₁ : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2*n+1 by omega) tendsto_id
  have h₂ : Tendsto (fun n : ℕ ↦ n+1+k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ n+1+k by omega) tendsto_id
  have ht := ((((hl.comp h₁).const_mul (mono u k)).mul
    ((hl.inv₀ hn).comp (tendsto_sub_atTop_nat k))).mul ((hl.inv₀ hn).comp h₂)).const_mul (weight k)
  rw [show weight k * (mono u k * P u * (P u)⁻¹ * (P u)⁻¹) = term u k / P u by
    unfold weight mono term; field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop k] with n hn'
  simp only [B, if_pos hn', Function.comp_apply]

private theorem coeff_bound (hu : ‖u‖ < 1) :
    ∃ C : ℝ, ∀ n k : ℕ, ‖weight k * B u n k‖ ≤ ‖term u k‖ * C := by
  obtain ⟨A,hA⟩ := (part_limit hu).norm.bddAbove_range
  obtain ⟨D,hD⟩ := ((part_limit hu).inv₀ (product_ne hu)).norm.bddAbove_range
  have h₁ (n : ℕ) : ‖part u n‖ ≤ A := hA (Set.mem_range_self n)
  have h₂ (n : ℕ) : ‖(part u n)⁻¹‖ ≤ D := hD (Set.mem_range_self n)
  have hA0 := (norm_nonneg _).trans (h₁ 0)
  have hD0 := (norm_nonneg _).trans (h₂ 0)
  refine ⟨A*D*D, fun n k ↦ ?_⟩
  by_cases hk : k ≤ n
  · rw [B, if_pos hk, ← mul_assoc, ← mul_assoc, ← mul_assoc, norm_mul, norm_mul, norm_mul,
      norm_mono, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _))
      (h₂ _) (norm_nonneg _) (by positivity)) (h₂ _) (norm_nonneg _) (by positivity)
  · rw [B, if_neg hk, mul_zero, norm_zero]
    positivity

theorem limit_sum (hu : ‖u‖ < 1) : ∑' k, term u k = P u ^ 3 := by
  obtain ⟨C,hC⟩ := coeff_bound hu
  have ht := tendsto_tsum_of_dominated_convergence (f := fun n k ↦ weight k * B u n k)
    ((summable_term hu).mul_right C) (coeff_limit hu) (Eventually.of_forall hC)
  have hfin (n : ℕ) : ∑' k, weight k * B u n k = (part u n)^2 := by
    rw [← finite_identity hu n]
    apply tsum_eq_sum
    intro k hk
    simp only [mem_range] at hk
    rw [B, if_neg (by omega : ¬ k ≤ n), mul_zero]
  simp_rw [hfin, tsum_div_const] at ht
  have h := (div_eq_iff (product_ne hu)).mp (tendsto_nhds_unique ht ((part_limit hu).pow 2))
  simpa only [pow_succ (P u) 2] using h

end FiniteCubic

/-- Jacobi's cubic product identity on the whole open unit disk. -/
theorem jacobi {u : ℂ} (hu : ‖u‖ < 1) : Jacobi u := by
  unfold Jacobi
  rw [← FiniteCubic.limit_sum hu]
  exact (FiniteCubic.summable_term hu).of_norm.hasSum.tendsto_sum_nat

end Gauss.Products
