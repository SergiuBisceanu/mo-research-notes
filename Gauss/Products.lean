import Mathlib

/-!
The product argument. The two classical identities are explicit hypotheses.
This file proves the dissection in finite blocks and then passes to the limit.
-/
open Filter Finset Topology
noncomputable section
namespace Gauss.Products

def part {K : Type*} [CommRing K] (u : K) (N : ℕ) :=
  ∏ k ∈ range N, (1 - u^(k+1))

def P {K : Type*} [CommRing K] [TopologicalSpace K] (u : K) :=
  ∏' k : ℕ, (1 - u^(k+1))

private theorem summable_sub {K : Type*} [NormedField K] {u : K} (hu : ‖u‖ < 1) :
    Summable (fun k : ℕ ↦ ‖-(u^(k+1))‖) := by
  simp only [norm_neg, norm_pow]
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_norm_lt_one (by simpa using hu))

theorem part_limit {K : Type*} [NormedField K] [CompleteSpace K] {u : K} (hu : ‖u‖ < 1) :
    Tendsto (part u) atTop (𝓝 (P u)) := by
  have hm : Multipliable (fun k : ℕ ↦ 1 - u^(k+1)) := by
    simp only [sub_eq_add_neg]
    exact multipliable_one_add_of_summable (f := fun k : ℕ ↦ -(u^(k+1))) (summable_sub hu)
  exact hm.hasProd.tendsto_prod_nat

theorem product_pos {u : ℝ} (hu : 0 < u) (hu' : u < 1) : 0 < P u := by
  have hn : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hu]
  have hs : ∀ k : ℕ, 0 < 1 - u^(k+1) :=
    fun k ↦ sub_pos.mpr (pow_lt_one₀ hu.le hu' (Nat.succ_ne_zero k))
  have hnn : 0 ≤ P u := ge_of_tendsto (part_limit hn)
    (Eventually.of_forall fun _ ↦ prod_nonneg (fun k _ ↦ (hs k).le))
  apply hnn.lt_of_ne
  symm
  unfold P
  simp only [sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable
    (fun k ↦ by simpa [sub_eq_add_neg] using (hs k).ne') (summable_sub hn)

theorem product_cast {u : ℝ} (hu : 0 < u) (hu' : u < 1) : P (u : ℂ) = P u := by
  have hn : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hu]
  apply tendsto_nhds_unique (part_limit (by rwa [Complex.norm_real]))
  have h := (Complex.continuous_ofReal.tendsto _).comp (part_limit hn)
  simpa [Function.comp_def, part] using h

private theorem triple_limit : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ show n ≤ 3*n by omega) tendsto_id

def triangle (k : ℕ) := k * (k+1) / 2

def term (u : ℂ) (k : ℕ) := (-1 : ℂ)^k * (2*k+1) * u^(triangle k)

/-- The cubic series identity at an individual argument. -/
def Jacobi (u : ℂ) : Prop :=
  Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, term u k) atTop (𝓝 (P u ^ 3))

private theorem triangle_double (k : ℕ) : 2 * triangle k = k * (k+1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

theorem triangle_middle (k : ℕ) : triangle (3*k+1) = 1 + 9 * triangle k := by
  have h := triangle_double (3*k+1)
  have h' := triangle_double k
  ring_nf at h h' ⊢
  omega

theorem triangle_outer (k : ℕ) :
    3 ∣ triangle (3*k) ∧ 3 ∣ triangle (3*k+2) := by
  have h := triangle_double (3*k)
  have h' := triangle_double (3*k+2)
  ring_nf at h h' ⊢
  omega

private theorem term_fixed {z : ℂ} (hz : z^3 = 1) (u : ℂ) {k : ℕ} (h : 3 ∣ triangle k) :
    term (z*u) k = term u k := by
  obtain ⟨j,hj⟩ := h
  unfold term
  rw [mul_pow, hj, pow_mul z, hz, one_pow, one_mul]

private theorem term_middle (z u : ℂ) (hz : z^3 = 1) (k : ℕ) :
    term (z*u) (3*k+1) = -3*z*u * term (u^9) k := by
  unfold term
  rw [triangle_middle, pow_add, pow_add, pow_mul, pow_mul]
  have h9 : z^9 = 1 := by rw [show 9 = 3*3 by rfl, pow_mul, hz, one_pow]
  rw [mul_pow z u 9, h9, one_mul]
  push_cast
  norm_num
  ring

theorem dissection_finite {z : ℂ} (hz : z^3 = 1) (u : ℂ) (n : ℕ) :
    (∑ k ∈ range (3*n), term (z*u) k) =
    (∑ k ∈ range (3*n), term u k) +
      (3*(1-z)*u) * ∑ k ∈ range n, term (u^9) k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : term u (3*n+1) = -3*1*u * term (u^9) n := by
      simpa only [one_mul] using term_middle 1 u (by simp) n
    rw [show 3*(n+1) = 3*n+2+1 by omega]
    simp only [sum_range_succ, ih, term_middle z u hz, hm,
      term_fixed hz u (triangle_outer n).1, term_fixed hz u (triangle_outer n).2]
    ring

theorem dissection {u z : ℂ} (hz : z^3 = 1) (hu : Jacobi u) (hzq : Jacobi (z*u))
    (h9 : Jacobi (u^9)) : P (z*u)^3 = P u ^ 3 + 3*(1-z)*u * P (u^9)^3 := by
  apply tendsto_nhds_unique (hzq.comp triple_limit)
  apply Tendsto.congr (fun n ↦ (dissection_finite hz u n).symm)
  exact (hu.comp triple_limit).add (tendsto_const_nhds.mul h9)

private theorem root_relation {z : ℂ} (hz : IsPrimitiveRoot z 3) : z^2 + z + 1 = 0 := by
  simpa [Polynomial.IsRoot, Polynomial.cyclotomic_three] using
    hz.isRoot_cyclotomic (by decide)

private def factor (z u : ℂ) (k : ℕ) :=
  (1-u^k) * (1-(z*u)^k) * (1-(z^2*u)^k)

private theorem factor_first {z : ℂ} (hz : IsPrimitiveRoot z 3) (u : ℂ) (k : ℕ) :
    factor z u (3*k+1) = 1 - (u^3)^(3*k+1) := by
  have h : z^(3*k+1) = z := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul, pow_one]
  unfold factor
  rw [mul_pow z, mul_pow (z^2), ← pow_mul z, Nat.mul_comm 2, pow_mul z, h, ← pow_mul,
    Nat.mul_comm 3, pow_mul]
  linear_combination
    (1-u^(3*k+1)) * (u^(3*k+1))^2 * hz.pow_eq_one -
    (1-u^(3*k+1)) * u^(3*k+1) * (root_relation hz)

private theorem factor_second {z : ℂ} (hz : IsPrimitiveRoot z 3) (u : ℂ) (k : ℕ) :
    factor z u (3*k+2) = 1 - (u^3)^(3*k+2) := by
  have h : z^(3*k+2) = z^2 := by rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  have h' : (z^2)^(3*k+2) = z := by
    rw [← pow_mul, Nat.mul_comm 2, pow_mul, h, ← pow_mul, show 2*2 = 3+1 by rfl, pow_add,
      hz.pow_eq_one, one_mul, pow_one]
  unfold factor
  rw [mul_pow z, mul_pow (z^2), h, h', ← pow_mul u, Nat.mul_comm 3 (3*k+2), pow_mul]
  linear_combination
    (1-u^(3*k+2)) * (u^(3*k+2))^2 * hz.pow_eq_one -
    (1-u^(3*k+2)) * u^(3*k+2) * (root_relation hz)

private theorem factor_third {z : ℂ} (hz : IsPrimitiveRoot z 3) (u : ℂ) (k : ℕ) :
    factor z u (3*k+3) = (1 - (u^3)^(k+1))^3 := by
  have h : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  unfold factor
  rw [show 3*k+3 = 3*(k+1) by omega, pow_mul u, pow_mul (z*u), pow_mul (z^2*u),
    mul_pow z, mul_pow (z^2), hz.pow_eq_one, h, one_mul]
  ring

theorem twist_finite {z : ℂ} (hz : IsPrimitiveRoot z 3) (u : ℂ) (n : ℕ) :
    part u (3*n) * part (z*u) (3*n) * part (z^2*u) (3*n) * part (u^9) n =
      part (u^3) (3*n) * part (u^3) n ^ 3 := by
  unfold part
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  change (∏ k ∈ range (3*n), factor z u (k+1)) * _ = _
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (u^3)^(3*n+3) = (u^9)^(n+1) := by
      rw [← pow_mul, ← pow_mul, show 3*(3*n+3) = 9*(n+1) by omega]
    rw [show 3*(n+1) = 3*n+2+1 by omega]
    simp only [prod_range_succ, factor_first hz, factor_second hz, factor_third hz, h]
    linear_combination
      ((1 - (u ^ 3) ^ (3*n+1)) * (1 - (u ^ 3) ^ (3*n+2)) *
      (1 - (u ^ 3) ^ (n+1))^3 * (1 - (u ^ 9) ^ (n+1))) * ih

theorem twist {u z : ℂ} (hz : IsPrimitiveRoot z 3) (hu : ‖u‖ < 1) :
    P u * P (z*u) * P (z^2*u) * P (u^9) = P (u^3)^4 := by
  have h3 : ‖u^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
  have h9 : ‖u^9‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
  have h1 : ‖z*u‖ < 1 := by rwa [norm_mul, hz.norm'_eq_one (by decide), one_mul]
  have h2 : ‖z^2*u‖ < 1 := by rwa [norm_mul, norm_pow, hz.norm'_eq_one (by decide), one_pow, one_mul]
  apply tendsto_nhds_unique (((((part_limit hu).comp triple_limit).mul
    ((part_limit h1).comp triple_limit)).mul ((part_limit h2).comp triple_limit)).mul (part_limit h9))
  apply Tendsto.congr (fun n ↦ (twist_finite hz u n).symm)
  rw [show P (u ^ 3) ^ 4 = P (u^3) * P (u^3)^3 by ring]
  exact ((part_limit h3).comp triple_limit).mul ((part_limit h3).pow 3)

private theorem multiply_twists {A C q z : ℂ} (hz : IsPrimitiveRoot z 3) :
    (A^3 + 3*(1-z)*q*C^3) * (A^3 + 3*(1-z^2)*q*C^3) =
      A^6 + 9*A^3*q*C^3 + 27*(q*C^3)^2 := by
  linear_combination 9*(q*C^3)^2 * hz.pow_eq_one -
    (3*A^3*q*C^3 + 9*(q*C^3)^2) * root_relation hz

private theorem cubic_algebra {A B C D E q z : ℂ} (hA : A ≠ 0) (hz : IsPrimitiveRoot z 3)
    (hD : D^3 = A^3 + 3*(1-z)*q*C^3) (hE : E^3 = A^3 + 3*(1-z^2)*q*C^3)
    (ht : A*D*E*C = B^4) (hr : A^12 = 27*q*B^12) :
    (A^3 + 9*q*C^3)^3 = 2*A^9 := by
  have ht' : A^3 * C^3 * (D^3 * E^3) = B^12 := by
    calc
      _ = (A*D*E*C)^3 := by ring
      _ = _ := by rw [ht]; ring
  rw [hD, hE, multiply_twists hz] at ht'
  apply mul_left_cancel₀ (pow_ne_zero 3 hA)
  linear_combination 27*q * ht' - hr

/-- Gauss's reciprocal identity at the required argument, raised to the twelfth power. -/
def Reciprocal (q : ℝ) : Prop := P q ^ 12 = 27 * q * P (q^3) ^ 12

def x (q : ℝ) := 9 * q * (P (q^9) / P q)^3

/-- Only the cubic series at four points and the reciprocal identity are needed. -/
theorem cubic {q : ℝ} {z : ℂ} (hq : 0 < q) (hq' : q < 1) (hz : IsPrimitiveRoot z 3)
    (hj : Jacobi q) (h₁ : Jacobi (z*q)) (h₂ : Jacobi (z^2*q)) (h₉ : Jacobi ((q : ℂ)^9))
    (hr : Reciprocal q) : (1 + x q)^3 = 2 := by
  have hn : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have h3 := product_cast (pow_pos hq 3) (pow_lt_one₀ hq.le hq' (by decide : 3 ≠ 0))
  have h9 := product_cast (pow_pos hq 9) (pow_lt_one₀ hq.le hq' (by decide : 9 ≠ 0))
  rw [Complex.ofReal_pow] at h3 h9
  have ha := (product_pos hq hq').ne'
  have ha' : P (q : ℂ) ≠ 0 := by rw [product_cast hq hq']; exact Complex.ofReal_ne_zero.mpr ha
  have hr' : P (q : ℂ)^12 = 27 * (q : ℂ) * P ((q : ℂ)^3)^12 := by
    rw [product_cast hq hq', h3]
    unfold Reciprocal at hr
    exact_mod_cast hr
  have hz2 : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hc := cubic_algebra ha' hz (dissection hz.pow_eq_one hj h₁ h₉)
    (dissection hz2 hj h₂ h₉) (twist hz hn) hr'
  rw [product_cast hq hq', h9] at hc
  have hc' : (P q ^ 3 + 9*q*P (q^9)^3)^3 = 2*P q ^ 9 := by exact_mod_cast hc
  unfold x
  field_simp
  linear_combination hc'

open Real

def lambert (u : ℝ) (r : ℕ) := u^r / (r * (1 - u^r))

/-- The absolutely convergent remainder in the row sums. -/
theorem lambert_sum {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    HasSum (fun n : ℕ ↦ lambert u (n+1)) (-log (P u)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦ u^((p.1+1)*(p.2+1)) / (p.2+1 : ℝ)
  have hg := summable_geometric_of_lt_one hu.le hu'
  have hn : 0 ≤ (fun n : ℕ ↦ u^n) := fun i ↦ (pow_pos hu i).le
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le (fun p ↦ by unfold f; positivity) ?_ (hg.mul_of_nonneg hg hn hn)
    rintro ⟨i,j⟩
    simp only [f, ← pow_add]
    exact (div_le_self (by positivity) (by simp)).trans
      (pow_le_pow_of_le_one hu.le hu'.le (by nlinarith))
  have hs : HasSum (fun i : ℕ ↦ -log (1-u^(i+1))) (∑' p, f p) := by
    apply hf.hasSum.prod_fiberwise
    intro i
    simp only [f, pow_mul]
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (pow_pos hu _)]
    exact pow_lt_one₀ hu.le hu' (Nat.succ_ne_zero i)
  have hp : (∑' p, f p) = -log (P u) := by
    apply tendsto_nhds_unique hs.tendsto_sum_nat
    have hu'' : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hu]
    apply Tendsto.congr _ (((part_limit hu'').log (product_pos hu hu').ne').neg)
    intro n
    unfold part
    rw [Real.log_prod, sum_neg_distrib]
    intro i _
    exact (sub_pos.mpr (pow_lt_one₀ hu.le hu' (Nat.succ_ne_zero i))).ne'
  rw [← hp]
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hf.hasSum).prod_fiberwise
  intro i
  have hg' := (hasSum_geometric_of_lt_one (pow_pos hu (i+1)).le
    (pow_lt_one₀ hu.le hu' (Nat.succ_ne_zero i))).mul_left (u^(i+1))
  have hg'' := hg'.div_const (i+1 : ℝ)
  change HasSum (fun j : ℕ ↦ u^((j+1)*(i+1)) / (i+1 : ℝ)) (lambert u (i+1))
  convert hg'' using 1
  · funext j
    rw [Nat.mul_comm (j+1), pow_mul, pow_succ']
  · unfold lambert
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring

def wt (r : ℕ) : ℝ := if 3 ∣ r then 1 else -1/2

def row (u : ℝ) (r : ℕ) := (r : ℝ)⁻¹ + 2 * lambert u r

def rows (u : ℝ) (N : ℕ) := ∑ k ∈ range N, wt (k+1) * row u (k+1)

private theorem row_three (u : ℝ) (r : ℕ) : 3 * row u (3*r) = row (u^3) r := by
  unfold row lambert
  push_cast
  rw [pow_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem finite_rows (u : ℝ) (N : ℕ) :
    rows u (3*N) =
    ((∑ k ∈ range N, row (u^3) (k+1)) - (∑ k ∈ range (3*N), row u (k+1))) / 2 := by
  unfold rows
  induction N with
  | zero => simp
  | succ n ih =>
    have h1 : wt (3*n+1) = -1/2 := if_neg (by omega)
    have h2 : wt (3*n+2) = -1/2 := if_neg (by omega)
    have h3 : wt (3*n+3) = 1 := if_pos (by omega)
    have h := row_three u (n+1)
    rw [show 3*(n+1) = 3*n+3 by omega] at h ⊢
    simp only [sum_range_succ, ih, h1, h2, h3]
    linear_combination h/2

private theorem row_total (u : ℝ) (n : ℕ) :
    (∑ k ∈ range n, row u (k+1)) =
      (harmonic n : ℝ) + 2 * ∑ k ∈ range n, lambert u (k+1) := by
  simp only [row, sum_add_distrib, ← mul_sum, harmonic]
  push_cast
  rfl

theorem harmonic_limit : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - harmonic (3*n))
    atTop (𝓝 (-log 3)) := by
  have ht := ((Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp triple_limit)).sub_const (log 3))
  rw [sub_self, zero_sub] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) (by positivity)]
  ring

theorem rows_triple_limit {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n : ℕ ↦ rows u (3*n)) atTop (𝓝 (-log 3 / 2 + log (P u) - log (P (u^3)))) := by
  have h := (lambert_sum hu hu').tendsto_sum_nat.comp triple_limit
  have h3 := (lambert_sum (pow_pos hu 3) (pow_lt_one₀ hu.le hu' (by decide : 3 ≠ 0))).tendsto_sum_nat
  have hsum := ((harmonic_limit.div_const 2).add h3).sub h
  rw [show -log 3 / 2 + -log (P (u^3)) - -log (P u) =
    -log 3 / 2 + log (P u) - log (P (u^3)) by ring] at hsum
  apply Tendsto.congr _ hsum
  intro n
  simp only [Function.comp_apply, finite_rows, row_total]
  ring

theorem rows_limit {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (rows u) atTop (𝓝 (-log 3 / 2 + log (P u) - log (P (u^3)))) := by
  have hr : Tendsto (fun n : ℕ ↦ row u (n+1)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ ↦ ((n+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    have h₂ := (lambert_sum hu hu').summable.tendsto_atTop_zero.const_mul 2
    simpa only [zero_add, mul_zero] using h₁.add h₂
  let L := -log 3 / 2 + log (P u) - log (P (u^3))
  have h := rows_triple_limit hu hu'
  have h₁ : Tendsto (fun n : ℕ ↦ rows u (3*n+1)) atTop (𝓝 L) := by
    have t := h.add ((hr.comp triple_limit).const_mul (-1/2))
    rw [mul_zero, add_zero] at t
    apply Tendsto.congr _ t
    intro n
    have hw : wt (3*n+1) = -1/2 := if_neg (by omega)
    simp only [Function.comp_apply, rows, sum_range_succ, hw]
  have h₂ : Tendsto (fun n : ℕ ↦ rows u (3*n+2)) atTop (𝓝 L) := by
    have t := h₁.add ((hr.comp ((tendsto_add_atTop_nat 1).comp triple_limit)).const_mul (-1/2))
    rw [mul_zero, add_zero] at t
    apply Tendsto.congr _ t
    intro n
    have hw : wt (3*n+2) = -1/2 := if_neg (by omega)
    simp only [Function.comp_apply, rows, sum_range_succ, hw]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h₁ ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h₂ ε hε
  refine ⟨3*(N+M+K), ?_⟩
  intro n hn
  rcases (show n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega) with he|he|he
  · rw [he]; exact hN _ (by omega)
  · rw [he]; exact hM _ (by omega)
  · rw [he]; exact hK _ (by omega)

theorem log_identity {q α : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hr : Reciprocal q) (hc : 1 + x q = α) (ha : α^3 = 2) :
    log ((1 + α + α^2) / (3 : ℝ)^(1/4 : ℝ)) =
      -3/2 * log 3 - 3/4 * log q + 3 * log (P (q^3)) - 3 * log (P (q^9)) := by
  have hA := product_pos hq hq'
  have hB := product_pos (pow_pos hq 3) (pow_lt_one₀ hq.le hq' (by decide : 3 ≠ 0))
  have hC := product_pos (pow_pos hq 9) (pow_lt_one₀ hq.le hq' (by decide : 9 ≠ 0))
  have hx : 0 < x q := by unfold x; positivity
  have hε : 0 < 1 + α + α^2 := by rw [← hc]; positivity
  have hi : x q * (1 + α + α^2) = 1 := by
    rw [show x q = α - 1 by linarith]
    linarith
  have h1 := congrArg log hi
  rw [Real.log_one, Real.log_mul hx.ne' hε.ne', x, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hq.ne', Real.log_pow, Real.log_div hC.ne' hA.ne',
    show (9 : ℝ) = 3^2 by norm_num, Real.log_pow] at h1
  unfold Reciprocal at hr
  have h2 := congrArg log hr
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hq.ne', Real.log_pow,
    show (27 : ℝ) = 3^3 by norm_num, Real.log_pow] at h2
  rw [Real.log_div hε.ne' (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  norm_num at h1 h2
  linarith

/-- Symmetric rows after Euler's partial-fraction evaluation. -/
def eulerRows (q : ℝ) (N : ℕ) :=
  π^2/3 + 2*π/√3 * rows (q^3) N

theorem lattice_log {q α : ℝ} {z : ℂ} (hq : q = exp (-2*π/√3)) (ha : α^3 = 2)
    (hz : IsPrimitiveRoot z 3) (hj : Jacobi q) (h₁ : Jacobi (z*q))
    (h₂ : Jacobi (z^2*q)) (h₉ : Jacobi ((q : ℂ)^9)) (hr : Reciprocal q) :
    Tendsto (eulerRows q) atTop
      (𝓝 (2*π/(3*√3) * log ((1+α+α^2) / (3 : ℝ)^(1/4 : ℝ)))) := by
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (by positivity)
  have hc : 1 + x q = α :=
    (show Odd 3 by decide).strictMono_pow.injective ((cubic hq0 hq1 hz hj h₁ h₂ h₉ hr).trans ha.symm)
  have hl := log_identity hq0 hq1 hr hc ha
  have hlog : log q = -2*π/√3 := by rw [hq, Real.log_exp]
  rw [hlog] at hl
  have hs := ((rows_limit (pow_pos hq0 3) (pow_lt_one₀ hq0.le hq1 (by decide : 3 ≠ 0))).const_mul
    (2*π/√3)).const_add (π^2/3)
  rw [← pow_mul, show 3*3 = 9 by rfl] at hs
  convert hs using 2
  rw [hl]
  have h3 : 0 < √3 := by positivity
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring


theorem pair_weight {z : ℂ} (hz : IsPrimitiveRoot z 3) (r : ℕ) :
    z^r + z^(-(r : ℤ)) = 2 * (wt r : ℂ) := by
  have h : z⁻¹ = z^2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hz.pow_eq_one)
  rw [zpow_neg, zpow_natCast, ← inv_pow, h]
  have h₂ : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  by_cases hr : 3 ∣ r
  · rw [wt, if_pos hr]
    obtain ⟨k, rfl⟩ := hr
    rw [pow_mul z, pow_mul (z^2), hz.pow_eq_one, h₂]
    norm_num
  rw [wt, if_neg hr]
  push_cast
  rcases (show r = 3*(r/3)+1 ∨ r = 3*(r/3)+2 by omega) with he|he
  · rw [he, pow_add, pow_add, pow_mul z, pow_mul (z^2), hz.pow_eq_one, h₂, one_pow]
    linear_combination root_relation hz
  · rw [he, pow_add, pow_add, pow_mul z, pow_mul (z^2), hz.pow_eq_one, h₂, one_pow]
    linear_combination root_relation hz + z * hz.pow_eq_one

def line (a : ℝ) := ∑' m : ℤ, 1 / ((m : ℝ)^2 + a^2)

theorem line_summable (a : ℝ) : Summable (fun m : ℤ ↦ 1 / ((m : ℝ)^2 + a^2)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have h : Summable (fun n : ℕ ↦ 1 / ((n : ℝ)^2 + a^2)) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable)
    · intro n; positivity
    · intro n
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using And.intro h h

theorem line_pair (a : ℝ) :
    line a = 1 / a^2 + 2 * ∑' n : ℕ, 1 / (((n : ℝ) + 1)^2 + a^2) := by
  unfold line
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat _ (line_summable a),
    tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ 1 / (((m : ℤ) : ℝ)^2 + a^2))]
  · simp [two_mul]
  · intro n; simp

theorem line_zero : line 0 = π^2/3 := by
  have h := hasSum_zeta_two.summable.tsum_eq_zero_add.symm.trans hasSum_zeta_two.tsum_eq
  rw [line_pair]
  norm_num at h ⊢
  linarith

open Complex in
theorem line_formula {a : ℝ} (ha : 0 < a) :
    line a = π / a * ((Real.exp (-2*π*a) + 1)/(1-Real.exp (-2*π*a))) := by
  have hi : (a : ℂ) * I ∈ Complex.integerComplement :=
    Complex.UpperHalfPlane.coe_mem_integerComplement ⟨(a : ℂ)*I, by simpa using ha⟩
  have ht (n : ℕ) : cotTerm ((a : ℂ)*I) n = (-2*(a : ℂ)*I) *
      ↑(1 / (((n : ℝ)+1)^2 + a^2) : ℝ) := by
    rw [cotTerm_identity hi]
    have h : ((a : ℂ)*I + (n+1)) * ((a : ℂ)*I - (n+1)) = - (((n : ℂ)+1)^2 + (a : ℂ)^2) := by
      linear_combination (a : ℂ)^2 * I_sq
    rw [h]
    push_cast
    rw [div_neg]
    ring
  have h := cot_series_rep' hi
  change _ = ∑' n : ℕ, cotTerm ((a : ℂ)*I) n at h
  simp_rw [ht, tsum_mul_left] at h
  have hE : Complex.exp (2 * π * I * ((a : ℂ) * I)) = ↑(Real.exp (-2*π*a)) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * π * (a : ℂ)) * I_sq
  rw [Complex.cot_pi_eq_exp_ratio, hE] at h
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he : 1 - (Real.exp (-2*π*a) : ℂ) ≠ 0 := by
    have hlt : Real.exp (-2*π*a) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) ha)
    exact_mod_cast (sub_pos.mpr hlt).ne'
  apply Complex.ofReal_injective
  rw [line_pair, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  push_cast at h ⊢
  field_simp [I_ne_zero] at h ⊢
  ring_nf at h ⊢
  rw [I_sq] at h
  linear_combination -h

theorem positive_row {q : ℝ} (hq : q = exp (-2*π/√3)) {r : ℕ} (hr : 0 < r) :
    line (√3*r) = π/√3 * row (q^3) r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : 0 < √3 := by positivity
  have h : (q^3)^r = exp (-2*π*(√3*r)) := by
    rw [hq, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring_nf
    norm_num
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) hs
  have hn := (sub_pos.mpr (pow_lt_one₀ (pow_pos hq0 3).le
    (pow_lt_one₀ hq0.le hq1 (by decide : 3 ≠ 0)) hr.ne')).ne'
  rw [line_formula (by positivity), ← h]
  unfold row lambert
  field_simp
  ring

/-- Symmetric rows. Pairing ±r gives the real multiplier 2 wt(r).
The term at the origin is zero under the convention 1/0 = 0. -/
def lattice (N : ℕ) :=
  (∑' m : ℤ, 1 / (m : ℝ)^2) +
  ∑ k ∈ range N, 2 * wt (k+1) *
    ∑' m : ℤ, 1 / ((m : ℝ)^2 + 3 * ((k : ℝ)+1)^2)

theorem lattice_euler {q : ℝ} (hq : q = exp (-2*π/√3)) : lattice = eulerRows q := by
  funext N
  unfold lattice eulerRows rows
  rw [← line_zero, mul_sum]
  congr 1
  · simp [line]
  apply sum_congr rfl
  intro k _
  have h : (∑' m : ℤ, 1 / ((m : ℝ)^2 + 3 * ((k : ℝ)+1)^2)) = line (√3*(k+1 : ℕ)) := by
    unfold line
    simp [mul_pow, Real.sq_sqrt]
  rw [h, positive_row hq (Nat.succ_pos k)]
  ring

/-- Gauss's paired lattice series, conditional only on the classical product identities. -/
theorem lattice_value {q α : ℝ} {z : ℂ} (hq : q = exp (-2*π/√3)) (ha : α^3 = 2)
    (hz : IsPrimitiveRoot z 3) (hj : Jacobi q) (h₁ : Jacobi (z*q))
    (h₂ : Jacobi (z^2*q)) (h₉ : Jacobi ((q : ℂ)^9)) (hr : Reciprocal q) :
    Tendsto lattice atTop
      (𝓝 (2*π/(3*√3) * log ((1+α+α^2) / (3 : ℝ)^(1/4 : ℝ)))) := by
  rw [lattice_euler hq]
  exact lattice_log hq ha hz hj h₁ h₂ h₉ hr

end Gauss.Products
