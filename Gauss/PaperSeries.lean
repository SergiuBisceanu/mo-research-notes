import Gauss.PaperProducts
import Gauss.Absolute

/-!
# Symmetric summation and the two parts of Euler's row formula

The harmonic part converges in order. Only the Lambert part is
summed unconditionally. The omitted origin is explicit in the
statements for symmetric rows, squares and discs.
-/

namespace Gauss.Products
noncomputable section
open Real Filter Topology Finset

theorem paired_weight {z : ℂ} (hz : IsPrimitiveRoot z 3) (r : ℤ) :
    (z^r + z^(-r))/2 = (wt r.natAbs : ℂ) := by
  obtain ⟨k, rfl|rfl⟩ := Int.eq_nat_or_neg r
  · rw [Int.natAbs_natCast, zpow_natCast, pair_weight hz]
    ring
  · rw [Int.natAbs_neg, Int.natAbs_natCast, neg_neg, add_comm, zpow_natCast, pair_weight hz]
    ring

theorem double_weight (r : ℕ) : 2 * wt r = 3 * (if 3 ∣ r then 1 else 0) - 1 := by
  unfold wt
  split <;> norm_num

theorem weight_prefix (n : ℕ) :
    ∑ i ∈ range n, 2 * wt (i+1) = -((n % 3 : ℕ) : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, double_weight]
    split
    next hd => rw [show n%3 = 2 by omega, show (n+1)%3 = 0 by omega]; norm_num
    next hd => rw [show (n+1)%3 = n%3+1 by omega]; push_cast; ring

theorem euler_row (r : ℕ) (hr : 0 < r) :
    (∑' m : ℤ, 1 / ((m : ℝ)^2 + 3 * (r : ℝ)^2)) =
      π / (√3 * r) * ((1 + nome^(3*r)) / (1 - nome^(3*r))) := by
  have he : exp (-2*π*(√3 * r)) = nome^(3*r) := by
    rw [nome, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring_nf
    norm_num
  have h := line_formula (show 0 < √3 * (r : ℝ) by positivity)
  rw [he, add_comm _ (1 : ℝ)] at h
  simpa only [line, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h

/-- Prefixes of the sum of wᵣ/r. -/
def harmonicRows (N : ℕ) := ∑ i ∈ range N, wt (i+1) / (i+1 : ℝ)

theorem harmonic_three (n : ℕ) :
    harmonicRows (3*n) = ((harmonic n : ℝ) - harmonic (3*n))/2 := by
  induction n with
  | zero => simp [harmonicRows, harmonic]
  | succ n ih =>
    have h₁ : wt (3*n+1) = -1/2 := if_neg (by omega)
    have h₂ : wt (3*n+2) = -1/2 := if_neg (by omega)
    have h₃ : wt (3*n+3) = 1 := if_pos (by omega)
    rw [show 3*(n+1) = 3*n+3 by omega]
    simp only [harmonicRows, harmonic, sum_range_succ] at ih ⊢
    rw [h₁,h₂,h₃]
    push_cast at ih ⊢
    rw [ih]
    field_simp
    ring

private theorem rows_split (u : ℝ) (N : ℕ) :
    rows u N = harmonicRows N + 2 * ∑ i ∈ range N, wt (i+1) * lambert u (i+1) := by
  rw [rows, harmonicRows, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [row]
  push_cast
  ring

private theorem triples_atTop : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ 3*n by omega) tendsto_id

/-- The absolutely convergent second series, with its weight. -/
theorem weighted_lambert {u : ℝ} (hu : 0 < u) (hl : u < 1) :
    HasSum (fun i : ℕ => wt (i+1) * lambert u (i+1)) (log (P u / P (u^3)) / 2) := by
  have hs : Summable (fun i : ℕ => wt (i+1) * lambert u (i+1)) := by
    apply Summable.of_norm_bounded (lambert_sum hu hl).summable.norm
    intro i
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold wt
    split <;> norm_num
  have ht := ((rows_triple_limit hu hl).sub (harmonic_limit.div_const 2)).div_const 2
  rw [Real.log_div (product_pos hu hl).ne' (positive_power_product hu hl (by decide : 3 ≠ 0)).ne']
  have he := hs.hasSum
  rw [← tendsto_nhds_unique (he.tendsto_sum_nat.comp triples_atTop)
    (show Tendsto (fun n : ℕ => ∑ i ∈ range (3*n), wt (i+1) * lambert u (i+1))
      atTop (𝓝 ((log (P u) - log (P (u^3))) / 2)) from by
      convert ht using 2
      · rw [rows_split, harmonic_three]
        ring
      · ring)]
  exact he

theorem harmonic_rows_limit :
    Tendsto harmonicRows atTop (𝓝 (-log 3 / 2)) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have ht := (rows_limit hq hl).sub ((weighted_lambert hq hl).tendsto_sum_nat.const_mul 2)
  rw [Real.log_div (product_pos hq hl).ne' (positive_power_product hq hl (by decide : 3 ≠ 0)).ne'] at ht
  convert ht using 2
  · rw [rows_split]
    ring
  · ring

theorem paired_splitting (N : ℕ) :
    lattice N = π^2/3 + 2*π/√3 * harmonicRows N +
      4*π/√3 * ∑ i ∈ range N, wt (i+1) * lambert (nome^3) (i+1) := by
  rw [lattice_euler (q:=nome) rfl, eulerRows, rows_split]
  ring

theorem series_splitting :
    result = π^2/3 + 2*π/√3 * (-log 3 / 2) +
      4*π/√3 * ∑' i : ℕ, wt (i+1) * lambert (nome^3) (i+1) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have hs := (weighted_lambert (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide : 3 ≠ 0))).summable
  apply tendsto_nhds_unique paired_limit
  apply (((harmonic_rows_limit.const_mul (2*π/√3)).const_add (π^2/3)).add
    (hs.tendsto_sum_tsum_nat.const_mul (4*π/√3))).congr
  exact fun N => (paired_splitting N).symm

/-- The actual weighted finite column agrees with its paired real version
throughout the closed half-line of exponents. -/
theorem finite_column {z : ℂ} (hz : IsPrimitiveRoot z 3) (m : ℤ) (s : ℝ) (N : ℕ) :
    (∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), weighted z s (m,r)) = ↑(partColumn m s N) := by
  induction N with
  | zero => simp [partColumn, weighted, mass, axis]
  | succ N ih =>
    have hI : Icc (-↑(N+1 : ℕ) : ℤ) ↑(N+1 : ℕ) =
        insert (↑(N+1 : ℕ)) (insert (-↑(N+1 : ℕ)) (Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, ← add_assoc]
    have he : weighted z s (m,↑(N+1 : ℕ)) + weighted z s (m,-↑(N+1 : ℕ)) =
        ↑(2 * wt (N+1) * (ray m N)^s : ℝ) := by
      simp only [weighted, mass, Int.cast_neg, neg_sq, ← add_mul, zpow_natCast,
        pair_weight hz, ray, Complex.ofReal_mul, Complex.ofReal_ofNat]
      push_cast
      rfl
    simp only [he, partColumn, sum_range_succ, ← Complex.ofReal_add]
    ring_nf

theorem finite_column_bound {z : ℂ} (hz : IsPrimitiveRoot z 3) (m : ℤ)
    {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    ‖∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), weighted z s (m,r)‖ ≤
      1 / (m : ℝ)^2 + 2 / ((m : ℝ)^2 + 3) := by
  rw [finite_column hz, Complex.norm_real]
  simpa [majorant,axis,ray,div_eq_mul_inv] using part_bound hs m N

/-- Uniform convergence in s ≥ 1, for each fixed m. -/
theorem uniform_column (m : ℤ) :
    TendstoUniformlyOn (fun N s => partColumn m s N) (column m) atTop (Set.Ici 1) := by
  let f (i : ℕ) (s : ℝ) := 2 * wt (i+1) * ray m i ^ s
  have ht : TendstoUniformlyOn (fun N s => ∑ i ∈ range N, f i s)
      (fun s => ∑' i, f i s) atTop (Set.Ici 1) := by
    refine tendstoUniformlyOn_tsum_nat
      (((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).mul_left 2) ?_
    intro i s hs
    change 1 ≤ s at hs
    have hu : 0 < ray m i := by unfold ray; positivity
    have hl : ray m i ≤ 1 := by
      apply (one_div_le_one_div_of_le one_pos (by
        nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α:=ℝ) i])).trans
      norm_num
    have he : ray m i ^ s ≤ ray m i := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hu hl hs
    have hw : |2 * wt (i+1)| ≤ 2 := by unfold wt; split <;> norm_num
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    refine mul_le_mul hw (he.trans ?_) (by positivity) (by norm_num)
    unfold ray
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [sq_nonneg (m:ℝ),sq_nonneg ((i:ℝ)+1)]
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with n hn s hs
  rw [column, partColumn, dist_add_left]
  exact hn s hs

/-- The inner sum omits m = 0 only on the middle row. -/
def puncturedRows (z : ℂ) (N : ℕ) :=
  ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), ∑' m : ℤ,
    if (m,r) = (0,0) then 0 else z^r / ((m : ℂ)^2 + 3*(r : ℂ)^2)

theorem puncturedRows_eq (z : ℂ) : puncturedRows z = complexRows z := by
  funext N
  refine sum_congr rfl fun r _ => tsum_congr fun m => ?_
  split
  next h => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp [summand]
  rfl

def square (z : ℂ) (N : ℕ) :=
  let edge := Icc (-(N : ℤ)) (N : ℤ)
  ∑ p ∈ (edge ×ˢ edge).erase (0,0), summand z p.2 p.1

theorem square_eq (z : ℂ) : square z = truncation z (fun N _ => N) := by
  funext N
  unfold square
  dsimp only
  rw [sum_erase_eq_sub (by simp), sum_product]
  simp [truncation, complexCol, summand]

/-- c = 1 gives discs in index coordinates, c = 3 gives discs
in the physical lattice with row separation √3. -/
def disc (c : ℕ) (z : ℂ) (N : ℕ) :=
  let edge := Icc (-(N : ℤ)) (N : ℤ)
  let d := (edge ×ˢ edge).filter fun p => p.1.natAbs^2 + c*p.2.natAbs^2 ≤ N^2
  ∑ p ∈ d.erase (0,0), summand z p.2 p.1

private def height (c N : ℕ) (m : ℤ) := Nat.sqrt ((N^2 - m.natAbs^2) / c)

private theorem edge_iff (N : ℕ) (m : ℤ) :
    m ∈ Icc (-(N : ℤ)) (N : ℤ) ↔ m.natAbs ≤ N := by rw [mem_Icc]; omega

private theorem disc_eq {c : ℕ} (hc : 0 < c) (z : ℂ) : disc c z = truncation z (height c) := by
  funext N
  unfold disc
  dsimp only
  rw [sum_erase_eq_sub (by simp), show summand z 0 0 = 0 by simp [summand], sub_zero,
    sum_filter, sum_product]
  refine sum_congr rfl fun m hm => ?_
  have hN := Nat.pow_le_pow_left ((edge_iff N m).mp hm) 2
  have hh : height c N m ≤ N := by
    have hu := Nat.sqrt_le_sqrt ((Nat.div_le_self (N^2 - m.natAbs^2) c).trans (Nat.sub_le _ _))
    simpa [height, sq, Nat.sqrt_eq] using hu
  dsimp only
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext r
  have hr : r.natAbs ≤ height c N m ↔ m.natAbs^2 + c*r.natAbs^2 ≤ N^2 := by
    rw [height, Nat.le_sqrt, ← sq, Nat.le_div_iff_mul_le hc, mul_comm (r.natAbs^2) c]
    omega
  rw [mem_filter, edge_iff, edge_iff, ← hr]
  exact and_iff_right_of_imp (fun h => h.trans hh)

theorem disc_convergence {z : ℂ} (hz : IsPrimitiveRoot z 3) {c : ℕ} (hc : 0 < c) :
    Tendsto (disc c z) atTop (𝓝 (result : ℂ)) := by
  rw [disc_eq hc]
  apply truncation_limit hz
  intro m
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (m.natAbs^2 + b^2*c)] with N hN
  rw [height,Nat.le_sqrt,← sq,Nat.le_div_iff_mul_le hc]
  have h : N ≤ N^2 := by nlinarith
  omega

/-- The absolutely convergent remainder in the paper's q notation. -/
theorem lambert_at_nome :
    HasSum (fun i : ℕ => wt (i+1) * nome^(3*(i+1)) /
      ((i+1 : ℝ) * (1 - nome^(3*(i+1))))) (log (P (nome^3) / P (nome^9))/2) := by
  obtain ⟨hq,hl⟩ := nome_bounds
  have ht := weighted_lambert (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide : 3 ≠ 0))
  rw [← pow_mul, show 3*3 = 9 by decide] at ht
  apply ht.congr_fun
  intro i
  rw [lambert, pow_mul, Nat.cast_add, Nat.cast_one, mul_div_assoc]

/-- Uniform column convergence before suppressing the imaginary part. -/
theorem uniform_complex_column {z : ℂ} (hz : IsPrimitiveRoot z 3) (m : ℤ) :
    TendstoUniformlyOn
      (fun (N : ℕ) s => ∑ r ∈ Icc (-(N : ℤ)) (N : ℤ), weighted z s (m,r))
      (fun s => (column m s : ℂ)) atTop (Set.Ici 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform_column m) ε hε] with n hn s hs
  rw [finite_column hz,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
  exact hn s hs

/-- A square in the same coordinates as the diagram, with |√3 r| ≤ N. -/
def physicalSquare (z : ℂ) (N : ℕ) :=
  let H := discHeight N 0
  let box := Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(H:ℤ)) (H:ℤ)
  ∑ p ∈ box.erase (0,0), summand z p.2 p.1

theorem physical_height (N : ℕ) (r : ℤ) :
    r.natAbs ≤ discHeight N 0 ↔ |√3 * (r : ℝ)| ≤ N := by
  have he := in_disc N 0 r
  simp only [Int.natAbs_zero, zero_le, true_and, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at he
  rw [he, ← sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg (α:=ℝ) N), sq_abs, mul_pow,
    Real.sq_sqrt (by norm_num)]
  rw [← Nat.cast_le (α := ℝ)]
  simp [sq_abs]

theorem physical_square_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (physicalSquare z) atTop (𝓝 (result : ℂ)) := by
  apply (truncation_limit hz (height := fun N _ => discHeight N 0) (fun _ => height_grows 0)).congr
  intro N
  unfold physicalSquare
  dsimp only
  rw [sum_erase_eq_sub (by simp),sum_product]
  simp [truncation, complexCol, summand]

/-- Theorem 1 with all cutoffs expressed as punctured sums. -/
theorem theorem_one {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    let S : ℂ := ↑(2*π/(3*√3) * log ((1+alpha+alpha^2) / (3 : ℝ)^(1/4 : ℝ)) : ℝ)
    Tendsto (puncturedRows z) atTop (𝓝 S) ∧ Tendsto (square z) atTop (𝓝 S) ∧
      Tendsto (disc 1 z) atTop (𝓝 S) ∧ Tendsto (physicalSquare z) atTop (𝓝 S) ∧
      Tendsto (disc 3 z) atTop (𝓝 S) := by
  rw [puncturedRows_eq, square_eq]
  exact ⟨symmetric_limit hz, square_limit hz, disc_convergence hz (by decide),
    physical_square_limit hz, disc_convergence hz (by decide)⟩

theorem equation_four_value :
    result = -2*π/√3 * log (√3 * nome ^ (1/4 : ℝ) * (P (nome^9) / P (nome^3))) :=
  Complex.ofReal_injective (tendsto_nhds_unique gauss (equation_four zeta_primitive))

end
end Gauss.Products
