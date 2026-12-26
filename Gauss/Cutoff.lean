import Gauss.Lattice

/-! Symmetric column truncations and continuity from above at s = 1.
The three successive doubled weights are -1,-1,2. Their running sum
at index k is -(k % 3). The following two inequalities implement Abel
summation without interchanging an unconditionally divergent double sum. -/
noncomputable section
namespace Gauss.Products
open Filter Topology Finset Real

private theorem wstep (k : ℕ) :
    2 * wt (k+1) = ((k%3 : ℕ) : ℝ) - (((k+1)%3 : ℕ) : ℝ) := by
  unfold wt
  have hm : k%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : k%3
  · rw [if_neg (by omega), show (k+1)%3 = 1 by omega]
    norm_num
  · rw [if_neg (by omega), show (k+1)%3 = 2 by omega]
    norm_num
  · rw [if_pos (by omega), show (k+1)%3 = 0 by omega]
    norm_num

theorem weighted_bound {a : ℕ → ℝ} (h : Antitone a) (hp : ∀ i, 0 ≤ a i) (K : ℕ) :
    |∑ i ∈ range K, 2 * wt (i+1) * a i| ≤ 2 * a 0 := by
  have hu (k : ℕ) : ((k%3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show k%3 ≤ 2 by omega)
  have both (k : ℕ) :
      -2 * a 0 + (2 - (k%3 : ℕ)) * a k ≤ ∑ i ∈ range k, 2 * wt (i+1) * a i ∧
      ∑ i ∈ range k, 2 * wt (i+1) * a i ≤ -((k%3 : ℕ) : ℝ) * a k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, wstep]
      have h₁ := mul_le_mul_of_nonneg_left (h (Nat.le_succ k)) (sub_nonneg.mpr (hu (k+1)))
      have h₂ := mul_le_mul_of_nonneg_left (h (Nat.le_succ k))
        (Nat.cast_nonneg (α := ℝ) ((k+1)%3))
      constructor <;> linarith
  apply abs_le.mpr
  have ⟨hl,hr⟩ := both K
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr (hu K)) (hp K)]
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (K%3)) (hp K),hp 0]

def axis (m : ℤ) := 1 / (m : ℝ)^2
def ray (m : ℤ) (i : ℕ) := 1 / ((m : ℝ)^2 + 3*((i : ℝ)+1)^2)
def partColumn (m : ℤ) (s : ℝ) (N : ℕ) :=
  (axis m)^s + ∑ i ∈ range N, 2 * wt (i+1) * (ray m i)^s
def column (m : ℤ) (s : ℝ) :=
  (axis m)^s + ∑' i : ℕ, 2 * wt (i+1) * (ray m i)^s
def majorant (m : ℤ) := axis m + 2*ray m 0

private theorem ray_pos (m : ℤ) (i : ℕ) : 0 < ray m i := by unfold ray; positivity

private theorem axis_le {s : ℝ} (hs : 1 ≤ s) (m : ℤ) : axis m ^ s ≤ axis m := by
  by_cases hm : m = 0
  · simp [axis,hm,Real.zero_rpow (show s ≠ 0 by linarith)]
  have he : (1:ℝ) ≤ (m : ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ m^2 by
      rcases lt_or_gt_of_ne hm with h|h <;> nlinarith)
  have hp : 0 < axis m := by unfold axis; positivity
  simpa using Real.rpow_le_rpow_of_exponent_ge hp (by
    unfold axis; exact one_div_le_one_div_of_le one_pos he |>.trans (by norm_num)) hs

private theorem ray_le {s : ℝ} (hs : 1 ≤ s) (m : ℤ) (i : ℕ) : ray m i ^ s ≤ ray m i := by
  have he : ray m i ≤ 1 := by
    unfold ray
    apply (one_div_le_one_div_of_le one_pos (by nlinarith [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) i])).trans
    norm_num
  simpa using Real.rpow_le_rpow_of_exponent_ge (ray_pos m i) he hs

theorem majorant_summable : Summable majorant := by
  have ha : Summable axis := by unfold axis; simpa using line_summable 0
  have hr : Summable (fun m => ray m 0) := by simpa [ray] using line_summable (√3)
  exact ha.add (hr.mul_left 2)

theorem part_bound {s : ℝ} (hs : 1 ≤ s) (m : ℤ) (N : ℕ) :
    ‖partColumn m s N‖ ≤ majorant m := by
  have hm : Antitone fun i => ray m i ^ s := by
    intro i j hij
    apply Real.rpow_le_rpow (ray_pos m j).le _ (by linarith)
    unfold ray
    apply one_div_le_one_div_of_le (by positivity)
    have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  unfold partColumn majorant
  rw [Real.norm_eq_abs]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by unfold axis; positivity)]
    exact axis_le hs m
  · exact (weighted_bound hm (fun i => Real.rpow_nonneg (ray_pos m i).le _) N).trans
      (by gcongr; exact ray_le hs m 0)

private theorem inner_majorant (i : ℕ) (m : ℤ) {s : ℝ} (hs : 1 ≤ s) :
    ‖2 * wt (i+1) * ray m i ^ s‖ ≤ 2 * (1 / ((i+1:ℕ) : ℝ)^2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ray_pos m i).le _)]
  have hw : |2 * wt (i+1)| ≤ 2 := by unfold wt; split <;> norm_num
  apply mul_le_mul hw _ (Real.rpow_nonneg (ray_pos m i).le _) (by norm_num)
  refine (ray_le hs m i).trans ?_
  unfold ray
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith [sq_nonneg (m:ℝ),sq_nonneg ((i:ℝ)+1)]

private theorem inner_sum : Summable (fun i : ℕ => 2 * (1 / ((i+1:ℕ) : ℝ)^2)) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left 2

theorem column_limit {s : ℝ} (hs : 1 ≤ s) (m : ℤ) :
    Tendsto (partColumn m s) atTop (𝓝 (column m s)) :=
  tendsto_const_nhds.add (Summable.of_norm_bounded inner_sum
    (fun i => inner_majorant i m hs)).tendsto_sum_tsum_nat

theorem column_bound {s : ℝ} (hs : 1 ≤ s) (m : ℤ) : ‖column m s‖ ≤ majorant m :=
  le_of_tendsto (column_limit hs m).norm (Eventually.of_forall (part_bound hs m))

def realSeries (s : ℝ) := ∑' m : ℤ, column m s

theorem continuous_right : Tendsto realSeries (𝓝[≥] 1) (𝓝 (realSeries 1)) := by
  apply tendsto_tsum_of_dominated_convergence majorant_summable
  · intro m
    unfold column
    apply Tendsto.add
    · exact (continuousAt_const.rpow continuousAt_id
        (Or.inr (by norm_num : (0:ℝ) < 1))).continuousWithinAt
    · apply tendsto_tsum_of_dominated_convergence inner_sum
      · intro i
        exact tendsto_const_nhds.mul ((continuousAt_const.rpow continuousAt_id
          (Or.inl (ray_pos m i).ne')).continuousWithinAt)
      · filter_upwards [self_mem_nhdsWithin] with s hs i using inner_majorant i m hs
  · filter_upwards [self_mem_nhdsWithin] with s hs m using column_bound hs m


/-- Height in the r direction for a disc m² + 3r² ≤ N². -/
def discHeight (N : ℕ) (m : ℤ) := Nat.sqrt ((N^2 - m.natAbs^2) / 3)

theorem in_disc (N : ℕ) (m r : ℤ) :
    (m.natAbs ≤ N ∧ r.natAbs ≤ discHeight N m) ↔
      m.natAbs^2 + 3*r.natAbs^2 ≤ N^2 := by
  rw [discHeight,Nat.le_sqrt,← sq r.natAbs,Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  constructor
  · rintro ⟨h,h'⟩
    have hu := Nat.pow_le_pow_left h 2
    omega
  · intro h
    constructor
    · by_contra! h'
      nlinarith
    · omega

theorem height_grows (m : ℤ) : Tendsto (fun N => discHeight N m) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (m.natAbs + 2*b)] with N hN
  have he := Nat.pow_le_pow_left hN 2
  have h : m.natAbs^2 + 3*(b:ℤ).natAbs^2 ≤ N^2 := by
    simp only [Int.natAbs_natCast]
    nlinarith [Nat.zero_le (m.natAbs*b),Nat.zero_le (b*b)]
  simpa only [Int.natAbs_natCast] using ((in_disc N m b).mpr h).2

def complexCol (z : ℂ) (m : ℤ) (N : ℕ) :=
  ∑ r ∈ Icc (-(N:ℤ)) (N:ℤ), summand z r m

theorem col_pair {z : ℂ} (hz : IsPrimitiveRoot z 3) (m : ℤ) (N : ℕ) :
    complexCol z m N = (partColumn m 1 N : ℂ) := by
  unfold complexCol partColumn
  induction N with
  | zero => simp [axis,summand]
  | succ N ih =>
    have hI : Icc (-↑(N+1 : ℕ) : ℤ) ↑(N+1 : ℕ) =
        insert (↑(N+1 : ℕ)) (insert (-↑(N+1 : ℕ)) (Icc (-(N : ℤ)) (N : ℤ))) := by
      ext r
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp only [mem_Icc, mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, ← add_assoc, sum_range_succ,
      ← add_assoc,Complex.ofReal_add]
    have hpair : summand z (↑(N+1 : ℕ)) m + summand z (-↑(N+1 : ℕ)) m =
        ↑(2 * wt (N+1) * (ray m N)^ (1:ℝ) : ℝ) := by
      simp only [summand, Int.cast_neg, neg_sq, ← add_div, zpow_natCast,
        pair_weight hz, Real.rpow_one, ray]
      push_cast
      ring
    rw [hpair,add_comm]
    simp

theorem realSeries_one : realSeries 1 = result := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun N m => partColumn m 1 N)
    majorant_summable (column_limit le_rfl) (Eventually.of_forall fun N m => part_bound le_rfl m N)
  have he (N : ℕ) : (∑' m, partColumn m 1 N) = lattice N := by
    have ht (i : ℕ) (_ : i ∈ range N) : Summable (fun m => 2 * wt (i+1) * ray m i) := by
      apply Summable.mul_left
      simpa [ray,mul_pow,Real.sq_sqrt] using line_summable (√3 * ((i:ℝ)+1))
    have ha : Summable axis := by unfold axis; simpa using line_summable 0
    simp only [partColumn, Real.rpow_one]
    rw [ha.tsum_add (summable_sum ht), Summable.tsum_finsetSum ht]
    simp only [tsum_mul_left,axis,ray,lattice]
  exact tendsto_nhds_unique (h.congr' (Eventually.of_forall he)) paired_limit

theorem right_value : Tendsto realSeries (𝓝[≥] 1) (𝓝 result) := by
  rw [← realSeries_one]
  exact continuous_right

def truncation (z : ℂ) (height : ℕ → ℤ → ℕ) (N : ℕ) :=
  ∑ m ∈ Icc (-(N:ℤ)) (N:ℤ), complexCol z m (height N m)

theorem truncation_limit {z : ℂ} (hz : IsPrimitiveRoot z 3)
    {height : ℕ → ℤ → ℕ} (hg : ∀ m, Tendsto (fun N => height N m) atTop atTop) :
    Tendsto (truncation z height) atTop (𝓝 (result : ℂ)) := by
  let f (N : ℕ) (m : ℤ) : ℝ :=
    if m ∈ Icc (-(N:ℤ)) (N:ℤ) then partColumn m 1 (height N m) else 0
  have h (m : ℤ) : Tendsto (fun N => f N m) atTop (𝓝 (column m 1)) := by
    refine ((column_limit le_rfl m).comp (hg m)).congr' ?_
    filter_upwards [eventually_ge_atTop m.natAbs] with N hN
    exact (if_pos (show m ∈ Icc (-(N:ℤ)) (N:ℤ) by rw [mem_Icc]; omega)).symm
  have hf : ∀ᶠ N in atTop, ∀ m, ‖f N m‖ ≤ majorant m := by
    apply Eventually.of_forall
    intro N m
    unfold f
    split
    · exact part_bound le_rfl _ _
    · rw [norm_zero]; unfold majorant axis ray; positivity
  have ht := tendsto_tsum_of_dominated_convergence majorant_summable h hf
  rw [← realSeries_one]
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr
  intro N
  simp only [Function.comp_apply, truncation, col_pair hz]
  rw [tsum_eq_sum (s := Icc (-(N:ℤ)) (N:ℤ)) (fun m hm => if_neg hm),Complex.ofReal_sum]
  exact sum_congr rfl fun m hm => congrArg Complex.ofReal (if_pos hm)

theorem square_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (truncation z (fun N _ => N)) atTop (𝓝 (result : ℂ)) :=
  truncation_limit hz (fun _ => tendsto_id)

theorem disc_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (truncation z discHeight) atTop (𝓝 (result : ℂ)) :=
  truncation_limit hz height_grows
end Gauss.Products
