import Gauss.Absolute

/-!
# Counting the points of m² + 3r² ≤ X

Embed (m,r) as m + i√3 r and centre a half-open rectangle of sides
1 and √3 there. Its area is √3 and its circumradius is 1. Thus the
union of the rectangles for the points counted lies between discs of
radii √X − 1 and √X + 1. Grouping by the integer m² + 3r² then
gives the residue of the unweighted series directly from this count.
-/

namespace Gauss.Ellipse
noncomputable section
open Real Set MeasureTheory Filter Asymptotics

def points (X : ℝ) : Set (ℤ × ℤ) := {p | (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 ≤ X}

theorem finite_points (X : ℝ) : (points X).Finite := by
  let n := ⌈√X⌉
  have bound (m : ℤ) (hm : (m : ℝ)^2 ≤ X) : m ∈ Icc (-n) n := by
    have hu := (Real.le_sqrt_of_sq_le hm).trans (Int.le_ceil √X)
    have hl := (Real.le_sqrt_of_sq_le (show (-(m : ℝ))^2 ≤ X by rwa [neg_sq])).trans
      (Int.le_ceil √X)
    exact ⟨neg_le.mp (by exact_mod_cast hl), by exact_mod_cast hu⟩
  apply ((finite_Icc (-n) n).prod (finite_Icc (-n) n)).subset
  intro p hp
  change (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 ≤ X at hp
  exact ⟨bound _ (by nlinarith [sq_nonneg (p.2 : ℝ)]),
    bound _ (by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)])⟩

private def centre (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2 * √3⟩

private theorem centre_sq (p : ℤ × ℤ) : ‖centre p‖^2 = (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp only [centre]
  rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by norm_num), mul_comm _ (3 : ℝ)]

private def nearest (z : ℂ) : ℤ × ℤ := (⌊z.re + 1/2⌋, ⌊z.im / √3 + 1/2⌋)

private def cell (p : ℤ × ℤ) : Set ℂ := nearest ⁻¹' {p}

private def box (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Ico ((p.1 : ℝ) - 1/2) ((p.1 : ℝ) + 1/2) ×ˢ
  Ico (((p.2 : ℝ) - 1/2) * √3) (((p.2 : ℝ) + 1/2) * √3)

private theorem cell_eq (p : ℤ × ℤ) : cell p = Complex.measurableEquivRealProd ⁻¹' box p := by
  rcases p with ⟨m,r⟩
  ext z
  have hs : 0 < √3 := by positivity
  simp only [cell, nearest, mem_preimage, mem_singleton_iff, Prod.mk.injEq, Int.floor_eq_iff,
    Complex.measurableEquivRealProd_apply, box, mem_prod, mem_Ico]
  rw [← le_div_iff₀ hs, ← div_lt_iff₀ hs]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private theorem cell_measurable (p : ℤ × ℤ) : MeasurableSet (cell p) := by
  rw [cell_eq]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

private theorem cell_volume (p : ℤ × ℤ) : volume (cell p) = ENNReal.ofReal √3 := by
  rw [cell_eq, box, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    show (p.1 : ℝ) + 1/2 - ((p.1 : ℝ) - 1/2) = 1 by ring,
    show ((p.2 : ℝ) + 1/2) * √3 - ((p.2 : ℝ) - 1/2) * √3 = √3 by ring,
    ENNReal.ofReal_one, one_mul]

private theorem radius {z : ℂ} {p : ℤ × ℤ} (hz : z ∈ cell p) : ‖z - centre p‖ ≤ 1 := by
  rw [cell_eq] at hz
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := (show (z.re,z.im) ∈ box p from hz)
  dsimp only at hx hx' hy hy'
  have hu : (z.re - p.1)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'.le)]
  have hv : (z.im - p.2 * √3)^2 ≤ 3/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'.le),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  dsimp only [centre]
  nlinarith

private def tiles (X : ℝ) : Set ℂ := ⋃ p ∈ (finite_points X).toFinset, cell p

private theorem tiles_volume (X : ℝ) :
    volume (tiles X) = ENNReal.ofReal ((points X).ncard * √3) := by
  rw [tiles, measure_biUnion_finset (show (↑(finite_points X).toFinset : Set (ℤ × ℤ)).PairwiseDisjoint cell
    from pairwiseDisjoint_fiber nearest _) (fun p _ => cell_measurable p),
    ncard_eq_toFinset_card _ (finite_points X), ENNReal.ofReal_mul (by positivity)]
  simp [cell_volume]

private theorem disc_volume {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : ℂ) R) = ENNReal.ofReal (R ^ 2 * π) := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR,
    ENNReal.coe_nnreal_eq, NNReal.coe_real_pi]

private theorem inner {X : ℝ} (hX : 0 ≤ X) :
    Metric.closedBall (0 : ℂ) (√X - 1) ⊆ tiles X := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let p := nearest z
  have hc : z ∈ cell p := rfl
  have h := (abs_le.mp ((abs_norm_sub_norm_le z (centre p)).trans (radius hc))).1
  have hr : ‖centre p‖ ≤ √X := by linarith
  have hp : p ∈ points X := by
    change (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 ≤ X
    rw [← centre_sq, ← Real.le_sqrt (norm_nonneg _) hX]
    exact hr
  exact mem_iUnion₂.mpr ⟨p, (finite_points X).mem_toFinset.mpr hp, hc⟩

private theorem outer (X : ℝ) :
    tiles X ⊆ Metric.closedBall (0 : ℂ) (√X + 1) := by
  intro z hz
  obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp hz
  have hr : ‖centre p‖ ≤ √X := by
    apply Real.le_sqrt_of_sq_le
    rw [centre_sq]
    exact (finite_points X).mem_toFinset.mp hp
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [(norm_sub_norm_le z (centre p)).trans (radius hc)]

/-- The area estimate before dropping the constant term. -/
theorem area_bounds {X : ℝ} (hX : 1 ≤ X) :
    (√X - 1)^2 * π ≤ (points X).ncard * √3 ∧
    (points X).ncard * √3 ≤ (√X + 1)^2 * π := by
  have h0 := zero_le_one.trans hX
  have h1 : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt hX
  have hi := measure_mono (μ := volume) (inner h0)
  have ho := measure_mono (μ := volume) (outer X)
  rw [tiles_volume, disc_volume (sub_nonneg.mpr h1),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hi
  rw [tiles_volume, disc_volume (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ho
  exact ⟨hi, ho⟩

/-- An explicit bound for all real X ≥ 1, including the origin. -/
theorem error_bound {X : ℝ} (hX : 1 ≤ X) :
    |((points X).ncard : ℝ) - π * X / √3| ≤ (2 * √X + 1) * π / √3 := by
  obtain ⟨hi,ho⟩ := area_bounds hX
  have hx : (√X)^2 * π = X * π := by rw [Real.sq_sqrt (zero_le_one.trans hX)]
  have hs : 0 < √3 := by positivity
  rw [abs_le]
  constructor
  · rw [← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hs]
    linarith [Real.pi_pos]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hs]
    linarith

/-- The ellipse count in §7. -/
theorem ellipse_count :
    (fun X : ℝ => ((points X).ncard : ℝ) - π * X / √3) =O[atTop] Real.sqrt := by
  apply IsBigO.of_bound (3 * π / √3)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X)]
  refine (error_bound hX).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_right_comm (3 : ℝ) π]
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  have h1 : 1 ≤ √X := by simpa using Real.sqrt_le_sqrt hX
  linarith

/-- Removing the origin, as in the Dirichlet series, leaves the same error order. -/
theorem punctured_count :
    (fun X : ℝ => ((points X \ {(0,0)}).ncard : ℝ) - π * X / √3) =O[atTop] Real.sqrt := by
  have h1 : (fun _ : ℝ => (1 : ℝ)) =O[atTop] Real.sqrt := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    rw [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X)]
    simpa using Real.sqrt_le_sqrt hX
  apply (ellipse_count.sub h1).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  have h0 : (0,0) ∈ points X := by simpa [points] using hX
  have hp := (Set.ncard_pos (finite_points X)).mpr ⟨_,h0⟩
  rw [Set.ncard_diff_singleton_of_mem h0, Nat.cast_sub hp, Nat.cast_one]
  ring

open Topology Products

private def level (p : ℤ × ℤ) := p.1.natAbs ^ 2 + 3 * p.2.natAbs ^ 2

private theorem level_real (p : ℤ × ℤ) :
    (level p : ℝ) = (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 := by
  simp [level, sq_abs]

private theorem level_zero (p : ℤ × ℤ) : level p = 0 ↔ p = (0,0) := by
  rcases p with ⟨m,r⟩
  simp [level]

private theorem finite_level (n : ℕ) : {p | level p = n}.Finite := by
  apply (finite_points (n : ℝ)).subset
  intro p hp
  change level p = n at hp
  change (p.1 : ℝ)^2 + 3 * (p.2 : ℝ)^2 ≤ n
  rw [← level_real, hp]

private def coeff (n : ℕ) : ℝ := Nat.card {p // level p = n}

private theorem coeff_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, coeff k =
    ((points (n : ℝ) \ {(0,0)}).ncard : ℝ) := by
  have he : level ⁻¹' (↑(Finset.Icc 1 n) : Set ℕ) = points (n : ℝ) \ {(0,0)} := by
    ext p
    rw [mem_preimage, Finset.mem_coe, Finset.mem_Icc, mem_diff, mem_singleton_iff,
      points, mem_setOf_eq, ← level_real, Nat.cast_le, ← level_zero]
    omega
  unfold coeff
  rw [← Nat.cast_sum, ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_level k),
    he, Nat.card_coe_set_eq]

private theorem mean_coeff :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, coeff k) / (n : ℝ)) atTop (𝓝 (π / √3)) := by
  have hs : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
    apply isLittleO_of_tendsto (by simp)
    simp_rw [Real.sqrt_div_self]
    have ht : Tendsto Real.sqrt atTop atTop := by
      simp_rw [show Real.sqrt = (fun x : ℝ => x ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num)
    exact ht.inv_tendsto_atTop
  have ht := ((punctured_count.trans_isLittleO hs).tendsto_div_nhds_zero.add_const
    (π / √3)).comp tendsto_natCast_atTop_atTop
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [coeff_sum]
  field_simp
  ring

private theorem level_sum (s : ℝ) (n : ℕ) :
    (∑' p : {p // level p = n}, mass s p.val) = coeff n * (n : ℝ)^(-s) := by
  letI : Fintype {p // level p = n} := (finite_level n).fintype
  rw [tsum_fintype]
  simp [mass_as_rpow, ← level_real, fun p : {p // level p = n} => p.property,
    coeff, Nat.card_eq_fintype_card]

private theorem series {s : ℝ} (hs : 1 < s) :
    (unweighted s : ℂ) = LSeries (fun n => (coeff n : ℂ)) s := by
  have ht := (mass_summable hs).hasSum.tsum_fiberwise level
  rw [unweighted, ← ht.tsum_eq, Complex.ofReal_tsum, LSeries]
  apply tsum_congr
  intro n
  change ((∑' p : {p // level p = n}, mass s p.val : ℝ) : ℂ) = _
  rw [level_sum, LSeries.term_def]
  split
  · subst n
    simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
  rw [Real.rpow_neg (by positivity), Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, div_eq_mul_inv]

/-- The right-hand residue obtained by summing the ellipse counts. -/
theorem residue_from_count :
    Tendsto (fun s : ℝ => (s - 1) * unweighted s) (𝓝[>] 1) (𝓝 (π / √3)) := by
  have ht := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg coeff mean_coeff
    (fun _ => Nat.cast_nonneg _)
  have hr := (Complex.continuous_re.tendsto _).comp ht
  rw [Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← series hs, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end
end Gauss.Ellipse
