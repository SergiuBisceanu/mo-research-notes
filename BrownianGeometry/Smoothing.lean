import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleAverage

open MeasureTheory Real Filter Set Metric ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution

/-!
# Smoothness from circle means

Average against a smooth radial density supported in a small disk.
In polar coordinates each angular integral has the same value as for
the constant function equal to the center value. This identifies the
function locally with a smooth convolution.
-/

namespace BrownianGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polar angle runs from −π to π, and the convolution uses z − w. -/
private theorem angle_integral (f : ℂ → E) (z : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (z - Complex.polarCoord.symm (r, θ))) =
      (2 * π) • circleAverage f z r := by
  have point (θ : ℝ) : z - Complex.polarCoord.symm (r, θ) = circleMap z (-r) θ := by
    simp [circleMap, Complex.exp_mul_I, sub_eq_add_neg]
  simp_rw [point]
  rw [← circleAverage_neg_radius, circleAverage_eq_integral_add (-π),
    smul_inv_smul₀ (by positivity : 2 * π ≠ 0),
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap z (-r) θ)),
    zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Integrability in polar coordinates follows by applying the same
change of variables to the norm. -/
private theorem polar_integral {g : ℂ → E} (hm : Measurable g) (hi : Integrable g) :
    (∫ w, g w) = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
      r • g (Complex.polarCoord.symm (r, θ)) := by
  let U := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  let k := fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)
  have he : IntegrableOn k U := by
    have hc : Continuous (fun p ↦ Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    refine ⟨(measurable_fst.smul (hm.comp hc.measurable)).aestronglyMeasurable, ?_⟩
    change (∫⁻ p in U, ‖k p‖ₑ) < ⊤
    have finite := hi.hasFiniteIntegral
    change (∫⁻ w, ‖g w‖ₑ) < ⊤ at finite
    rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target] at finite
    refine lt_of_eq_of_lt (setLIntegral_congr_fun
      (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp ↦ ?_)) finite
    simp only [k, enorm_smul, Real.enorm_of_nonneg (le_of_lt hp.1), smul_eq_mul]
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
  exact setIntegral_prod k he

/-- Integrating in the angular variable first separates the radial weight
from the circle mean. -/
private theorem radial_integral {f : ℂ → E} {k : ℂ → ℝ} (z : ℂ)
    (hf : Measurable f) (hi : LocallyIntegrable f) (hc : Continuous k)
    (compact : HasCompactSupport k) (radial : ∀ u v, ‖u‖ = ‖v‖ → k u = k v) :
    (∫ w, k w • f (z - w)) =
      ∫ r in Ioi (0 : ℝ), r • k r • (2 * π) • circleAverage f z r := by
  have int : Integrable (fun w ↦ k w • f (z - w)) :=
    compact.convolutionExists_left (lsmul ℝ ℝ) hc hi z
  have hm : Measurable (fun w ↦ k w • f (z - w)) :=
    hc.measurable.smul (hf.comp (measurable_const.sub measurable_id))
  rw [polar_integral hm int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have h (θ : ℝ) : k (Complex.polarCoord.symm (r, θ)) = k r :=
    radial _ _ (by rw [Complex.norm_polarCoord_symm, Complex.norm_real, Real.norm_eq_abs])
  simp_rw [h]
  rw [integral_smul, integral_smul, angle_integral]

variable [CompleteSpace E] {f : ℂ → E} {Ω : Set ℂ}

/-- For a fixed, sufficiently small radial kernel, the convolution is the
original function times the mass of the kernel. -/
theorem radial_convolution_eq (hf : Measurable f) (hi : LocallyIntegrable f)
    (avg : ∀ z r, 0 < r → closedBall z r ⊆ Ω → circleAverage f z r = f z)
    {k : ℂ → ℝ} (hc : Continuous k) (compact : HasCompactSupport k)
    (radial : ∀ u v, ‖u‖ = ‖v‖ → k u = k v) {δ : ℝ} (small : ∀ w, δ ≤ ‖w‖ → k w = 0)
    {z : ℂ} (fit : closedBall z δ ⊆ Ω) :
    (k ⋆[lsmul ℝ ℝ, volume] f) z = (∫ w, k w) • f z := by
  change (∫ w, k w • f (z - w)) = _
  rw [radial_integral z hf hi hc compact radial, ← integral_smul_const]
  have const : LocallyIntegrable (fun _ : ℂ ↦ f z) := continuous_const.locallyIntegrable
  rw [radial_integral z measurable_const const hc compact radial]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rcases le_or_gt δ r with h | h
  · have zero := small r (by simpa [abs_of_pos (show 0 < r from hr)])
    simp [zero]
  · rw [avg z r hr ((closedBall_subset_closedBall h.le).trans fit), circleAverage_const]

/-- A bump in squared distance is smooth even at the center. -/
private theorem radial_kernel {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      (∀ u v, ‖u‖ = ‖v‖ → k u = k v) ∧ (∀ w, δ ≤ ‖w‖ → k w = 0) ∧
      0 < ∫ w, k w := by
  let φ : ContDiffBump (0 : ℝ) :=
    ⟨δ ^ 2 / 2, δ ^ 2, half_pos (sq_pos_of_pos hd), half_lt_self (sq_pos_of_pos hd)⟩
  let k := fun w : ℂ ↦ φ (‖w‖ ^ 2)
  have smooth : ContDiff ℝ ∞ k := φ.contDiff.comp (contDiff_id.norm_sq ℝ)
  have supp (w : ℂ) (hw : δ ≤ ‖w‖) : k w = 0 := by
    apply φ.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hd.le hw _
  have compact : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) δ)
      fun w hw ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hw (supp w h.le))
  have one : k 0 = 1 := φ.one_of_mem_closedBall (by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mem_closedBall_self φ.rIn_pos.le)
  exact ⟨k, smooth, compact, fun _ _ h ↦ by simp only [k, h], supp,
    integral_pos_of_integrable_nonneg_nonzero smooth.continuous
      (smooth.continuous.integrable_of_hasCompactSupport compact) (fun _ ↦ φ.nonneg)
      (one.trans_ne one_ne_zero)⟩

/-- Local integrability suffices to smooth the convolution. The mean-value
identity identifies it on a whole neighborhood of each point. -/
theorem contDiffOn_of_circleAverage_of_locallyIntegrable (ho : IsOpen Ω)
    (hf : Measurable f) (hi : LocallyIntegrable f)
    (avg : ∀ z r, 0 < r → closedBall z r ⊆ Ω → circleAverage f z r = f z) :
    ContDiffOn ℝ ∞ f Ω := by
  refine ho.contDiffOn_iff.mpr fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨k, hk, hc, radial, supp, mass⟩ := radial_kernel (half_pos hε)
  have smooth : ContDiff ℝ ∞ (k ⋆[lsmul ℝ ℝ, volume] f) :=
    hc.contDiff_convolution_left _ hk hi
  refine (smooth.const_smul (∫ w, k w)⁻¹).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x (half_pos hε)] with z hz
  have fit : closedBall z (ε / 2) ⊆ Ω :=
    (closedBall_subset_ball' (by linarith only [mem_ball.mp hz] : ε / 2 + dist z x < ε)).trans hball
  rw [radial_convolution_eq hf hi avg hk.continuous hc radial supp fit, inv_smul_smul₀ mass.ne']

/-- A measurable function bounded on the open domain is smooth there
if it has the circle mean property. No boundary continuity is required. -/
theorem contDiffOn_of_circleAverage_on (ho : IsOpen Ω) (hf : Measurable (Ω.restrict f))
    {M : ℝ} (bound : ∀ z ∈ Ω, ‖f z‖ ≤ M)
    (avg : ∀ z r, 0 < r → closedBall z r ⊆ Ω → circleAverage f z r = f z) :
    ContDiffOn ℝ ∞ f Ω := by
  let g := Ω.indicator f
  have hm : Measurable g := by
    have eq : g = Function.extend Subtype.val (Ω.restrict f) (fun _ ↦ 0) := by
      funext z
      by_cases hz : z ∈ Ω
      · exact (indicator_of_mem hz f).trans <|
          (Subtype.val_injective.extend_apply (Ω.restrict f) (fun _ ↦ 0) ⟨z, hz⟩).symm
      · rw [Function.extend_apply' _ _ _ (by simpa)]
        exact indicator_of_notMem hz _
    rw [eq]
    exact (MeasurableEmbedding.subtype_coe ho.measurableSet).measurable_extend hf measurable_const
  have hi : LocallyIntegrable g := by
    refine (memLp_top_of_bound hm.aestronglyMeasurable (max M 0) ?_).locallyIntegrable le_top
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ Ω
    · simpa only [g, indicator_of_mem hz] using (bound z hz).trans (le_max_left M 0)
    · simp [g, hz]
  have hg (z : ℂ) (r : ℝ) (hr : 0 < r) (fit : closedBall z r ⊆ Ω) :
      circleAverage g z r = g z := by
    have eq : EqOn g f (sphere z |r|) := by
      rw [abs_of_pos hr]
      exact fun _ h ↦ indicator_of_mem (fit (sphere_subset_closedBall h)) _
    rw [circleAverage_congr_sphere eq, avg z r hr fit]
    exact (indicator_of_mem (fit (mem_closedBall_self hr.le)) _).symm
  exact (contDiffOn_of_circleAverage_of_locallyIntegrable ho hm hi hg).congr
    fun _ hz ↦ (indicator_of_mem hz _).symm

/-- The version for functions already measurable on the whole plane. -/
theorem contDiffOn_of_circleAverage (ho : IsOpen Ω) (hf : Measurable f)
    {M : ℝ} (bound : ∀ z ∈ Ω, ‖f z‖ ≤ M)
    (avg : ∀ z r, 0 < r → closedBall z r ⊆ Ω → circleAverage f z r = f z) :
    ContDiffOn ℝ ∞ f Ω :=
  contDiffOn_of_circleAverage_on ho (hf.comp measurable_subtype_coe) bound avg

/-- A continuous height coordinate may be unbounded on the full domain.
Restrict to a smaller disk before smoothing it. -/
theorem contDiffOn_of_circleAverage_of_continuousOn (ho : IsOpen Ω) (hf : ContinuousOn f Ω)
    (avg : ∀ z r, 0 < r → closedBall z r ⊆ Ω → circleAverage f z r = f z) :
    ContDiffOn ℝ ∞ f Ω := by
  refine ho.contDiffOn_iff.mpr fun x hx ↦ ?_
  obtain ⟨δ, hd, fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn (hf.mono fit)
  have incl : ball x δ ⊆ Ω := ball_subset_closedBall.trans fit
  have smooth := contDiffOn_of_circleAverage_on isOpen_ball (hf.mono incl).restrict.measurable
    (fun z hz ↦ hM z (ball_subset_closedBall hz)) (fun z r hr h ↦ avg z r hr (h.trans incl))
  exact isOpen_ball.contDiffOn_iff.mp smooth (mem_ball_self hd)

end BrownianGeometry
