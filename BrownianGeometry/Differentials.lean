import BrownianGeometry.Chords
import Mathlib.Analysis.Calculus.FDeriv.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory Topology ComplexConjugate

/-!
# Differentiating the Brownian height

Pairing a direction with its quarter turn gives the second moment on the
complex unit circle. A uniform Taylor remainder then identifies the projected
Brownian moment with the normal derivative. Integrating this identity along
short segments gives the full Fréchet derivative of the height.
-/

namespace BrownianGeometry

/-- The right normal to a unit tangent in the complex plane. -/
noncomputable def rightNormal (t : Circle) : ℂ := -(Complex.I * (t : ℂ))

private noncomputable def quarter : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma normal_reconstruct (t x : Circle) :
    normalComponent t x • (x : ℂ) +
      normalComponent t (quarter * x) • ((quarter * x : Circle) : ℂ) = rightNormal t := by
  have hx : (x : ℂ).re * (x : ℂ).re + (x : ℂ).im * (x : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hq : (quarter : ℂ) = Complex.I := rfl
  unfold normalComponent rightNormal
  simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, hq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.I_mul_re, Complex.neg_re, smul_eq_mul]
    linear_combination (t : ℂ).im * hx
  · simp only [Complex.add_im, Complex.smul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.I_mul_re, Complex.neg_im, smul_eq_mul]
    linear_combination -(t : ℂ).re * hx

private lemma normal_continuous (t : Circle) : Continuous (normalComponent t) := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  exact (Complex.continuous_im.comp (hc.comp (continuous_const.mul continuous_id))).neg

private lemma normal_bound (t x : Circle) : ‖normalComponent t x‖ ≤ 1 := by
  rw [normalComponent, norm_neg, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans_eq (t⁻¹ * x).norm_coe

variable [MeasurableSpace Circle] [BorelSpace Circle] (σ : Measure Circle)
  [σ.IsMulLeftInvariant]

/-- A half turn kills the first moment. -/
theorem mean_normal (t : Circle) : (∫ x, normalComponent t x ∂σ) = 0 := by
  let a : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have ha : (a : ℂ) = -1 := rfl
  have he (x : Circle) : normalComponent t (a * x) = -normalComponent t x := by
    simp [normalComponent, ha]
  have h := integral_mul_left_eq_self (μ := σ) (normalComponent t) a
  simp_rw [he, integral_neg] at h
  linarith

variable [IsProbabilityMeasure σ]

omit [σ.IsMulLeftInvariant] in
private lemma normal_linear_int (t : Circle) (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun x => normalComponent t x * L (x : ℂ)) σ := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have hi : Integrable (fun x : Circle => L x) σ := by
    refine (integrable_const ‖L‖).mono' (L.continuous.comp hc).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simpa using L.le_opNorm (x : ℂ)
  exact hi.bdd_mul (normal_continuous t).aestronglyMeasurable ⟨1, normal_bound t⟩

/-- Pair a direction with its quarter turn. The two orthogonal projections
    reconstruct the normal, giving the factor one half. -/
theorem mean_normal_linear (t : Circle) (L : ℂ →L[ℝ] ℝ) :
    (∫ x, normalComponent t x * L (x : ℂ) ∂σ) = L (rightNormal t) / 2 := by
  let f := fun x => normalComponent t x * L (x : ℂ)
  have he (x : Circle) : f x + f (quarter * x) = L (rightNormal t) := by
    simpa only [f, map_add, map_smul, smul_eq_mul] using congrArg L (normal_reconstruct t x)
  have hi : Integrable f σ := normal_linear_int σ t L
  have hs : (∫ x, f x + f (quarter * x) ∂σ) = L (rightNormal t) := by simp [he]
  rw [integral_add hi (hi.comp_mul_left quarter), integral_mul_left_eq_self] at hs
  change (∫ x, f x ∂σ) = _
  linarith

variable {σ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ξ : ℝ → Ω → Circle} {pay : Ω → ℝ} {t : Circle} {z : ℂ} {u : ℂ → ℝ}
    {L : ℂ →L[ℝ] ℝ} {R r : ℝ}

/-- The scale-independent moment is the derivative in the right normal
    direction. Differentiability gives one remainder bound valid for the
    entire small circle. No derivative is moved under an integral. -/
theorem CircleLaw.normal_derivative
    (h : CircleLaw μ σ ξ (normalComponent t)
      (fun s x => u (z + s • (x : ℂ))) pay R)
    (hR : 0 < R) (hd : HasFDerivAt u L z) :
    2 / R * moment μ (ξ R) (normalComponent t) pay = L (rightNormal t) := by
  let d := 2 / R * moment μ (ξ R) (normalComponent t) pay - L (rightNormal t)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hδ hR)
  have hsmall : s ∈ Ioc 0 R := ⟨hs, (lt_min_iff.mp hs').2.le⟩
  let a := fun x : Circle => normalComponent t x * u (z + s • (x : ℂ))
  let b := fun x : Circle => normalComponent t x * u z
  let c := fun x : Circle => normalComponent t x * L (x : ℂ)
  have ia : Integrable a σ := by
    have hu : Integrable (fun x : Circle => u (z + s • (x : ℂ))) σ :=
      (integrable_const (1 : ℝ)).mono' (h.exit s hsmall).aestronglyMeasurable
        (Eventually.of_forall (h.exit_bound s hsmall))
    exact hu.bdd_mul h.proj.aestronglyMeasurable ⟨1, h.proj_bound⟩
  have ib : Integrable b σ :=
    (integrable_const (u z)).bdd_mul h.proj.aestronglyMeasurable ⟨1, h.proj_bound⟩
  have ic : Integrable c σ := normal_linear_int σ t L
  let e := fun x => a x - b x - s * c x
  have bound (x : Circle) : ‖e x‖ ≤ ε / 2 * s := by
    have hx : s • (x : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simpa [Metric.mem_ball, norm_smul, Real.norm_of_nonneg hs.le] using (lt_min_iff.mp hs').1
    have hrem : ‖u (z + s • (x : ℂ)) - u z - s * L x‖ ≤ ε / 2 * s := by
      simpa only [mem_setOf_eq, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs.le,
        Circle.norm_coe, mul_one] using hball hx
    have factor :
        e x = normalComponent t x * (u (z + s • (x : ℂ)) - u z - s * L x) := by
      unfold e a b c
      ring
    rw [factor, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.proj_bound x)).trans hrem
  have value : (∫ x, e x ∂σ) = s / 2 * d := by
    have ha : (∫ x, a x ∂σ) = s / R * moment μ (ξ R) (normalComponent t) pay :=
      h.angular_integral hR hsmall
    have hb : (∫ x, b x ∂σ) = 0 := by
      unfold b
      rw [integral_mul_const, mean_normal, zero_mul]
    have hc : (∫ x, c x ∂σ) = L (rightNormal t) / 2 := mean_normal_linear σ t L
    unfold e
    rw [integral_sub (show Integrable (fun x => a x - b x) σ from ia.sub ib)
        (ic.const_mul s), integral_sub ia ib, integral_const_mul, ha, hb, hc]
    unfold d
    ring
  have hineq := norm_integral_le_of_norm_le_const (μ := σ) (Eventually.of_forall bound)
  rw [value, norm_mul, Real.norm_of_nonneg (half_pos hs).le,
    measureReal_univ_eq_one, mul_one] at hineq
  exact (mul_le_mul_iff_right₀ (half_pos hs)).mp (hineq.trans_eq (by ring))

/-- The expected local crossing density equals the normal derivative for
    every allowed radius, with the normalization from the area calculation. -/
theorem CircleLaw.chordDensity_eq_derivative
    (h : CircleLaw μ σ ξ (normalComponent t)
      (fun s x => u (z + s • (x : ℂ))) pay R)
    (hr : r ∈ Ioc 0 R) (hd : HasFDerivAt u L z) :
    chordDensity σ (normalComponent t) (fun s x => u (z + s • (x : ℂ))) r =
      L (rightNormal t) :=
  (h.chordDensity_eq hr).trans (h.normal_derivative (hr.1.trans_le hr.2) hd)

/-- Clockwise rotation by a right angle, as a real-linear operator. -/
noncomputable def clockwise : ℂ →L[ℝ] ℂ :=
  (-Complex.I) • ContinuousLinearMap.id ℝ ℂ

/-- Differentiate the height. The radius in the crossing formula can depend
    on the segment. Continuity of Du controls the error uniformly in the tangent. -/
theorem height_fderiv {v : ℂ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (diff : ∀ w ∈ Metric.ball z ρ, HasFDerivAt u (D w) w)
    (smooth : ∀ w ∈ Metric.ball z ρ, ContinuousAt D w)
    (laws : ∀ w ∈ Metric.ball z ρ, ∀ t : Circle,
      ∃ (m : Measure Ω) (X : ℝ → Ω → Circle) (f : Ω → ℝ),
        IsFiniteMeasure m ∧ CircleLaw m σ X (normalComponent t)
          (fun s x => u (w + s • (x : ℂ))) f R)
    (edge : ∀ (t : Circle), ∀ b ∈ Ioo 0 ρ, ∀ᶠ q in 𝓝[>] (0 : ℝ),
      v (z + b • (t : ℂ)) - v z =
        ∫ a in (0 : ℝ)..b, chordDensity σ (normalComponent t)
          (fun s x => u (z + a • (t : ℂ) + s • (x : ℂ))) q) :
    HasFDerivAt v ((D z).comp clockwise) z := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ :=
    Metric.continuousAt_iff.mp (smooth z (Metric.mem_ball_self hρ)) ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min ρ δ, lt_min hρ hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  by_cases h0 : h = 0
  · simp [h0]
  have hp := norm_pos_iff.mpr h0
  have hn : ‖‖h‖⁻¹ • h‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  let t : Circle := ⟨‖h‖⁻¹ • h, mem_sphere_zero_iff_norm.mpr hn⟩
  have ht : ‖h‖ • (t : ℂ) = h := smul_inv_smul₀ hp.ne' h
  let g := fun a : ℝ => D (z + a • (t : ℂ)) (rightNormal t)
  have inside {a : ℝ} (ha : a ∈ uIcc 0 ‖h‖) :
      z + a • (t : ℂ) ∈ Metric.ball z ρ ∧ dist (z + a • (t : ℂ)) z < δ := by
    rw [uIcc_of_le hp.le] at ha
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ha.1] using
      lt_min_iff.mp (ha.2.trans_lt hh)
  have hi : IntervalIntegrable g volume 0 ‖h‖ := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_of_forall_continuousAt fun a ha => ?_
    have line : ContinuousAt (fun x : ℝ => z + x • (t : ℂ)) a :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact ((smooth _ (inside ha).1).comp (f := fun x : ℝ => z + x • (t : ℂ)) line).clm_apply
      continuousAt_const
  have value : v (z + h) - v z = ∫ a in (0 : ℝ)..‖h‖, g a := by
    obtain ⟨q, hq, hqR⟩ := ((edge t ‖h‖ ⟨hp, (lt_min_iff.mp hh).1⟩).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR))).exists
    rw [ht] at hq
    rw [hq]
    apply intervalIntegral.integral_congr
    intro a ha
    obtain ⟨m, X, f, hm, law⟩ := laws _ (inside ha).1 t
    exact law.chordDensity_eq_derivative hqR (diff _ (inside ha).1)
  have hc : ((D z).comp clockwise) h = ∫ _a in (0 : ℝ)..‖h‖, D z (rightNormal t) := by
    have hc' : clockwise (t : ℂ) = rightNormal t := by
      simp [clockwise, rightNormal]
    rw [intervalIntegral.integral_const, sub_zero, ← hc', ← map_smul, ← map_smul, ht]
    rfl
  change ‖v (z + h) - v z - ((D z).comp clockwise) h‖ ≤ ε * ‖h‖
  rw [value, hc, ← intervalIntegral.integral_sub hi (intervalIntegrable_const (c := D z (rightNormal t)))]
  have err (a : ℝ) (ha : a ∈ uIoc 0 ‖h‖) : ‖g a - D z (rightNormal t)‖ ≤ ε := by
    have hnear := near (inside (uIoc_subset_uIcc ha)).2
    rw [dist_eq_norm] at hnear
    change ‖(D (z + a • (t : ℂ)) - D z) (rightNormal t)‖ ≤ ε
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa [rightNormal, norm_mul] using hnear.le
  simpa [abs_of_pos hp] using intervalIntegral.norm_integral_le_of_norm_le_const err

end BrownianGeometry
