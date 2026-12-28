import BrownianGeometry.RegressionMoments

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! On concentric circles, the angular increment is independent of the
starting angle by rotation. Its Fourier moments are real by stopping the
powers, which yields reflection symmetry without an extra hypothesis on
the sample space. -/

private abbrev AngleGroup := AddCircle (2 * π)

private def expectedMode (ν : Measure AngleGroup) [IsProbabilityMeasure ν] :
    C(AngleGroup, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t ∂ν
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
    1 fun f => by
      change ‖∫ t, f t ∂ν‖ ≤ 1 * ‖f‖
      simpa using norm_integral_le_of_norm_le_const
        (μ := ν) (f := ⇑f) (ae_of_all ν f.norm_coe_le_norm)

private theorem reflection_by_modes (ν : Measure AngleGroup) [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, (∫ t, fourier (k : ℤ) t ∂ν) =
      conj (∫ t, fourier (k : ℤ) t ∂ν)) : ν.IsNegInvariant := by
  let ρ := ν.map Neg.neg
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_neg.aemeasurable
  have eq (k : ℕ) : (∫ t, fourier (k : ℤ) t ∂ρ) = ∫ t, fourier (k : ℤ) t ∂ν := by
    unfold ρ
    rw [integral_map measurable_neg.aemeasurable (fourier (k : ℤ)).continuous.aestronglyMeasurable]
    have hn (t : AngleGroup) : fourier (k : ℤ) (-t) = fourier (-(k : ℤ)) t := by
      rw [fourier_apply, fourier_apply, smul_neg, neg_smul]
    simp_rw [hn, fourier_neg, integral_conj]
    exact (h k).symm
  have he : expectedMode ρ = expectedMode ν := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top) ?_
    rintro _ ⟨n, rfl⟩
    change (∫ t, fourier n t ∂ρ) = ∫ t, fourier n t ∂ν
    cases n with
    | ofNat k => exact eq k
    | negSucc k =>
      have hk := eq (k+1)
      rw [Nat.cast_succ] at hk
      simp_rw [Int.negSucc_eq, fourier_neg, integral_conj, hk]
  constructor
  change ρ = ν
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AngleGroup, ℂ) := ⟨fun t => ↑(f t), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := DFunLike.congr_fun he g
  change (∫ t, (f t : ℂ) ∂ρ) = ∫ t, (f t : ℂ) ∂ν at hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at hg
  exact Complex.ofReal_injective hg

private lemma independent_angle {a d : W → AngleGroup} (ha : Measurable a)
    (hd : Measurable d) (hu : μ.map a = haarAddCircle)
    (hi : ∀ t : AngleGroup, ∃ g : W → W, MeasurePreserving g μ μ ∧
       ∀ᵐ w ∂μ, a (g w) = t + a w ∧ d (g w) = d w) :
    IndepFun a d μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let E := {p : AngleGroup × W | p.1 + a p.2 ∈ A ∧ d p.2 ∈ B}
  have me : MeasurableSet E :=
    ((measurable_fst.add (ha.comp measurable_snd)) hA).inter ((hd.comp measurable_snd) hB)
  have first (t : AngleGroup) :
      μ (Prod.mk t ⁻¹' E) = μ (a ⁻¹' A ∩ d ⁻¹' B) := by
    obtain ⟨g, mg, hg⟩ := hi t
    rw [← mg.map_eq, Measure.map_apply mg.measurable (measurable_prodMk_left me),
      Measure.map_apply mg.measurable ((ha hA).inter (hd hB))]
    rw [← Measure.map_apply mg.measurable (measurable_prodMk_left me), mg.map_eq]
    apply measure_congr
    filter_upwards [hg] with w hw
    change (t + a w ∈ A ∧ d w ∈ B) = (a (g w) ∈ A ∧ d (g w) ∈ B)
    rw [hw.1, hw.2]
  let ν := @haarAddCircle (2 * π) _
  have second (w : W) : ν ((fun t => (t,w)) ⁻¹' E) =
      (d ⁻¹' B).indicator (fun _ => ν A) w := by
    by_cases hw : d w ∈ B
    · rw [indicator_of_mem (show w ∈ d ⁻¹' B from hw)]
      convert measure_preimage_add_right ν (a w) A using 2
      ext t
      simp [E, hw]
    · rw [indicator_of_notMem (show w ∉ d ⁻¹' B from hw)]
      simp [E, preimage, hw]
  have e := (Measure.prod_apply (μ := ν) (ν := μ) me).symm.trans (Measure.prod_apply_symm me)
  simp_rw [first, second] at e
  have mA : μ (a ⁻¹' A) = ν A := by rw [← Measure.map_apply ha hA, hu]
  rw [mA]
  simpa only [lintegral_const, measure_univ, mul_one, lintegral_indicator_const (hd hB)] using e

private lemma fourier_pow (k : ℕ) (t : AngleGroup) :
    fourier (k : ℤ) t = (t.toCircle : ℂ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ, fourier_one]

namespace PlanarMotion

lemma increment_mode (h : PlanarMotion F μ X) (hs : 0 < s) (hr : s ≤ r) (k : ℕ) :
    (∫ w, fourier (k : ℤ) (hitAngle X r w - hitAngle X s w) ∂μ) =
      ((s : ℂ) / r)^k := by
  let D := fun w => ((↑(direction X s w)⁻¹ : ℂ))^k
  have md : Measurable[(h.stop_circleTime s).measurableSpace] D := by
    letI : MeasurableSpace Circle := borel Circle
    letI : BorelSpace Circle := ⟨rfl⟩
    have hc : Continuous (fun t : Circle => (↑t⁻¹ : ℂ)) :=
      (show Continuous (fun t : Circle => (t : ℂ)) from continuous_subtype_val).comp
        continuous_inv
    exact (hc.measurable.comp (h.direction_observable s)).pow_const k
  have hD (w) : ‖D w‖ ≤ 1 := by simp [D]
  refine Eq.trans ?_ ((h.direction_moment hs hr md hD k).trans ?_)
  · apply integral_congr_ae
    filter_upwards with w
    have e : (hitAngle X r w - hitAngle X s w).toCircle =
        (direction X s w)⁻¹ * direction X r w := by
      apply mul_left_cancel (a := direction X s w)
      rw [mul_inv_cancel_left]
      unfold direction
      rw [← AddCircle.toCircle_add, add_sub_cancel]
    rw [fourier_pow, e, Circle.coe_mul, mul_pow]
  · have e (w) : D w * ((↑s / ↑r : ℂ) * ↑(direction X s w)) ^ k = ((↑s / ↑r : ℂ))^k := by
      unfold D
      rw [← mul_pow, mul_left_comm, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
    simp [e]

omit [IsProbabilityMeasure μ] in
lemma angle_rotates (h : PlanarMotion F μ X) (hs : 0 < s) {t : ℝ} {g : W → W}
    (mg : MeasurePreserving g μ μ)
    (rot : ∀ᵐ w ∂μ, ∀ u ≥ 0, X u (g w) = (Circle.exp t : ℂ) * X u w) :
    ∀ᵐ w ∂μ, hitAngle X s (g w) = (t : AngleGroup) + hitAngle X s w := by
  filter_upwards [rot, h.hit_direction hs, mg.quasiMeasurePreserving.ae (h.hit_direction hs)]
    with w hw hx hy
  apply AddCircle.injective_toCircle (by positivity)
  rw [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    div_self (show 2 * π ≠ 0 by positivity), one_mul]
  apply Subtype.ext
  change (direction X s (g w) : ℂ) = (↑(Circle.exp t * direction X s w) : ℂ)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [← hy, Circle.coe_mul, mul_left_comm (↑s : ℂ), ← hx]
  exact hit_rotates _ hw (exitTime_nonneg _ _)

lemma increment_independent (h : PlanarMotion F μ X) (hs : 0 < s) (hr : 0 < r) :
    IndepFun (hitAngle X s) (fun w => hitAngle X r w - hitAngle X s w) μ := by
  refine independent_angle (h.angle_measurable s)
    ((h.angle_measurable r).sub (h.angle_measurable s)) (h.angle_uniform hs) ?_
  intro t
  induction t using QuotientAddGroup.induction_on with
  | _ t =>
    obtain ⟨g, mg, rot⟩ := h.rotations t
    refine ⟨g, mg, ?_⟩
    filter_upwards [h.angle_rotates hs mg rot, h.angle_rotates hr mg rot] with w hw hw'
    exact ⟨hw, by rw [hw', hw, add_sub_add_left_eq_sub]⟩

lemma increment_symmetric (h : PlanarMotion F μ X) (hs : 0 < s) (hr : s ≤ r) :
    (μ.map (fun w => hitAngle X r w - hitAngle X s w)).IsNegInvariant := by
  have hm := (h.angle_measurable r).sub (h.angle_measurable s)
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  apply reflection_by_modes
  intro k
  rw [integral_map hm.aemeasurable (fourier (k : ℤ)).continuous.aestronglyMeasurable,
    h.increment_mode hs hr k]
  simp

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- The Brownian directions at two successive radii have exchangeable
joint law. The motion is assumed invariant only under rotations. -/
theorem direction_exchange (h : PlanarMotion F μ X) (hs : 0 < s) (hr : s ≤ r) :
    IdentDistrib (fun w => (direction X s w, direction X r w))
      (fun w => (direction X r w, direction X s w)) μ μ := by
  haveI : (μ.map (hitAngle X s)).IsAddRightInvariant := by
    rw [h.angle_uniform hs]
    infer_instance
  haveI := h.increment_symmetric hs hr
  have e := exchangeable_of_symmetry (h.angle_measurable s)
    (h.angle_measurable r) (h.increment_independent hs (hs.trans_le hr))
  exact e.comp ((AddCircle.continuous_toCircle.measurable.comp measurable_fst).prodMk
    (AddCircle.continuous_toCircle.measurable.comp measurable_snd))

end PlanarMotion

end
end BrownianGeometry
