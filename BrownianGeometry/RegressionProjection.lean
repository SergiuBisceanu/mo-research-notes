import BrownianGeometry.RegressionSymmetry

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! The conditional expectations at both stops. -/

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- Probability Haar measure on the circle, in complex coordinates. -/
def directionLaw : Measure Circle :=
  (@haarAddCircle (2 * π) _).map AddCircle.toCircle

instance : IsProbabilityMeasure directionLaw :=
  Measure.isProbabilityMeasure_map AddCircle.continuous_toCircle.measurable.aemeasurable

instance : directionLaw.IsMulLeftInvariant := by
  constructor
  intro t
  obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle
    (show 2 * π ≠ 0 by positivity)).surjective t
  rw [AddCircle.homeomorphCircle_apply] at ha
  have hh : (fun v => t * v) ∘ AddCircle.toCircle =
      AddCircle.toCircle ∘ (fun x => a + x) := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, AddCircle.toCircle_add, ha]
  unfold directionLaw
  rw [Measure.map_map (by fun_prop) AddCircle.continuous_toCircle.measurable, hh,
      ← Measure.map_map AddCircle.continuous_toCircle.measurable (by fun_prop),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]

lemma projection_measurable (t : Circle) : Measurable (normalComponent t) := by
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  exact (Complex.continuous_im.comp (hc.comp (continuous_const.mul continuous_id))).neg.measurable

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma projection_bound (t x : Circle) : ‖normalComponent t x‖ ≤ 1 := by
  rw [normalComponent, norm_neg, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans_eq (t⁻¹ * x).norm_coe

omit [IsProbabilityMeasure μ] [MeasurableSpace Circle] [BorelSpace Circle] in
lemma integral_mul_ind (S : Set W) (hm : MeasurableSet S) (f : W → ℂ) :
    (∫ w, S.indicator (fun _ => (1 : ℂ)) w * f w ∂μ) = ∫ w in S, f w ∂μ := by
  simp_rw [← indicator_mul_left S (fun _ => (1 : ℂ)) f, one_mul, integral_indicator hm]

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma unit_ind_bound {α : Type*} (S : Set α) (w : α) :
    ‖S.indicator (fun _ => (1 : ℂ)) w‖ ≤ 1 := by
  by_cases hw : w ∈ S <;> simp [hw]

namespace PlanarMotion

lemma direction_law (h : PlanarMotion F μ X) (hr : 0 < r) :
    IdentDistrib (direction X r) id μ directionLaw := by
  refine ⟨(h.direction_measurable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id, directionLaw, ← h.angle_uniform hr,
    Measure.map_map AddCircle.continuous_toCircle.measurable (h.angle_measurable r)]
  rfl

omit [IsProbabilityMeasure μ] [MeasurableSpace Circle] [BorelSpace Circle] in
lemma observed_earlier (h : PlanarMotion F μ X) (hr : 0 < r) (le : s ≤ r) :
    (h.stop_circleTime s).measurableSpace ≤ (h.stop_circleTime r).measurableSpace := by
  have leae : ∀ᵐ w ∂μ, circleTime X s w ≤ circleTime X r w := by
    filter_upwards [h.hit_norm hr] with w hw
    exact csInf_le ⟨0, fun _ ht => ht.1⟩
      ⟨exitTime_nonneg _ _, fun hy =>
        (mem_ball.mp hy).not_ge (by rw [dist_zero_right]; exact le.trans_eq hw.symm)⟩
  intro B hB t
  have hm := (hB t).inter (h.stop_circleTime r t)
  have he : (B ∩ {w | circleTime X s w ≤ t} ∩ {w | circleTime X r w ≤ t} : Set W)
      =ᵐ[μ] (B ∩ {w | circleTime X r w ≤ t} : Set W) := by
    filter_upwards [leae] with w hw
    exact propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hw.trans h.2⟩, h.2⟩⟩
  obtain ⟨hl, hm'⟩ := ae_eq_set.mp he
  refine ((hm.diff (h.complete t _ hl)).union (h.complete t _ hm')).congr ?_
  ext w
  simp only [mem_union, mem_diff]
  tauto

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma direction_integral (h : PlanarMotion F μ X) (hs : 0 < s) (hr : s ≤ r)
    {B : Set W} (hB : MeasurableSet[(h.stop_circleTime s).measurableSpace] B) :
    (∫ w in B, (direction X r w : ℂ) ∂μ) =
      (↑(s / r) : ℂ) * ∫ w in B, (direction X s w : ℂ) ∂μ := by
  have eq := h.direction_moment hs hr (measurable_const.indicator hB) (unit_ind_bound B) 1
  have mb := (h.stop_circleTime s).measurableSpace_le B hB
  simp only [pow_one] at eq
  rw [integral_mul_ind B mb, integral_mul_ind B mb, integral_const_mul] at eq
  exact eq.trans (by rw [Complex.ofReal_div])

lemma projected_integral (h : PlanarMotion F μ X) (t : Circle) (u : ℝ) (B : Set W) :
    (∫ w in B, normalComponent t (direction X u w) ∂μ) =
      -((↑t⁻¹ : ℂ) * ∫ w in B, (direction X u w : ℂ) ∂μ).im := by
  let f := fun w => (↑t⁻¹ : ℂ) * (direction X u w : ℂ)
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have hm : Measurable f := measurable_const.mul (hc.measurable.comp (h.direction_measurable u))
  have hi : Integrable f (μ.restrict B) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ (fun _ => by simp [f]))
  simp only [normalComponent, Circle.coe_mul, integral_neg]
  rw [← integral_const_mul]
  exact congrArg Neg.neg (Complex.imCLM.integral_comp_comm hi)

lemma projected_regression (h : PlanarMotion F μ X) (t : Circle) (hs : 0 < s)
    (hr : s ≤ r) :
    μ[normalComponent t ∘ direction X r | MeasurableSpace.comap (direction X s) inferInstance]
      =ᵐ[μ] fun w => s / r * normalComponent t (direction X s w) := by
  have int (u : ℝ) : Integrable (normalComponent t ∘ direction X u) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((projection_measurable t).comp (h.direction_measurable u)).aestronglyMeasurable
      (ae_of_all _ (fun _ => projection_bound _ _))
  have hy : Measurable[MeasurableSpace.comap (direction X s) inferInstance] (direction X s) :=
    Measurable.of_comap_le le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq (h.direction_measurable s).comap_le (int r)
    (fun _ _ _ => ((int s).const_mul (s/r)).integrableOn) ?_
    (measurable_const.mul ((projection_measurable t).comp hy)).aestronglyMeasurable).symm
  intro B hB _
  have mb := (h.direction_observable s).comap_le B hB
  simp only [Function.comp_apply, integral_const_mul, h.projected_integral t _ B,
    h.direction_integral hs hr mb]
  rw [mul_left_comm]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_neg]

end PlanarMotion

end
end BrownianGeometry
