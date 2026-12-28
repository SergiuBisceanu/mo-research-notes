import BrownianGeometry.RegressionChain
import Mathlib.Analysis.Complex.Conformal

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω A : Set ℂ} {x y z : ℂ}

namespace Walk

theorem near {δ : ℝ} (fit : ball x δ ⊆ Ω) (hy : y ∈ ball x δ) :
    Nonempty (Walk Ω x y) := by
  have hh : ‖y - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy
  obtain ⟨t, ht⟩ : ∃ t : Circle, ‖y - x‖ • (t : ℂ) = y - x := by
    by_cases h : y - x = 0
    · exact ⟨1, by simp [h]⟩
    have hp := norm_pos_iff.mpr h
    have hn : ‖‖y - x‖⁻¹ • (y - x)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, smul_inv_smul₀ hp.ne' _⟩
  have hi (a : ℝ) (ha : a ∈ Icc 0 ‖y - x‖) : x + a • (t : ℂ) ∈ Ω := by
    apply fit
    simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ha.1] using ha.2.trans_lt hh
  have he : x + ‖y - x‖ • (t : ℂ) = y := by rw [ht, add_sub_cancel]
  exact ⟨he ▸ edge x t _ (norm_nonneg _) hi⟩

theorem between (ho : IsOpen Ω) (pc : IsPreconnected Ω)
    (hx : x ∈ Ω) (hy : y ∈ Ω) : Nonempty (Walk Ω x y) := by
  let P := fun u v => Nonempty (Walk Ω u v) ∧ Nonempty (Walk Ω v u)
  have loc : ∀ u ∈ Ω, ∀ᶠ v in 𝓝[Ω] u, P u v := by
    intro u hu
    obtain ⟨d,pos,sub⟩ := Metric.isOpen_iff.mp ho u hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u (half_pos pos))] with v hv
    have hv' := mem_ball.mp hv
    refine ⟨near sub (mem_ball.mpr (by linarith)), near (δ := d / 2) ?_ ?_⟩
    · intro w hw
      exact sub (mem_ball.mpr ((dist_triangle w v u).trans_lt (by linarith [mem_ball.mp hw])))
    · rwa [mem_ball, dist_comm]
  exact (pc.induction₂ P loc (fun _ _ _ _ _ _ p q =>
    ⟨p.1.elim fun a => q.1.elim fun b => ⟨a.join b⟩,
      q.2.elim fun a => p.2.elim fun b => ⟨a.join b⟩⟩)
    (fun _ _ _ _ p => p.symm) hx hy).1

end Walk

namespace PlanarMotion

theorem height_exists (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (pc : IsPreconnected Ω) (geom : HasFaceDecompositions Ω) (hx : x ∈ Ω) :
    ∃ v : ℂ → ℝ, ∀ {y z : ℂ}, y ∈ Ω → z ∈ Ω → ∀ p : Walk Ω y z,
      v z - v y = p.normalIntegral (arcProbability μ X Ω A) := by
  classical
  let P := fun (y : ℂ) (hy : y ∈ Ω) => Classical.choice (Walk.between ho pc hx hy)
  refine ⟨fun y => if hy : y ∈ Ω then (P y hy).normalIntegral (arcProbability μ X Ω A)
                   else 0, ?_⟩
  intro y z hy hz p
  simp only [dif_pos hy, dif_pos hz]
  obtain ⟨back⟩ := Walk.between ho pc hz hx
  rw [h.walk_independent ho bound ha geom (P z hz) ((P y hy).join p) back,
    Walk.normal_join, add_sub_cancel_left]


lemma height_derivative (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    {v : ℂ → ℝ} (hv : ∀ {y z : ℂ}, y ∈ Ω → z ∈ Ω → ∀ p : Walk Ω y z,
      v z - v y = p.normalIntegral (arcProbability μ X Ω A)) (hz : z ∈ Ω) :
    HasFDerivAt v ((fderiv ℝ (arcProbability μ X Ω A) z).comp clockwise) z := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  obtain ⟨d,pos,sub⟩ := Metric.isOpen_iff.mp ho z hz
  have fit (w : ℂ) (hw : w ∈ ball z (d / 2)) : closedBall w (d / 2) ⊆ Ω := by
    intro a ha'
    exact sub (mem_ball.mpr ((dist_triangle a w z).trans_lt
      (by linarith [mem_ball.mp hw, mem_closedBall.mp ha'])))
  have sub' := (ball_subset_ball (half_le_self pos.le)).trans sub
  have smooth := h.arc_smooth ho bound ha
  refine height_fderiv (Ω := W) (σ := directionLaw) (D := fderiv ℝ (arcProbability μ X Ω A))
    (u := arcProbability μ X Ω A) (half_pos pos) (half_pos pos) ?_ ?_ ?_ ?_
  · intro w hw
    exact ((smooth.contDiffAt (ho.mem_nhds (sub' hw))).differentiableAt
      (by simp)).hasFDerivAt
  · intro w hw
    exact ((smooth.contDiffAt (ho.mem_nhds (sub' hw))).fderiv_right
      (m := 0) (by simp)).continuousAt
  · intro w hw t
    exact ⟨μ, direction X, arcMark Ω A w X, inferInstance, h.circle_law ho bound ha (fit w hw) t⟩
  · intro t b hb
    have hi (a : ℝ) (ha' : a ∈ Icc 0 b) : z + a • (t : ℂ) ∈ ball z (d/2) := by
      simpa [mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ha'.1] using ha'.2.trans_lt hb.2
    have he := hv hz (sub' (hi b (right_mem_Icc.mpr hb.1.le)))
      (.edge z t b hb.1.le (fun a h' => sub' (hi a h')))
    filter_upwards [Ioc_mem_nhdsGT (half_pos pos)] with r hr
    rw [he, Walk.normal_edge]
    apply intervalIntegral.integral_congr
    intro a ha'
    rw [uIcc_of_le hb.1.le] at ha'
    exact (h.chord_density ho bound ha hr.1
      ((closedBall_subset_closedBall hr.2).trans (fit _ (hi _ ha'))) t).symm


omit [IsProbabilityMeasure μ] in
lemma crossing_complex {u v : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ}
    (hu : HasFDerivAt u D z) (hv : HasFDerivAt v (D.comp clockwise) z) :
    DifferentiableAt ℂ (fun w => (u w : ℂ) + Complex.I * v w) z := by
  have he := (Complex.ofRealCLM.hasFDerivAt.comp z hu).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hv).const_mul Complex.I)
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨he.differentiableAt, ?_⟩
  change HasFDerivAt (fun w => (u w : ℂ) + Complex.I * v w) _ z at he
  rw [he.fderiv]
  simp [clockwise, Complex.I_mul_I, mul_add, ← mul_assoc, add_comm]

/-- Building the complex map from the exit side and the signed crossings.
The remaining face decomposition condition concerns planar geometry alone. -/
theorem crossing_map (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (pc : IsPreconnected Ω) (geom : HasFaceDecompositions Ω) (hx : x ∈ Ω) :
    ∃ H : ℂ → ℂ, Measurable H ∧ (∀ z, (H z).re = arcProbability μ X Ω A z) ∧
      (∀ z ∈ Ω, DifferentiableAt ℂ H z) ∧
      ∀ {y : ℂ} (p : Walk Ω x y) (_ : y ∈ Ω), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (H y).im = 4 / r^2 * (∫ w, p.score A X r w ∂(volume.restrict Ω).prod μ) := by
  classical
  obtain ⟨v,hv⟩ := h.height_exists ho bound ha pc geom hx
  let V := Ω.piecewise (fun z => v z - v x) (fun _ => 0)
  have hd (z : ℂ) (hz : z ∈ Ω) := h.height_derivative ho bound ha hv hz
  have cv : ContinuousOn (fun z => v z - v x) Ω :=
    (continuousOn_of_forall_continuousAt (fun z hz => (hd z hz).continuousAt)).sub
      continuousOn_const
  have mv : Measurable V := cv.measurable_piecewise continuousOn_const ho.measurableSet
  refine ⟨fun z => (arcProbability μ X Ω A z : ℂ) + Complex.I * V z, ?_,
    fun _ => by simp, ?_, ?_⟩
  · exact (Complex.continuous_ofReal.measurable.comp (h.prob_measurable ho ha)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp mv))
  · intro z hz
    refine crossing_complex (((h.arc_smooth ho bound ha).contDiffAt (ho.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt ?_
    apply ((hd z hz).sub_const (v x)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw
    exact piecewise_eq_of_mem _ _ _ hw
  · intro y p hy
    filter_upwards [h.crossing_stable ho bound ha p] with r hr
    simpa [V, hy, hr] using hv hx hy p

end PlanarMotion

end
end BrownianGeometry
