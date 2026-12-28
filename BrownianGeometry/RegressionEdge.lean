import BrownianGeometry.RegressionSweep

/-! # Edge contributions to the crossing count -/

open MeasureTheory ProbabilityTheory Set Real Topology Metric Filter
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

namespace Edge

variable (z : ℂ) (t : Circle) (b r : ℝ)
  [MeasurableSpace Circle] [BorelSpace Circle]

lemma crossing_measurable : Measurable (crossing z t b r) := by
  have hn : Measurable (fun p : ℂ × Circle => normalComponent t p.2) :=
    (projection_measurable t).comp measurable_snd
  exact (hn.div hn.abs).indicator (compact_sweep z t b r).measurableSet

theorem integrated_sweep (ν : Measure Circle) [IsProbabilityMeasure ν]
    (h : ℂ → ℝ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) (bl : 0 ≤ b) (rp : 0 ≤ r) :
    4 / r ^ 2 * (∫ ξ, ∫ x, crossing z t b r (x,ξ) * h (x + r • (ξ : ℂ)) ∂volume ∂ν) =
      ∫ a in (0 : ℝ)..b, chordDensity ν (normalComponent t)
        (fun s ξ => h (z + a • (t : ℂ) + s • (ξ : ℂ))) r := by
  let f := fun (ξ : Circle) (a s : ℝ) => normalComponent t ξ *
    h (z + a • (t : ℂ) + s • (ξ : ℂ))
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have hh {D : Type} [MeasurableSpace D] (m : Measure D) [IsFiniteMeasure m]
      {x : D → Circle} {a s : D → ℝ} (hx : Measurable x) (ha : Measurable a)
      (hs : Measurable s) : Integrable (fun d => f (x d) (a d) (s d)) m := by
    have hg : Measurable (fun d => f (x d) (a d) (s d)) :=
      ((projection_measurable t).comp hx).mul
        (hm.comp ((measurable_const.add (ha.smul measurable_const)).add
          (hs.smul (hc.measurable.comp hx))))
    refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ ?_)
    intro d
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (projection_bound _ _)).trans (hb _)
  let A : Measure ℝ := volume.restrict (Icc (0 : ℝ) b)
  let S : Measure ℝ := volume.restrict (Icc (0 : ℝ) r)
  have sw : (∫ ξ, ∫ a, ∫ s, f ξ a s ∂S ∂A ∂ν) =
      ∫ a, ∫ s, ∫ ξ, f ξ a s ∂ν ∂S ∂A := by
    have hi := hh ((ν.prod A).prod S) measurable_fst.fst measurable_fst.snd measurable_snd
    refine (integral_integral_swap (f := fun ξ a => ∫ s, f ξ a s ∂S)
      hi.integral_prod_left).trans ?_
    apply integral_congr_ae
    filter_upwards with a
    exact integral_integral_swap
      (f := fun ξ s => f ξ a s)
      (hh (ν.prod S) measurable_fst (measurable_const (a := a)) measurable_snd)
  simp_rw [sweep_integral_coords z t b r _ h hm hb]
  rw [sw, ← integral_const_mul]
  simp only [A, S, f, chordDensity, intervalIntegral.integral_of_le bl,
    intervalIntegral.integral_of_le rp, integral_Icc_eq_integral_Ioc]

omit [MeasurableSpace Circle] [BorelSpace Circle] in
lemma clear {Ω : Set ℂ} (fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ Ω)
    {x : ℂ} {ξ : Circle} (hx : (x,ξ) ∈ sweep z t b r) :
    closedBall x r ⊆ Ω := by
  obtain ⟨u, hu, rfl⟩ := (mem_sweep z t b r ξ x).mp hx
  change u.re ∈ Icc 0 b ∧ u.im ∈ Icc 0 r at hu
  intro y hy
  apply fit _ hu.1
  apply mem_closedBall.mpr
  refine (dist_triangle _ (start z t r ξ u) _).trans ?_
  have h : dist (start z t r ξ u) (z + u.re • (t : ℂ)) = r - u.im := by
    rw [dist_eq_norm]
    have eq : start z t r ξ u - (z + u.re • (t : ℂ)) = (u.im - r) • (ξ : ℂ) := by
      rw [start, frame_apply, sub_smul]
      abel
    rw [eq, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu.2.2)]
    ring
  rw [h]
  linarith [mem_closedBall.mp hy, hu.2.1]

end Edge

end
end BrownianGeometry
