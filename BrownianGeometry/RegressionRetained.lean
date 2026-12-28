import BrownianGeometry.RegressionEdge

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {s r : ℝ}

/-! # Retaining a Brownian step
The point is sampled by area and the direction is supplied by the
actual Brownian path. If an edge has clearance 2r, every possible
crossing already starts far enough inside the domain for the trial. -/

variable {A : Set ℂ} {z : ℂ} {t : Circle} {b : ℝ}

/-- Signed crossing by the first step, retained on exit through A.
At radii with the indicated clearance this formula vanishes whenever
the disk does not fit. -/
def edgeCount (Ω A : Set ℂ) (z : ℂ) (t : Circle) (b r : ℝ)
    (X : ℝ → W → ℂ) (p : ℂ × W) :=
  Edge.crossing z t b r (p.1, direction X r p.2) * arcMark Ω A p.1 X p.2

namespace PlanarMotion

section
variable [MeasurableSpace Circle] [BorelSpace Circle]

lemma retained_direction (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r) {x : ℂ} (fit : closedBall x r ⊆ Ω)
    {g : Circle → ℝ} (hg : Measurable g) (bg : ∀ u, ‖g u‖ ≤ 1) :
    (∫ w, g (direction X r w) * arcMark Ω A x X w ∂μ) =
      ∫ v, g v * arcProbability μ X Ω A (x + r • (v : ℂ)) ∂directionLaw := by
  let D := fun w => g (direction X r w)
  have he := h.mark_conditional ho bound ha hr le_rfl fit
  have hm := ((h.direction_measurable r).prodMk (h.direction_measurable r)).comap_le
  have mg : Measurable[pairSigma (direction X r) (direction X r)] D := by
    have mp : Measurable[pairSigma (direction X r) (direction X r)]
        (fun w => (direction X r w, direction X r w)) := Measurable.of_comap_le le_rfl
    exact hg.comp mp.fst
  have hi := h.mark_integrable ho ha x
  have hi' := hi.bdd_mul (mg.mono hm le_rfl).aestronglyMeasurable ⟨1, fun _ => bg _⟩
  calc
    _ = ∫ w, μ[D * arcMark Ω A x X | pairSigma (direction X r) (direction X r)] w ∂μ := (integral_condExp hm).symm
    _ = ∫ w, D w * arcProbability μ X Ω A (x + r • (direction X r w : ℂ)) ∂μ :=
      integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left
        mg.stronglyMeasurable hi' hi).trans (he.mono fun w hw => by simp [hw]))
    _ = _ := ((h.direction_law hr).comp (hg.mul (h.radial_prob_measurable ho ha x r))).integral_eq

lemma expected_crossing (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r)
    (fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ Ω) (x : ℂ) :
    (∫ w, edgeCount Ω A z t b r X (x,w) ∂μ) =
      ∫ v, Edge.crossing z t b r (x,v) *
        arcProbability μ X Ω A (x + r • (v : ℂ)) ∂directionLaw := by
  by_cases hx : closedBall x r ⊆ Ω
  · exact h.retained_direction ho bound ha hr hx
      ((Edge.crossing_measurable z t b r).comp (measurable_const.prodMk measurable_id))
      (fun v => Edge.crossing_bound _ _ _ _ (x,v))
  · have zero (v : Circle) : Edge.crossing z t b r (x,v) = 0 :=
      indicator_of_notMem (mt (Edge.clear z t b r fit) hx) _
    simp [edgeCount, zero]

end

lemma count_integrable (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (z : ℂ) (t : Circle) (b r : ℝ) :
    Integrable (edgeCount Ω A z t b r X) ((volume.restrict Ω).prod μ) := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bound.measure_lt_top⟩
  have hm : Measurable (edgeCount Ω A z t b r X) := by
    refine ((Edge.crossing_measurable z t b r).comp
      (measurable_fst.prodMk ((h.direction_measurable r).comp measurable_snd))).mul ?_
    exact (measurable_const.indicator ha).comp ((measurable_domainHit ho).comp
      (measurable_fst.prodMk (h.trajectory_measurable.comp measurable_snd)))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
  intro p
  rw [edgeCount, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Edge.crossing_bound _ _ _ _ _)).trans ?_
  by_cases hp : domainHit Ω (p.1, trajectory X p.2) ∈ A <;> simp [arcMark, hp]


section
variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- Integrating the signed retained count first over all admissible
starts and then over the first direction gives the swept parallelogram. -/
theorem crossing_disintegrate (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r)
    (fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ Ω) :
    (∫ p, edgeCount Ω A z t b r X p ∂(volume.restrict Ω).prod μ) =
      ∫ v, ∫ x, Edge.crossing z t b r (x,v) *
        arcProbability μ X Ω A (x + r • (v : ℂ)) ∂volume ∂directionLaw := by
  let f := fun (x : ℂ) (v : Circle) =>
    Edge.crossing z t b r (x,v) * arcProbability μ X Ω A (x + r • (v : ℂ))
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bound.measure_lt_top⟩
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have hm : Measurable (Function.uncurry f) :=
    (Edge.crossing_measurable z t b r).mul ((h.prob_measurable ho ha).comp
      (measurable_fst.add (measurable_const.smul (hc.measurable.comp measurable_snd))))
  have hi : Integrable (Function.uncurry f) ((volume.restrict Ω).prod directionLaw) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ ?_)
    rintro ⟨x,v⟩
    unfold Function.uncurry f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Edge.crossing_bound _ _ _ _ _)).trans
      (h.prob_bound ho ha _)
  rw [integral_prod _ (h.count_integrable ho bound ha z t b r)]
  simp_rw [h.expected_crossing ho bound ha hr fit]
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
  · have no : (x,v) ∉ Edge.sweep z t b r :=
      fun hp => hx (Edge.clear z t b r fit hp (mem_closedBall_self hr.le))
    simp [f, Edge.crossing, no, hx]

/-- The area integral of the Brownian signed crossing count on an
individual edge gives the exact integral of the local density. -/
theorem crossing_density (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r) (hb : 0 ≤ b)
    (fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ Ω) :
    4 / r^2 * (∫ p, edgeCount Ω A z t b r X p ∂(volume.restrict Ω).prod μ) =
      ∫ a in (0 : ℝ)..b, chordDensity directionLaw (normalComponent t)
        (fun s ξ => arcProbability μ X Ω A
          (z + a • (t : ℂ) + s • (ξ : ℂ))) r := by
  rw [h.crossing_disintegrate ho bound ha hr fit]
  exact Edge.integrated_sweep _ _ _ _ _ _ (h.prob_measurable ho ha)
    (h.prob_bound ho ha) hb hr.le

end

/-- The one-edge formula from pages 2–3, for a genuine Brownian trial.
Unnormalized area cancels the area factor in the paper. -/
theorem crossing_derivative (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (hr : 0 < r) (hb : 0 ≤ b)
    (fit : ∀ a ∈ Icc 0 b, closedBall (z + a • (t : ℂ)) (2*r) ⊆ Ω) :
    4 / r^2 * (∫ p, edgeCount Ω A z t b r X p ∂(volume.restrict Ω).prod μ) =
      ∫ a in (0 : ℝ)..b, fderiv ℝ (arcProbability μ X Ω A)
        (z + a • (t : ℂ)) (rightNormal t) := by
  letI : MeasurableSpace Circle := borel Circle
  letI : BorelSpace Circle := ⟨rfl⟩
  rw [h.crossing_density ho bound ha hr hb fit]
  apply intervalIntegral.integral_congr
  intro a ha'
  rw [uIcc_of_le hb] at ha'
  exact h.chord_density ho bound ha hr
    ((closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans (fit a ha')) t

end PlanarMotion

end
end BrownianGeometry
