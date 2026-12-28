import BrownianGeometry.RegressionTurn
import BrownianGeometry.RegressionHeight
import BrownianGeometry.SupportJordan
import Mathlib.Topology.Separation.Connected

open MeasureTheory ProbabilityTheory Set Real Topology Filter Metric Complex
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

/-! # The faces of a polygonal walk

Use the level sets of the winding number. This groups faces of the same
multiplicity together, even for walks with overlaps and self-intersections.
A ray in the exterior Schoenflies coordinates leads to infinity without
meeting the walk, so every nonzero level lies inside a compact subset of
the original region. -/

namespace Walk

variable {Ω : Set ℂ} {x y : ℂ}

lemma trace_nonempty (g : Walk Ω x y) : g.traceSet.Nonempty := by
  induction g with
  | edge z t b hb hi => exact ⟨_, 0, left_mem_Icc.mpr hb, rfl⟩
  | join p q hp hq => exact hp.mono subset_union_left

lemma turn_constant (g : Walk Ω x x) {f : ℝ → ℂ} (hf : Continuous f)
    (miss : ∀ t ≥ 1, f t ∉ g.traceSet) {s : ℝ} (hs : 1 ≤ s) :
    g.turn (f s) = g.turn (f 1) := by
  obtain ⟨n,c,_,levels⟩ := g.turn_levels
  have hc : ContinuousOn (g.turn ∘ f) (Ici 1) :=
    continuousOn_of_forall_continuousAt (fun t ht =>
      (g.turn_continuous (miss _ ht)).comp hf.continuousAt)
  have he : ((g.turn ∘ f) '' Ici 1).Finite := by
    refine (finite_range (fun i => 2 * π * (c i : ℝ))).subset ?_
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,hi⟩ := levels _ (miss t ht)
    exact ⟨i,hi.symm⟩
  by_contra hn
  exact (isPreconnected_Ici.image _ hc).infinite_of_nontrivial
    ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl),hn⟩ he

theorem turn_exterior (g : Walk Ω x x) (e : ℂ ≃ₜ ℂ) {p : ℂ}
    (outside : ∀ q ∈ g.traceSet, ‖e q‖ < ‖e p‖) : g.turn p = 0 := by
  obtain ⟨q,hq⟩ := g.trace_nonempty
  have pos := (norm_nonneg _).trans_lt (outside _ hq)
  let f := fun t : ℝ => e.symm (t • e p)
  have hf : Continuous f := by unfold f; fun_prop
  have miss (t : ℝ) (ht : 1 ≤ t) : f t ∉ g.traceSet := by
    intro ht'
    have h := outside _ ht'
    simp only [f, e.apply_symm_apply, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht)] at h
    exact h.not_ge (le_mul_of_one_le_left pos.le ht)
  have far : Tendsto f atTop (cocompact ℂ) := by
    apply e.symm.isClosedEmbedding.tendsto_cocompact.comp
      (f := fun t : ℝ => t • e p)
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_id.atTop_mul_const pos).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [Real.norm_of_nonneg ht]
  have tend : Tendsto (g.turn ∘ f) atTop (𝓝 (g.turn p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (by simpa [f] using (g.turn_constant hf miss ht).symm)
  exact tendsto_nhds_unique tend (g.turn_far.comp far)

theorem compact_interior {e : ℂ ≃ₜ ℂ} (g : Walk (Jordan.region e) x x) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Jordan.region e ∧ ∀ p, g.turn p ≠ 0 → p ∈ K := by
  obtain ⟨z,hz,max⟩ := g.trace_compact.exists_isMaxOn g.trace_nonempty
    e.continuous.norm.continuousOn
  have hz' : ‖e z‖ < 1 := by
    simpa [Jordan.region, mem_ball] using g.trace_inside hz
  refine ⟨e.symm '' closedBall (0 : ℂ) ‖e z‖,
    (isCompact_closedBall _ _).image e.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    simpa [Jordan.region, mem_ball] using (show ‖p‖ < 1 from
      (by simpa using mem_closedBall.mp hp : ‖p‖ ≤ ‖e z‖).trans_lt hz')
  · intro p hn
    refine ⟨e p, mem_closedBall.mpr ?_, e.symm_apply_apply _⟩
    rw [dist_zero_right]
    by_contra! h
    exact hn (g.turn_exterior e (fun q hq => (max hq).trans_lt h))

end Walk

namespace Jordan

/-- Decompose every sufficiently short crossing of a closed walk into
outward crossings of its winding levels, with signs and multiplicities. -/
theorem face_decompositions (e : ℂ ≃ₜ ℂ) : HasFaceDecompositions (region e) := by
  intro x g
  obtain ⟨K,hK,sub,inside⟩ := g.compact_interior
  obtain ⟨δ,hd,hδ⟩ := hK.exists_cthickening_subset_open (isOpen_region e) sub
  obtain ⟨n,c,hc,levels⟩ := g.turn_levels
  let D := fun i => {z | g.turn z = 2 * π * c i ∧ g.turn z ≠ 0}
  have meas (i : Fin n) : MeasurableSet (D i) :=
    (measurableSet_eq_fun g.turn_measurable measurable_const).inter
      (measurableSet_eq_fun g.turn_measurable measurable_const).compl
  have pos : 0 < 2 * π := by positivity
  have rep (p : ℂ) (hp : p ∉ g.traceSet) :
      2 * π * (∑ i, (c i : ℝ) * (D i).indicator (fun _ => (1 : ℝ)) p) = g.turn p := by
    obtain ⟨i,hi⟩ := levels _ hp
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases hn : g.turn p = 0
      · simp [D,hn]
      · rw [indicator_of_mem (show p ∈ D i from ⟨hi,hn⟩), mul_one, hi]
    · intro j _ hj
      have hnj : p ∉ D j := by
        intro h
        have eq := mul_left_cancel₀ pos.ne' (h.1.symm.trans hi)
        exact hj (hc (by exact_mod_cast eq))
      rw [indicator_of_notMem hnj, mul_zero]
  filter_upwards [Ioc_mem_nhdsGT (half_pos hd)] with r hr
  refine ⟨n,D,c,meas,?_,?_⟩
  · intro i z hz
    refine (closedBall_subset_closedBall (by linarith [hr.2] : 2*r ≤ δ)).trans ?_
    exact (closedBall_subset_cthickening (inside z hz.2) δ).trans hδ
  · intro ξ
    have away : ∀ᵐ p : ℂ, p ∉ g.traceSet := by
      simpa only [ae_iff, not_not, setOf_mem_eq] using g.trace_null
    apply ae_restrict_of_ae
    filter_upwards [g.turn_cross ξ hr.1, away, (measurePreserving_add_right volume
      (r • (ξ : ℂ))).quasiMeasurePreserving.ae away] with p hp ha hb
    apply mul_left_cancel₀ pos.ne'
    simp only [flux, mul_sub, Finset.sum_sub_distrib]
    rw [rep p ha, rep _ hb, hp]

end Jordan

namespace PlanarMotion

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {A : Set ℂ} {x : ℂ}

/-- On a Jordan domain the imaginary part is the stabilized signed
Brownian count along *every* polygonal walk from the chosen origin. -/
theorem jordan_crossing_map (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ)
    (ha : MeasurableSet A) (hx : x ∈ Jordan.region e) :
    ∃ H : ℂ → ℂ, Measurable H ∧ (∀ z, (H z).re = arcProbability μ X (Jordan.region e) A z) ∧
      (∀ z ∈ Jordan.region e, DifferentiableAt ℂ H z) ∧
      ∀ {y : ℂ} (p : Walk (Jordan.region e) x y) (_ : y ∈ Jordan.region e),
        ∀ᶠ r in 𝓝[>] (0 : ℝ), (H y).im =
          4 / r^2 * (∫ w, p.score A X r w ∂(volume.restrict (Jordan.region e)).prod μ) :=
  h.crossing_map (Jordan.isOpen_region e) (Jordan.bounded_region e) ha
    (Jordan.connected_region e) (Jordan.face_decompositions e) hx

end PlanarMotion

end
end BrownianGeometry
