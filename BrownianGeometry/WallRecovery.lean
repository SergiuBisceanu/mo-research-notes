import BrownianGeometry.WallStop
import BrownianGeometry.WallProfile

/-!
The exit law returned by the boundary correspondence has bounded,
atomless support. Returning the strip exit and taking its moments gives
the regularity used by the inverse argument. The only analytic and
topological inputs to the construction below are stated in WallData.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

variable {Ω U : Set ℂ} {H back : ℂ → ℂ}

def returnedLaw (μ : Measure W) (X : ℝ → W → ℂ) (back : ℂ → ℂ) (s : ℂ) :=
  (stripLaw μ X s).map back

namespace PlanarMotion

theorem stripLaw_frontier (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    ∀ᵐ z ∂stripLaw μ X s, z ∈ frontier verticalStrip :=
  (ae_map_iff (h.stripExit_measurable s).aemeasurable isClosed_frontier.measurableSet).mpr
    ((h.strip_exit_ae hs).mono fun _ hw => hw.2.1)

theorem returned_frontier (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip)
    (meas : Measurable back) (wall : MapsTo back (frontier verticalStrip) (frontier Ω)) :
    ∀ᵐ z ∂returnedLaw μ X back s, z ∈ frontier Ω :=
  (ae_map_iff meas.aemeasurable isClosed_frontier.measurableSet).mpr
    ((h.stripLaw_frontier hs).mono fun _ hw => wall hw)

variable [IsProbabilityMeasure μ]

theorem returned_noAtoms (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip)
    (meas : Measurable back) (sep : InjOn back (frontier verticalStrip)) :
    NoAtoms (returnedLaw μ X back s) := by
  letI := h.stripLaw_noAtoms hs
  constructor
  intro b
  rw [returnedLaw, Measure.map_apply meas (measurableSet_singleton b)]
  by_cases hb : b ∈ back '' frontier verticalStrip
  · obtain ⟨z,hz,rfl⟩ := hb
    refine le_zero_iff.mp ((measure_mono_ae ?_).trans_eq
      (measure_singleton (μ := stripLaw μ X s) z))
    filter_upwards [h.stripLaw_frontier hs] with v hv
    exact fun eq => sep hv hz eq
  · refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [h.stripLaw_frontier hs] with v hv
    exact fun eq => hb ⟨v,hv,eq⟩

theorem returned_smooth (h : PlanarMotion F μ X)
    (meas : Measurable back) {M : ℝ} (bd : ∀ z, ‖back z‖ ≤ M) :
    ContDiffOn ℝ ∞ (fun t => exitMean (returnedLaw μ X back t)) verticalStrip ∧
    ContDiffOn ℝ ∞ (fun t => exitSecond (returnedLaw μ X back t)) verticalStrip := by
  constructor
  · unfold exitMean returnedLaw
    simp_rw [integral_map (f := fun z => z) meas.aemeasurable measurable_id.aestronglyMeasurable]
    exact h.stripLaw_smooth meas bd
  · let f := fun z => ((‖back z‖ ^ 2 : ℝ) : ℂ)
    have hm : Measurable f := Complex.continuous_ofReal.measurable.comp (meas.norm.pow_const _)
    have bf (z : ℂ) : ‖f z‖ ≤ M^2 := by
      unfold f
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (bd z) _
    have hi := Complex.reCLM.contDiff.comp_contDiffOn (h.stripLaw_smooth hm bf)
    apply hi.congr
    intro t _
    unfold exitSecond returnedLaw
    rw [integral_map (f := fun z => ‖z‖ ^ 2) meas.aemeasurable
      (measurable_id.norm.pow_const (2 : ℕ)).aestronglyMeasurable]
    simp only [Function.comp_apply, f, integral_complex_ofReal, Complex.reCLM_apply, Complex.ofReal_re]

theorem domain_mean (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bd : Bornology.IsBounded Ω) (hs : s ∈ Ω) :
    exitMean (domainLaw μ X Ω s) = s :=
  (h.domain_stopped ho bd hs).mean

end PlanarMotion

/-- Inputs still needed to pass from the translated Brownian paths to
a chart. The returned law has not been postulated to be regular or atomless,
and no derivative of its mean or variance is assumed. The wall inverse
is extended by a bounded measurable function off the two walls. -/
structure WallData (μ : Measure W) (X : ℝ → W → ℂ) (Ω : Set ℂ) (H back : ℂ → ℂ) : Prop where
  domain : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  into : MapsTo H Ω verticalStrip
  support : StripSupport Ω verticalStrip H
  dH : ∀ y ∈ Ω, DifferentiableAt ℝ H y
  concentration : ∀ b ∈ frontier Ω, Concentrates (domainLaw μ X Ω) Ω b
  meas : Measurable back
  wall : MapsTo back (frontier verticalStrip) (frontier Ω)
  sep : InjOn back (frontier verticalStrip)
  finite : ∃ M, ∀ z, ‖back z‖ ≤ M
  identify : ∀ y ∈ Ω, returnedLaw μ X back (H y) = domainLaw μ X Ω y

namespace WallData

variable [IsProbabilityMeasure μ] (d : WallData μ X Ω H back) (h : PlanarMotion F μ X)

/-- Actual stopped law, full strip distribution and both returned moments. -/
def chart : ExitChart Ω verticalStrip where
  H := H
  μ := domainLaw μ X Ω
  ν := returnedLaw μ X back
  M := d.finite.choose
  domain := d.domain
  strip := isOpen_verticalStrip
  into := d.into
  support := d.support
  probability := fun s _ => by
    letI := h.stripLaw_probability s
    exact Measure.isProbabilityMeasure_map d.meas.aemeasurable
  atomless := fun _ hs => h.returned_noAtoms hs d.meas d.sep
  bounded := fun s _ => (ae_map_iff d.meas.aemeasurable
    (measurableSet_le measurable_id.norm measurable_const)).mpr
      (ae_of_all _ d.finite.choose_spec)
  identify := d.identify
  stopped := fun _ hy => h.domain_stopped d.domain d.bounded hy
  concentration := d.concentration
  dH := d.dH
  dMean := fun _ hs =>
    (((h.returned_smooth d.meas d.finite.choose_spec).1.differentiableOn
      (by simp)) _ hs).differentiableAt (isOpen_verticalStrip.mem_nhds hs)
  second := (h.returned_smooth d.meas d.finite.choose_spec).2.continuousOn

variable {K g : ℂ → ℂ} (e : WallData μ X U K g)

include h d

theorem bijective : BijOn H Ω verticalStrip := (d.chart h).bijective

theorem inverse (hs : s ∈ verticalStrip) :
    exitMean (returnedLaw μ X back s) ∈ Ω ∧
      H (exitMean (returnedLaw μ X back s)) = s :=
  (d.chart h).inverse hs

omit [IsProbabilityMeasure μ] in
theorem labeled_exit {A : Fin 3 → Set ℂ} (meas : ∀ j, MeasurableSet (A j))
    (labels : ∀ z ∈ frontier verticalStrip, ∀ j, back z ∈ A j ↔ z ∈ wallLabels j)
    (hs : s ∈ Ω) :
    arcProbabilities (domainLaw μ X Ω s) A =
      arcProbabilities (stripLaw μ X (H s)) wallLabels := by
  funext j
  unfold arcProbabilities
  rw [← d.identify s hs, returnedLaw, measureReal_def, Measure.map_apply d.meas (meas _)]
  apply measureReal_congr
  filter_upwards [h.stripLaw_frontier (d.into hs)] with z hz
  exact propext (labels z hz j)

/-- Each of the two domains carries precisely the same probability triangle
as the actual strip process. -/
theorem triangle {A : Fin 3 → Set ℂ} (meas : ∀ j, MeasurableSet (A j))
    (labels : ∀ z ∈ frontier verticalStrip, ∀ j, back z ∈ A j ↔ z ∈ wallLabels j) :
    BijOn (fun s => arcProbabilities (domainLaw μ X Ω s) A) Ω
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} := by
  have B := h.strip_bijective.comp (d.bijective h)
  exact B.congr (fun _ hs => (d.labeled_exit h meas labels hs).symm)

include e

/-- Two label-preserving wall correspondences give a unique match. -/
theorem matching {A E : Fin 3 → Set ℂ} (ma : ∀ j, MeasurableSet (A j))
    (me : ∀ j, MeasurableSet (E j))
    (la : ∀ z ∈ frontier verticalStrip, ∀ j, back z ∈ A j ↔ z ∈ wallLabels j)
    (le : ∀ z ∈ frontier verticalStrip, ∀ j, g z ∈ E j ↔ z ∈ wallLabels j)
    (hs : s ∈ Ω) :
    ∃! t, t ∈ U ∧ arcProbabilities (domainLaw μ X U t) E =
      arcProbabilities (domainLaw μ X Ω s) A := by
  have D := d.triangle h ma la
  have B := e.triangle h me le
  obtain ⟨t, ht, eq⟩ := B.surjOn (D.mapsTo hs)
  exact ⟨t, ⟨ht, eq⟩, fun _ hw => B.injOn hw.1 ht (hw.2.trans eq.symm)⟩

/-- The extension of the two wall correspondences intertwines the
returned exit laws without any additional transfer hypothesis. -/
theorem boundaryMatch {φ : ℂ → ℂ}
    (bij : BijOn φ (frontier Ω) (frontier U))
    (cont : ContinuousOn φ (frontier Ω)) (meas : Measurable φ)
    (eq : ∀ z ∈ frontier verticalStrip, φ (back z) = g z) :
    (d.chart h).BoundaryMatch (e.chart h) φ := by
  refine ⟨bij, cont, meas, ?_, ?_⟩
  · intro y hy
    change ∀ᵐ z ∂domainLaw μ X Ω y, z ∈ frontier Ω
    rw [← d.identify y hy]
    exact h.returned_frontier (d.into hy) d.meas d.wall
  · intro y hy
    change (returnedLaw μ X back y).map φ = returnedLaw μ X g y
    rw [returnedLaw, returnedLaw, Measure.map_map meas d.meas]
    exact Measure.map_congr ((h.stripLaw_frontier hy).mono fun _ hz => eq _ hz)

end WallData
end
end BrownianGeometry
