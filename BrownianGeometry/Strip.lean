import BrownianGeometry.Recovery
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-!
# The three strip probabilities

The horizontal path chooses a wall and a time. Independently sample a
vertical motion from zero and evaluate it at that time. The only distribution
needed for the vertical motion is its Gaussian law at each fixed positive
time. The same displacement works for all initial heights.
-/

namespace BrownianGeometry

noncomputable section

/-- The horizontal samples are taken at the integer times stopped at the
    first wall. Their a.s. limit is the indicator of the right wall. -/
structure StripTrial (x : ℝ) where
  W : Type
  V : Type
  [mW : MeasurableSpace W]
  [mV : MeasurableSpace V]
  P : Measure W
  Q : Measure V
  [probP : IsProbabilityMeasure P]
  [probQ : IsProbabilityMeasure Q]
  R : Set W
  wall : MeasurableSet R
  ℱ : Filtration ℕ mW
  X : ℕ → W → ℝ
  stopped : Martingale X ℱ P
  start : ∀ᵐ w ∂P, X 0 w = x
  bounded : ∀ n, ∀ᵐ w ∂P, ‖X n w‖ ≤ 1
  limit : ∀ᵐ w ∂P, Tendsto (fun n ↦ X n w) atTop (𝓝 (R.indicator (fun _ ↦ (1 : ℝ)) w))
  τ : W → ℝ
  time : Measurable τ
  positive : ∀ᵐ w ∂P, 0 < τ w
  B : ℝ → V → ℝ
  vertical : Measurable (Function.uncurry B)
  gaussian : ∀ t > 0, Q.map (B t) = gaussianReal 0 t.toNNReal

attribute [instance] StripTrial.mW StripTrial.mV StripTrial.probP StripTrial.probQ

namespace StripTrial

variable {x : ℝ} (e : StripTrial x)

/-- Bounded convergence applied to the stopped martingale. -/
theorem right : e.P.real e.R = x := by
  let f := e.R.indicator (fun _ ↦ (1 : ℝ))
  have fixed (n : ℕ) : (∫ w, e.X n w ∂e.P) = x := by
    have eq := e.stopped.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (g := fun _ ↦ x) e.start] at eq
    simpa using eq.symm
  have conv := tendsto_integral_of_dominated_convergence (μ := e.P) (F := e.X) (f := f)
    (fun _ ↦ (1 : ℝ)) (fun n ↦ (e.stopped.integrable n).aestronglyMeasurable)
    (integrable_const _) e.bounded e.limit
  simp_rw [fixed] at conv
  have val := tendsto_nhds_unique conv tendsto_const_nhds
  simpa [f, integral_indicator_const _ e.wall] using val

theorem left : e.P.real e.Rᶜ = 1 - x := by
  rw [measureReal_compl e.wall, measureReal_univ_eq_one, e.right]

/-- Vertical displacement, before adding the starting height. -/
def d (p : e.W × e.V) := e.B (e.τ p.1) p.2

theorem measurable_d : Measurable e.d :=
  e.vertical.comp ((e.time.comp measurable_fst).prodMk measurable_snd)

/-- A positive-mass collection of horizontal paths can be selected before
    sampling the vertical motion. On that collection the exit heights have
    no atoms and every nonempty open interval has positive mass. -/
theorem full {U : Set e.W} (hu : 0 < e.P.real U) :
    FullCoordinate ((e.P.restrict U).prod e.Q) e.d := by
  have hn : NeZero (e.P.restrict U) :=
    ⟨fun h ↦ hu.ne' (by simp [measureReal_def, Measure.restrict_eq_zero.mp h])⟩
  have pos : ∀ᵐ w ∂e.P.restrict U, 0 < e.τ w := ae_restrict_of_ae e.positive
  have fiber (w : e.W) (hw : 0 < e.τ w) (A : Set ℝ) (ha : MeasurableSet A) :
      e.Q (Prod.mk w ⁻¹' (e.d ⁻¹' A)) = gaussianReal 0 (e.τ w).toNNReal A := by
    have hB : Measurable (e.B (e.τ w)) :=
      e.vertical.comp (measurable_const.prodMk measurable_id)
    rw [← e.gaussian _ hw, Measure.map_apply hB ha]
    rfl
  refine ⟨e.measurable_d, fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · have null : ((e.P.restrict U).prod e.Q) (e.d ⁻¹' {t}) = 0 := by
      apply Measure.measure_prod_null_of_ae_null (e.measurable_d (measurableSet_singleton t))
      filter_upwards [pos] with w hw
      rw [fiber w hw _ (measurableSet_singleton t)]
      letI := noAtoms_gaussianReal (μ := 0) (Real.toNNReal_pos.mpr hw).ne'
      exact measure_singleton _
    exact measure_eq_zero_iff_ae_notMem.mp null
  · by_contra! h
    obtain ⟨w, hw, zero⟩ :=
      (pos.and (Measure.measure_ae_null_of_prod_null (nonpos_iff_eq_zero.mp h))).exists
    change e.Q (Prod.mk w ⁻¹' (e.d ⁻¹' Ioo s t)) = 0 at zero
    rw [fiber w hw _ measurableSet_Ioo] at zero
    have null := gaussianReal_absolutelyContinuous' 0 (Real.toNNReal_pos.mpr hw).ne' zero
    rw [Real.volume_Ioo] at null
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)).ne' null

/-- Restrict to paths that exit on the left. The measure retains its mass. -/
abbrev leftLaw := (e.P.restrict e.Rᶜ).prod e.Q

theorem mass_left : e.leftLaw.real univ = 1 - x := by
  rw [← e.left, measureReal_def, measureReal_def, leftLaw]
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one]

/-- Translating the start does not change the sampled displacement. -/
def upper (h : ℝ) : ℝ := e.leftLaw.real {p | 0 < e.d p + h}

theorem upper_strict (hx : x < 1) : StrictMono e.upper :=
  upper_probability_strict (e.full (show 0 < e.P.real e.Rᶜ by rw [e.left]; exact sub_pos.mpr hx))

private theorem upper_lowerMass (h : ℝ) :
    e.upper h = (lowerMass e.leftLaw (-e.d) h).toReal := by
  have eq : {p | 0 < e.d p + h} = (-e.d) ⁻¹' Iio h := by
    ext p
    change 0 < e.d p + h ↔ -e.d p < h
    exact neg_lt_iff_pos_add'.symm
  rw [upper, eq]
  rfl

theorem upper_continuous (hx : x < 1) : Continuous e.upper := by
  have full : FullCoordinate e.leftLaw e.d :=
    e.full (by rw [e.left]; exact sub_pos.mpr hx)
  rw [funext e.upper_lowerMass]
  exact continuous_iff_continuousAt.mpr fun h ↦
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).comp
      (f := lowerMass e.leftLaw (-e.d)) (full.reflect.continuous.continuousAt (x := h))

theorem upper_bounds (hx : x < 1) (h : ℝ) : e.upper h ∈ Ioo 0 (1 - x) := by
  have full : FullCoordinate e.leftLaw e.d :=
    e.full (by rw [e.left]; exact sub_pos.mpr hx)
  have mem : lowerMass e.leftLaw (-e.d) h ∈ Ioo 0 (e.leftLaw univ) := by
    rw [← full.reflect.range]
    exact ⟨h, rfl⟩
  rw [e.upper_lowerMass, ← e.mass_left]
  exact ⟨ENNReal.toReal_pos mem.1.ne' (measure_ne_top _ _),
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr mem.2⟩

/-- Every admissible upper-left probability determines exactly one height. -/
theorem upper_exists_unique {b : ℝ} (hb : b ∈ Ioo 0 (1 - x)) :
    ∃! h, e.upper h = b := by
  have hx : x < 1 := sub_pos.mp (hb.1.trans hb.2)
  have full : FullCoordinate e.leftLaw e.d :=
    e.full (by rw [e.left]; exact sub_pos.mpr hx)
  have mem : ENNReal.ofReal b ∈ range (lowerMass e.leftLaw (-e.d)) := by
    rw [full.reflect.range]
    exact ⟨ENNReal.ofReal_pos.mpr hb.1,
      (ENNReal.ofReal_lt_iff_lt_toReal hb.1.le (measure_ne_top _ _)).mpr
        (show b < e.leftLaw.real univ by rw [e.mass_left]; exact hb.2)⟩
  obtain ⟨h, hh⟩ := mem
  have target : e.upper h = b := by
    rw [e.upper_lowerMass]
    exact (congrArg ENNReal.toReal hh).trans (ENNReal.toReal_ofReal hb.1.le)
  exact ⟨h, target, fun k hk ↦ (e.upper_strict hx).injective (hk.trans target.symm)⟩

/-- The returned exit point labels the right wall and both halves of
    the left wall. These are samplewise statements. -/
def Returns (ν : Measure ℂ) (C : Fin 3 → Set ℂ) (h : ℝ) : Prop :=
  ∃ Z : e.W × e.V → ℂ, Measurable Z ∧ (e.P.prod e.Q).map Z = ν ∧
    ∀ᵐ p ∂e.P.prod e.Q, (Z p ∈ C 0 ↔ p.1 ∈ e.R) ∧
      (Z p ∈ C 1 ↔ p.1 ∉ e.R ∧ 0 < e.d p + h) ∧
      (Z p ∈ C 2 ↔ p.1 ∉ e.R ∧ e.d p + h < 0)

theorem masses {ν : Measure ℂ} {C : Fin 3 → Set ℂ} {h : ℝ}
    (sample : e.Returns ν C h) (m₀ : MeasurableSet (C 0)) (m₁ : MeasurableSet (C 1)) :
    ν.real (C 0) = x ∧ ν.real (C 1) = e.upper h := by
  obtain ⟨Z, hz, rfl, land⟩ := sample
  constructor
  · rw [measureReal_def, Measure.map_apply hz m₀]
    calc
      _ = (e.P.prod e.Q).real (e.R ×ˢ univ) := by
        apply measureReal_congr
        filter_upwards [land] with p hp
        exact propext (show Z p ∈ C 0 ↔ p.1 ∈ e.R ∧ p.2 ∈ (univ : Set e.V)
          by simpa using hp.1)
      _ = x := by rw [measureReal_prod_prod, e.right, measureReal_univ_eq_one, mul_one]
  · rw [measureReal_def, Measure.map_apply hz m₁, upper, leftLaw,
      Measure.restrict_prod_eq_prod_univ, measureReal_restrict_apply' (e.wall.compl.prod
        MeasurableSet.univ)]
    apply measureReal_congr
    filter_upwards [land] with p hp
    exact propext (show Z p ∈ C 1 ↔ 0 < e.d p + h ∧ p.1 ∈ e.Rᶜ ∧ p.2 ∈ (univ : Set e.V)
      by simpa [and_comm] using hp.2.1)

/-- No mass is lost at the third mark. -/
theorem lower_mass {ν : Measure ℂ} {C : Fin 3 → Set ℂ} {h : ℝ}
    (sample : e.Returns ν C h) (m₂ : MeasurableSet (C 2)) (hx : x < 1) :
    ν.real (C 2) = 1 - x - e.upper h := by
  obtain ⟨Z, hz, rfl, land⟩ := sample
  have full : FullCoordinate e.leftLaw e.d :=
    e.full (by rw [e.left]; exact sub_pos.mpr hx)
  have hm : MeasurableSet {p | 0 < e.d p + h} :=
    measurableSet_lt measurable_const (e.measurable_d.add measurable_const)
  calc
    _ = e.leftLaw.real {p | e.d p + h < 0} := by
      rw [measureReal_def, Measure.map_apply hz m₂, leftLaw, Measure.restrict_prod_eq_prod_univ,
        measureReal_restrict_apply' (e.wall.compl.prod MeasurableSet.univ)]
      apply measureReal_congr
      filter_upwards [land] with p hp
      exact propext (show Z p ∈ C 2 ↔ e.d p + h < 0 ∧ p.1 ∈ e.Rᶜ ∧ p.2 ∈ (univ : Set e.V)
        by simpa [and_comm] using hp.2.2)
    _ = e.leftLaw.real {p | 0 < e.d p + h}ᶜ := by
      apply measureReal_congr
      filter_upwards [full.diffuse (-h)] with p hp
      have ne : e.d p + h ≠ 0 := fun eq ↦ hp (by linarith)
      exact propext (show e.d p + h < 0 ↔ ¬0 < e.d p + h by
        rw [not_lt]; exact lt_iff_le_and_ne.trans (and_iff_left ne))
    _ = _ := by rw [measureReal_compl hm, e.mass_left, upper]

end StripTrial

/-- At each horizontal position, one pair of independent paths may be
    used for all starting heights. -/
structure StripProfile (S : Set ℂ) (ν : ℂ → Measure ℂ) (C : Fin 3 → Set ℂ) : Prop where
  inside : ∀ s ∈ S, s.re < 1
  first : MeasurableSet (C 0)
  second : MeasurableSet (C 1)
  third : MeasurableSet (C 2)
  samples : ∀ s ∈ S, ∃ e : StripTrial s.re, ∀ t ∈ S, t.re = s.re → e.Returns (ν t) C t.im

namespace StripProfile

variable {S : Set ℂ} {ν : ℂ → Measure ℂ} {C : Fin 3 → Set ℂ} (p : StripProfile S ν C)

include p

theorem right (s : ℂ) (hs : s ∈ S) : (ν s).real (C 0) = s.re := by
  obtain ⟨e, he⟩ := p.samples s hs
  exact (e.masses (he s hs rfl) p.first p.second).1

theorem upper (s : ℂ) (hs : s ∈ S) (t : ℂ) (ht : t ∈ S)
    (re : s.re = t.re) (lt : s.im < t.im) :
    (ν s).real (C 1) < (ν t).real (C 1) := by
  obtain ⟨e, he⟩ := p.samples s hs
  rw [(e.masses (he s hs rfl) p.first p.second).2,
    (e.masses (he t ht re.symm) p.first p.second).2]
  exact e.upper_strict (p.inside s hs) lt

theorem injective : InjOn (fun s ↦ arcProbabilities (ν s) C) S :=
  stripProfile_injOn p.right p.upper

/-- All positive triples of sum one occur exactly once in the full strip. -/
theorem bijective (strip : ∀ s : ℂ, s ∈ S ↔ s.re ∈ Ioo 0 1) :
    BijOn (fun s ↦ arcProbabilities (ν s) C) S
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} := by
  refine ⟨?_, p.injective, ?_⟩
  · intro s hs
    obtain ⟨e, he⟩ := p.samples s hs
    have hu := (e.masses (he s hs rfl) p.first p.second).2
    have hl := e.lower_mass (he s hs rfl) p.third (p.inside s hs)
    have bound := e.upper_bounds (p.inside s hs) s.im
    simp only [mem_setOf_eq, arcProbabilities, p.right s hs, hu, hl]
    exact ⟨((strip s).mp hs).1, bound.1, sub_pos.mpr bound.2, by ring⟩
  · rintro q ⟨h₀, h₁, h₂, total⟩
    have hq : q 0 ∈ Ioo 0 1 := ⟨h₀, by linarith⟩
    let s : ℂ := ⟨q 0, 0⟩
    have hs : s ∈ S := (strip s).mpr hq
    obtain ⟨e, he⟩ := p.samples s hs
    obtain ⟨h, hh, _⟩ := e.upper_exists_unique (b := q 1)
      ⟨h₁, show q 1 < 1 - q 0 by linarith⟩
    let t : ℂ := ⟨q 0, h⟩
    have ht : t ∈ S := (strip t).mpr hq
    refine ⟨t, ht, ?_⟩
    have sample := he t ht rfl
    have eq := e.masses sample p.first p.second
    funext j
    fin_cases j
    · exact eq.1
    · exact eq.2.trans hh
    · have h₃ : (ν t).real (C 2) = 1 - q 0 - e.upper h :=
        e.lower_mass sample p.third hq.2
      exact h₃.trans (show 1 - q 0 - e.upper h = q 2 by linarith)

end StripProfile

/-- Apply the matching theorem with the strip comparisons deduced above. -/
theorem ExitChart.BoundaryMatch.three_exits_of_strip {Ω U S : Set ℂ}
    {A : ExitChart Ω S} {B : ExitChart U S} {φ : ℂ → ℂ}
    (h : A.BoundaryMatch B φ) {C E : Fin 3 → Set ℂ} (meas : ∀ j, MeasurableSet (E j))
    (labels : ∀ s ∈ S, ∀ j, ∀ᵐ z ∂A.ν s, z ∈ C j ↔ φ z ∈ E j)
    (p : StripProfile S A.ν C) {y : ℂ} (hy : y ∈ Ω) :
    ∃! x, x ∈ U ∧ arcProbabilities (B.μ x) E = arcProbabilities (A.μ y) C :=
  h.three_exits meas labels p.right p.upper hy

end
end BrownianGeometry
