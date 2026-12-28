import BrownianGeometry.WallMean
import BrownianGeometry.Support

/-!
For a fixed horizontal coordinate translate the very same Brownian path.
Height on each wall is diffuse by point polarity. A horizontal corridor
ending in an arbitrary open wall interval proves full support. These two
facts give the strictly increasing continuous profile of the paper without
an independent realization of the vertical coordinate.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

def wallEvent (X : ℝ → W → ℂ) (s : ℂ) (x : ℝ) : Set W :=
  {w | (stripExit X s w).re = x}

def exitHeight (X : ℝ → W → ℂ) (s : ℂ) (w : W) := (stripExit X s w).im

theorem convex_verticalStrip : Convex ℝ verticalStrip :=
  (convex_Ioo 0 1).linear_preimage Complex.reLm

namespace PlanarMotion

theorem wallEvent_measurable (h : PlanarMotion F μ X) (s : ℂ) (x : ℝ) :
    MeasurableSet (wallEvent X s x) :=
  measurableSet_eq_fun (Complex.continuous_re.measurable.comp
    (h.stripExit_measurable s)) measurable_const

theorem exitHeight_measurable (h : PlanarMotion F μ X) (s : ℂ) :
    Measurable (exitHeight X s) :=
  Complex.continuous_im.measurable.comp (h.stripExit_measurable s)

variable [IsProbabilityMeasure μ]

/-- Open wall intervals have positive mass. Attach a horizontal window
meeting just that interval to the open strip and pass through it. -/
theorem strip_wall_interval (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip)
    {x : ℝ} (hx : x = 0 ∨ x = 1) {a b : ℝ} (lt : a < b) :
    0 < μ (exitHeight X s ⁻¹' Ioo a b ∩ wallEvent X s x) := by
  let V := (Complex.re ⁻¹' Ioo (x - 1) (x + 1)) ∩ (Complex.im ⁻¹' Ioo a b)
  let y : ℂ := ⟨2*x - 1/2, (a+b)/2⟩
  let p : ℂ := ⟨1/2, (a+b)/2⟩
  have hv : IsOpen V := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hc : Convex ℝ V := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hy : y ∈ V := by
    change (x-1 < 2*x-1/2 ∧ 2*x-1/2 < x+1) ∧ (a < (a+b)/2 ∧ (a+b)/2 < b)
    rcases hx with rfl|rfl <;> constructor <;> constructor <;> linarith
  have hp : p ∈ V := by
    change (x-1 < 1/2 ∧ (1:ℝ)/2 < x+1) ∧ (a < (a+b)/2 ∧ (a+b)/2 < b)
    rcases hx with rfl|rfl <;> constructor <;> constructor <;> linarith
  have hp' : p ∈ verticalStrip := by norm_num [p, verticalStrip]
  have pc := IsPreconnected.union p hp' hp convex_verticalStrip.isPreconnected hc.isPreconnected
  have outside : y ∉ closure verticalStrip := by
    intro hy
    have hh : 2*x-1/2 ∈ Icc (0 : ℝ) 1 :=
      closure_minimal (s := verticalStrip) (t := Complex.re ⁻¹' Icc 0 1)
        (fun _ h => ⟨h.1.le, h.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re) hy
    rcases hx with rfl|rfl <;> norm_num at hh
  let A := {z : ℂ | z.im ∈ Ioo a b ∧ z.re = x}
  have meet : (verticalStrip ∪ V) ∩ frontier verticalStrip ⊆ A := by
    rintro z ⟨hz, hf⟩
    have wall := strip_wall hf
    rw [isOpen_verticalStrip.frontier_eq] at hf
    have hvz : z ∈ V := hz.resolve_left hf.2
    refine ⟨hvz.2, ?_⟩
    have hr : x - 1 < z.re ∧ z.re < x + 1 := hvz.1
    rcases wall with hl|hl <;> rcases hx with rfl|rfl <;> linarith
  have pos := h.support_arc (isOpen_verticalStrip.union hv) pc (.inl hs) (.inr hy)
    isOpen_verticalStrip hs outside meet
  exact pos_iff_ne_zero.mpr (fun z => pos.ne' (by
    change μ.real (exitHeight X s ⁻¹' Ioo a b ∩ wallEvent X s x) = 0
    rw [measureReal_def, z, ENNReal.toReal_zero]))

theorem strip_wall_full (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip)
    {x : ℝ} (hx : x = 0 ∨ x = 1) :
    FullCoordinate (μ.restrict (wallEvent X s x)) (exitHeight X s) := by
  refine ⟨h.exitHeight_measurable s, fun v => ae_restrict_of_ae (h.stripHeight_diffuse hs v),
    fun a b lt => ?_⟩
  rw [Measure.restrict_apply (h.exitHeight_measurable s measurableSet_Ioo)]
  exact h.strip_wall_interval hs hx lt

theorem left_wall_mass (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (μ.restrict (wallEvent X s 0)).real univ = 1 - s.re := by
  have right : μ.real (wallEvent X s 1) = s.re := by
    have h' := h.right_wall_mass hs
    rw [measureReal_def, stripLaw, Measure.map_apply (h.stripExit_measurable _)
      (wallLabels_measurable 0)] at h'
    exact h'
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, ← right,
    ← show μ.real ((wallEvent X s 1)ᶜ) = 1 - μ.real (wallEvent X s 1) by
      rw [measureReal_compl (h.wallEvent_measurable _ _), measureReal_univ_eq_one]]
  apply measureReal_congr
  filter_upwards [h.walls_ae hs] with w hw
  change ((stripExit X s w).re = 0) = (¬(stripExit X s w).re = 1)
  rcases hw with eq | eq <;> simp [eq]

omit [IsProbabilityMeasure μ] in
theorem upper_wall_mass (h : PlanarMotion F μ X) (st : s.re = t.re) :
    (stripLaw μ X t).real (wallLabels 1) =
      (lowerMass (μ.restrict (wallEvent X s 0)) (-exitHeight X s) (t.im - s.im)).toReal := by
  rw [measureReal_def, stripLaw, Measure.map_apply (h.stripExit_measurable _)
    (wallLabels_measurable 1), lowerMass,
    Measure.restrict_apply ((show Measurable (-exitHeight X s) from
      (h.exitHeight_measurable s).neg) measurableSet_Iio)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h.stripExit_translate st] with w hw
  apply propext
  change ( (stripExit X t w).re = 0 ∧ 0 < (stripExit X t w).im) ↔
    -(stripExit X s w).im < t.im - s.im ∧ (stripExit X s w).re = 0
  rw [hw.1, and_comm]
  exact and_congr_left fun _ => by constructor <;> intro <;> linarith [hw.2]

theorem lower_wall_mass (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (stripLaw μ X s).real (wallLabels 2) =
      1 - s.re - (stripLaw μ X s).real (wallLabels 1) := by
  rw [← h.left_wall_mass hs, measureReal_restrict_apply MeasurableSet.univ, univ_inter]
  have hh : stripExit X s ⁻¹' wallLabels 1 ⊆ wallEvent X s 0 := fun _ h' => h'.1
  have map (j : Fin 3) : (stripLaw μ X s).real (wallLabels j) =
      μ.real (stripExit X s ⁻¹' wallLabels j) := by
    rw [measureReal_def, stripLaw, Measure.map_apply (h.stripExit_measurable _)
      (wallLabels_measurable j)]
    rfl
  rw [map, map, ← measureReal_diff hh (h.stripExit_measurable _ (wallLabels_measurable 1))]
  apply measureReal_congr
  filter_upwards [h.stripHeight_diffuse hs 0] with w hw
  apply propext
  change ((stripExit X s w).re = 0 ∧ (stripExit X s w).im < 0) ↔
    (stripExit X s w).re = 0 ∧ ¬((stripExit X s w).re = 0 ∧ 0 < (stripExit X s w).im)
  exact and_congr_right fun h' => by
    rw [and_iff_right h', not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hw)

/-- The order on one vertical line comes from translation of the same
sample, leaving both its stopping time and its choice of wall unchanged. -/
theorem upper_wall_strict (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip)
    (st : s.re = t.re) (lt : s.im < t.im) :
    (stripLaw μ X s).real (wallLabels 1) < (stripLaw μ X t).real (wallLabels 1) := by
  rw [h.upper_wall_mass (s := s) rfl, h.upper_wall_mass st]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
    ((h.strip_wall_full hs (Or.inl rfl)).reflect.strict (sub_lt_sub_right lt _))

theorem upper_wall_range (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (stripLaw μ X s).real (wallLabels 1) ∈ Ioo 0 (1 - s.re) := by
  let L := μ.restrict (wallEvent X s 0)
  have full : FullCoordinate L (exitHeight X s) := h.strip_wall_full hs (.inl rfl)
  have mem : lowerMass L (-exitHeight X s) (s.im - s.im) ∈ Ioo 0 (L univ) := by
    rw [← full.reflect.range]
    exact ⟨_, rfl⟩
  rw [h.upper_wall_mass (s := s) rfl, ← h.left_wall_mass hs]
  exact ⟨ENNReal.toReal_pos mem.1.ne' (measure_ne_top _ _),
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr mem.2⟩

/-- All positive triples of sum one occur exactly once for the actual
strip exit of the given Brownian motion. -/
theorem strip_bijective (h : PlanarMotion F μ X) :
    BijOn (fun s => arcProbabilities (stripLaw μ X s) wallLabels) verticalStrip
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} := by
  refine ⟨?_, stripProfile_injOn (fun _ hs => h.right_wall_mass hs)
    (fun _ hs _ _ => h.upper_wall_strict hs), ?_⟩
  · intro s hs
    have hu := h.upper_wall_range hs
    simp only [mem_setOf_eq, arcProbabilities, h.right_wall_mass hs, h.lower_wall_mass hs]
    exact ⟨hs.1, hu.1, sub_pos.mpr hu.2, by ring⟩
  · rintro q ⟨h₀, h₁, h₂, total⟩
    let s : ℂ := ⟨q 0, 0⟩
    have hs : s ∈ verticalStrip := ⟨h₀, show q 0 < 1 by linarith⟩
    let L := μ.restrict (wallEvent X s 0)
    have full : FullCoordinate L (exitHeight X s) := h.strip_wall_full hs (.inl rfl)
    have mem : ENNReal.ofReal (q 1) ∈ range (lowerMass L (-exitHeight X s)) := by
      rw [full.reflect.range]
      refine ⟨ENNReal.ofReal_pos.mpr h₁, (ENNReal.ofReal_lt_iff_lt_toReal h₁.le
        (measure_ne_top _ _)).mpr ?_⟩
      change q 1 < (μ.restrict (wallEvent X s 0)).real univ
      rw [h.left_wall_mass hs]
      change q 1 < 1 - q 0
      linarith
    obtain ⟨v, hv⟩ := mem
    let t : ℂ := ⟨q 0, v⟩
    have ht : t ∈ verticalStrip := hs
    have hu : (stripLaw μ X t).real (wallLabels 1) = q 1 := by
      rw [h.upper_wall_mass (s := s) (t := t) rfl, show t.im - s.im = v by simp [s, t]]
      exact (congrArg ENNReal.toReal hv).trans (ENNReal.toReal_ofReal h₁.le)
    refine ⟨t, ht, ?_⟩
    funext j
    fin_cases j
    · exact h.right_wall_mass ht
    · exact hu
    · exact (h.lower_wall_mass ht).trans (by rw [hu]; change 1 - q 0 - q 1 = q 2; linarith)

end PlanarMotion
end
end BrownianGeometry
