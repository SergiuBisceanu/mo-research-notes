import BrownianGeometry.Bands
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

open Set Filter MeasureTheory Topology
open scoped ENNReal

/-!
# Matching the two exit laws

Use increasing real coordinates on each open boundary arc. The sample
measure is restricted to that arc, so its total mass can be below one.
We obtain the increasing homeomorphism by matching cumulative masses at
one base point. The pathwise ordering in Bands then proves that the same
homeomorphism couples exits from every other start.
-/

namespace BrownianGeometry

variable {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W']
  {μ : Measure W} {ν : Measure W'} {f g : W → ℝ}

/-- The mass strictly below a given coordinate. -/
noncomputable def lowerMass (μ : Measure W) (f : W → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ (f ⁻¹' Iio t)

/-- Hypotheses on a real coordinate of the reference exit law. -/
structure FullCoordinate (μ : Measure W) (f : W → ℝ) : Prop where
  measurable : Measurable f
  diffuse : ∀ t, ∀ᵐ w ∂μ, f w ≠ t
  positive : ∀ s t : ℝ, s < t → 0 < μ (f ⁻¹' Ioo s t)

theorem FullCoordinate.reflect (hf : FullCoordinate μ f) : FullCoordinate μ (-f) := by
  refine ⟨hf.measurable.neg, fun t ↦ ?_, fun s t h ↦ ?_⟩
  · filter_upwards [hf.diffuse (-t)] with w hw
    exact fun e ↦ hw (neg_eq_iff_eq_neg.mp e)
  · refine (hf.positive _ _ (neg_lt_neg h)).trans_le (measure_mono ?_)
    exact fun w hw ↦ ⟨lt_neg.mpr hw.2, neg_lt.mpr hw.1⟩

section Matching
variable [IsFiniteMeasure μ]

theorem FullCoordinate.strict (hf : FullCoordinate μ f) : StrictMono (lowerMass μ f) := by
  intro s t h
  have hd : Disjoint (f ⁻¹' Iio s) (f ⁻¹' Ioo s t) :=
    disjoint_left.mpr fun _ hv hv' ↦ hv'.1.not_gt hv
  have hi : f ⁻¹' Iio s ∪ f ⁻¹' Ioo s t ⊆ f ⁻¹' Iio t := by
    rintro w (hw | hw)
    · exact lt_trans hw h
    · exact hw.2
  unfold lowerMass
  refine lt_of_lt_of_le ?_ (measure_mono hi)
  rw [measure_union hd (hf.measurable measurableSet_Ioo)]
  exact ENNReal.lt_add_right (measure_ne_top _ _) (hf.positive s t h).ne'

/-- The indicator of a strict lower interval is eventually constant away
from its endpoint. The exceptional endpoint has zero mass. -/
theorem FullCoordinate.continuous (hf : FullCoordinate μ f) : Continuous (lowerMass μ f) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t)
    (hf.measurable measurableSet_Iio) (fun _ ↦ hf.measurable measurableSet_Iio)
  filter_upwards [hf.diffuse t] with w hw
  rcases lt_or_gt_of_ne hw with h | h
  · filter_upwards [lt_mem_nhds h] with z hz
    exact iff_of_true hz h
  · filter_upwards [gt_mem_nhds h] with z hz
    exact iff_of_false hz.not_gt h.not_gt

theorem FullCoordinate.range (hf : FullCoordinate μ f) :
    Set.range (lowerMass μ f) = Ioo 0 (μ univ) := by
  have lo : Tendsto (lowerMass μ f) atBot (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atBot
      MeasurableSet.empty (fun _ ↦ hf.measurable measurableSet_Iio)
    exact ae_of_all _ fun w ↦ (eventually_lt_atBot (f w)).mono fun _ h ↦
      iff_of_false h.not_gt (notMem_empty _)
  have hi : Tendsto (lowerMass μ f) atTop (𝓝 (μ univ)) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.univ (fun _ ↦ hf.measurable measurableSet_Iio)
    exact ae_of_all _ fun w ↦ (eventually_gt_atTop (f w)).mono fun _ h ↦
      iff_of_true h (mem_univ _)
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := exists_lt x
    obtain ⟨b, hb⟩ := exists_gt x
    exact ⟨lt_of_le_of_lt (zero_le _) (hf.strict ha),
      (hf.strict hb).trans_le (measure_mono (subset_univ _))⟩
  · rintro y ⟨h₁, h₂⟩
    obtain ⟨a, ha⟩ := (lo.eventually (gt_mem_nhds h₁)).exists
    obtain ⟨b, hb⟩ := (hi.eventually (lt_mem_nhds h₂)).exists
    exact intermediate_value_univ a b hf.continuous ⟨ha.le, hb.le⟩

/-- Two diffuse full-support coordinates of the same finite law admit a
unique increasing match. Its inverse is continuous by the order topology. -/
theorem match_lowerMass (hf : FullCoordinate μ f) (hg : FullCoordinate μ g) :
    ∃! ψ : ℝ ≃o ℝ, ∀ t, lowerMass μ f t = lowerMass μ g (ψ t) := by
  let e := (StrictMono.orderIso _ hf.strict).trans
    (OrderIso.setCongr _ _ (hf.range.trans hg.range.symm))
  let d := StrictMono.orderIso _ hg.strict
  let ψ := e.trans d.symm
  have eq (t : ℝ) : lowerMass μ f t = lowerMass μ g (ψ t) :=
    congrArg Subtype.val (d.apply_symm_apply (e t)).symm
  refine ⟨ψ, eq, ?_⟩
  intro φ hφ
  exact OrderIso.ext <| funext fun t ↦ hg.strict.injective ((hφ t).symm.trans (eq t))

end Matching

variable {X : Type*} [TopologicalSpace X] {Ω C A D : Set X} {u v pos : X → ℝ}
    {Y : W → X} {V : W → ℝ} {Y' : W' → X} {V' : W' → ℝ}

/-- The joint law of endpoint and limiting height, restricted to one wall. -/
structure LandingLaw (μ : Measure W) (Ω D : Set X) (v pos : X → ℝ)
    (Y : W → X) (V : W → ℝ) : Prop where
  land : ∀ᵐ w ∂μ, Landing Ω D v (Y w) (V w)
  endpoints : ∀ t, ∀ᵐ w ∂μ, pos (Y w) ≠ t
  heights : ∀ t, ∀ᵐ w ∂μ, V w ≠ t

theorem LandingLaw.reflect (h : LandingLaw μ Ω D v pos Y V) :
    LandingLaw μ Ω D (-v) pos Y (-V) := by
  refine ⟨h.land.mono fun _ hw ↦ hw.reflect, h.endpoints, fun t ↦ ?_⟩
  filter_upwards [h.heights (-t)] with w hw
  exact fun e ↦ hw (neg_eq_iff_eq_neg.mp e)

/-- An ordered pair fixing the choice of vertical direction. -/
def Calibrated (Ω C : Set X) (v pos : X → ℝ) : Prop :=
  ∃ x y a b, Landing Ω C v x a ∧ Landing Ω C v y b ∧ pos x < pos y ∧ a < b

/-- Two distinct samples suffice to choose the sign. -/
theorem LandingLaw.calibrate [NeZero μ] (h : LandingLaw μ Ω C v pos Y V) :
    Calibrated Ω C v pos ∨ Calibrated Ω C (-v) pos := by
  obtain ⟨w, hw⟩ := h.land.exists
  obtain ⟨w', hw', hp, hv⟩ := (h.land.and
    ((h.endpoints (pos (Y w))).and (h.heights (V w)))).exists
  have pair : ∃ x y a b, Landing Ω C v x a ∧ Landing Ω C v y b ∧ pos x < pos y ∧ a ≠ b := by
    rcases lt_or_gt_of_ne hp with hp | hp
    · exact ⟨_, _, _, _, hw', hw, hp, hv⟩
    · exact ⟨_, _, _, _, hw, hw', hp, hv.symm⟩
  obtain ⟨x, y, a, b, hx, hy, hxy, hab⟩ := pair
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact Or.inl ⟨_, _, _, _, hx, hy, hxy, hab⟩
  · exact Or.inr ⟨_, _, _, _, hx.reflect, hy.reflect, hxy, neg_lt_neg hba⟩

/-- Hold a sample from the new start fixed and integrate the strict
comparison against the reference law. The exceptional set can depend
on the new sample. No simultaneous choice of exceptional sets is needed. -/
theorem BandGeometry.equal_lowerMass (g : BandGeometry Ω C A u v pos)
    (orientation : Calibrated Ω C v pos) (wall : D = C ∨ D = A)
    (base : LandingLaw μ Ω D v pos Y V) (other : LandingLaw ν Ω D v pos Y' V') :
    ∀ᵐ w' ∂ν, lowerMass μ (pos ∘ Y) (pos (Y' w')) = lowerMass μ V (V' w') := by
  obtain ⟨x, y, a, b, hx, hy, hxy, hab⟩ := orientation
  filter_upwards [other.land, other.endpoints (pos x), other.endpoints (pos y),
    other.heights a, other.heights b] with w' hw' h₁ h₂ h₃ h₄
  apply measure_congr
  filter_upwards [base.land, base.endpoints (pos x), base.endpoints (pos y),
    base.heights a, base.heights b, base.endpoints (pos (Y' w')), base.heights (V' w')]
    with w hw k₁ k₂ k₃ k₄ k₅ k₆
  exact propext (g.order_iff wall hx hy hw hw' hxy hab k₅ k₆ k₃.symm h₃.symm k₄.symm h₄.symm
    (ne_of_apply_ne pos k₁.symm) (ne_of_apply_ne pos h₁.symm)
    (ne_of_apply_ne pos k₂.symm) (ne_of_apply_ne pos h₂.symm))

/-- A single wall match for exits from all starts. The quantified measure
is the restriction to D and may vary with the start. -/
def Couples (Ω D : Set X) (v pos : X → ℝ) (ψ : ℝ ≃o ℝ) : Prop :=
  ∀ {W' : Type*} [MeasurableSpace W'] {ν : Measure W'} {Y' : W' → X} {V' : W' → ℝ},
    LandingLaw ν Ω D v pos Y' V' → ∀ᵐ w' ∂ν, V' w' = ψ (pos (Y' w'))

/-- The order isomorphism constructed at the base point couples *every*
other start, including the base point itself. Here D is either open arc,
and pos identifies that arc with the real line. -/
theorem BandGeometry.exit_match [IsFiniteMeasure μ] (g : BandGeometry Ω C A u v pos)
    (orientation : Calibrated Ω C v pos) (wall : D = C ∨ D = A)
    (base : LandingLaw μ Ω D v pos Y V)
    (boundary : FullCoordinate μ (pos ∘ Y)) (height : FullCoordinate μ V) :
    ∃ ψ : ℝ ≃o ℝ,
      (∀ t, lowerMass μ (pos ∘ Y) t = lowerMass μ V (ψ t)) ∧
      Couples Ω D v pos ψ := by
  obtain ⟨ψ, eq, _⟩ := match_lowerMass boundary height
  refine ⟨ψ, eq, ?_⟩
  intro W' mW' ν Y' V' other
  filter_upwards [g.equal_lowerMass orientation wall base other] with w' hw'
  exact height.strict.injective (hw'.symm.trans (eq _))

/-- A joint choice of orientation for the two walls. Each match is an
order isomorphism of real coordinates and hence a homeomorphism. -/
theorem BandGeometry.both_walls [IsFiniteMeasure μ] [NeZero μ] [IsFiniteMeasure ν]
    (g : BandGeometry Ω C A u v pos)
    (left : ∀ᵐ w ∂μ, Landing Ω C v (Y w) (V w))
    (right : ∀ᵐ w ∂ν, Landing Ω A v (Y' w) (V' w))
    (leftPos : FullCoordinate μ (pos ∘ Y)) (leftHeight : FullCoordinate μ V)
    (rightPos : FullCoordinate ν (pos ∘ Y')) (rightHeight : FullCoordinate ν V') :
    ∃ (h : X → ℝ) (ψC ψA : ℝ ≃o ℝ), (h = v ∨ h = -v) ∧
      Couples Ω C h pos ψC ∧ Couples Ω A h pos ψA := by
  have l : LandingLaw μ Ω C v pos Y V := ⟨left, leftPos.diffuse, leftHeight.diffuse⟩
  have r : LandingLaw ν Ω A v pos Y' V' := ⟨right, rightPos.diffuse, rightHeight.diffuse⟩
  rcases l.calibrate with ori | ori
  · obtain ⟨ψC, _, hc⟩ := g.exit_match ori (Or.inl rfl) l leftPos leftHeight
    obtain ⟨ψA, _, ha⟩ := g.exit_match ori (Or.inr rfl) r rightPos rightHeight
    exact ⟨v, ψC, ψA, Or.inl rfl, hc, ha⟩
  · obtain ⟨ψC, _, hc⟩ := g.reflect.exit_match ori (Or.inl rfl) l.reflect
      leftPos leftHeight.reflect
    obtain ⟨ψA, _, ha⟩ := g.reflect.exit_match ori (Or.inr rfl) r.reflect
      rightPos rightHeight.reflect
    exact ⟨-v, ψC, ψA, Or.inr rfl, hc, ha⟩

end BrownianGeometry
