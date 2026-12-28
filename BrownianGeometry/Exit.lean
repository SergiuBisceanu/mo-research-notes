import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
For finite exit we need only one of the two Brownian marginals, and no
independence between different times. This also applies to the infinite strip.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} [MeasurableSpace W] {μ : Measure W}

/-- The first coordinate displacement at time t has law N(0,t). -/
def HorizontalMarginals (μ : Measure W) (B : ℝ → W → ℂ) (a : ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Measurable (fun w => (B t w - a).re) ∧
    μ.map (fun w => (B t w - a).re) = gaussianReal 0 t.toNNReal

/-- At the square times n² the probability of remaining in a fixed
vertical strip is bounded by the mass of shrinking intervals under N(0,1). -/
theorem HorizontalMarginals.escapes {B : ℝ → W → ℂ} {a : ℂ}
    (hB : HorizontalMarginals μ B a) (R : ℝ) :
    ∀ᵐ w ∂μ, ∃ t : ℝ, 0 ≤ t ∧ R < |(B t w - a).re| := by
  let ν := gaussianReal 0 1
  let I : ℕ → Set ℝ := fun n => {x | |(n : ℝ) * x| ≤ R}
  have hm (n : ℕ) : MeasurableSet (I n) :=
    (isClosed_le (continuous_const.mul continuous_id).abs continuous_const).measurableSet
  have ha : Antitone I := by
    intro m n h x hx
    dsimp only [I, mem_setOf_eq] at hx ⊢
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hx ⊢
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg x)).trans hx
  have hz : ν (⋂ n, I n) = 0 := by
    haveI : NoAtoms ν := noAtoms_gaussianReal one_ne_zero
    refine measure_mono_null ?_ (measure_singleton (μ := ν) (0 : ℝ))
    intro x hx
    by_contra h
    have hp : 0 < |x| := abs_pos.mpr (show x ≠ 0 from h)
    obtain ⟨n, hn⟩ := exists_nat_gt (R / |x|)
    have hh : |(n : ℝ) * x| ≤ R := mem_iInter.mp hx n
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
    exact (not_lt_of_ge hh) ((div_lt_iff₀ hp).mp hn)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  rw [ae_iff]
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  let t := (n : ℝ)^2
  obtain ⟨hmn, hlaw⟩ := hB t (sq_nonneg _)
  let J := {x : ℝ | R ≥ |x|}
  have hj : MeasurableSet J :=
    (isClosed_le continuous_id.abs continuous_const).measurableSet
  have hs : ν.map (fun x => (n : ℝ) * x) = gaussianReal 0 t.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg _)]
  change _ ≤ ν ((fun x => (n : ℝ) * x) ⁻¹' J)
  rw [← Measure.map_apply (by fun_prop) hj, hs, ← hlaw, Measure.map_apply hmn hj]
  exact measure_mono fun w hw => le_of_not_gt fun h => hw ⟨t, sq_nonneg _, h⟩

/-- The infimum is used on paths for which the exit set is nonempty. -/
noncomputable def exitTime (Ω : Set ℂ) (b : ℝ → ℂ) : ℝ :=
  sInf (Ici (0 : ℝ) ∩ b ⁻¹' Ωᶜ)

theorem first_exit {b : ℝ → ℂ} {Ω : Set ℂ} (ho : IsOpen Ω)
    (hb : ContinuousOn b (Ici 0)) (h₀ : b 0 ∈ Ω)
    (he : ∃ t, 0 ≤ t ∧ b t ∉ Ω) :
    0 < exitTime Ω b ∧ b (exitTime Ω b) ∈ frontier Ω ∧
      MapsTo b (Ico 0 (exitTime Ω b)) Ω := by
  let E := Ici (0 : ℝ) ∩ b ⁻¹' Ωᶜ
  have hE : E.Nonempty := he
  have hc : IsClosed E := hb.preimage_isClosed_of_isClosed isClosed_Ici ho.isClosed_compl
  have hl : BddBelow E := ⟨0, fun _ ht => ht.1⟩
  have hx : exitTime Ω b ∈ E := hc.csInf_mem hE hl
  have hp : 0 < exitTime Ω b := lt_of_le_of_ne hx.1 (fun h => hx.2 (h ▸ h₀))
  have hi : MapsTo b (Ico 0 (exitTime Ω b)) Ω := by
    intro t ht
    by_contra h
    exact ht.2.not_ge (csInf_le hl ⟨ht.1, h⟩)
  refine ⟨hp, ⟨?_, fun h => hx.2 (interior_subset h)⟩, hi⟩
  apply ((hb _ (mem_Ici.mpr hp.le)).mono Ico_subset_Ici_self).mem_closure _ hi
  rw [closure_Ico hp.ne]
  exact ⟨hp.le, le_rfl⟩

theorem HorizontalMarginals.exit_ae {B : ℝ → W → ℂ} {a : ℂ} {Ω : Set ℂ}
    (hB : HorizontalMarginals μ B a) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => B t w) (Ici 0) ∧ B 0 w = a)
    {R : ℝ} (hr : ∀ z ∈ Ω, |(z - a).re| ≤ R) :
    ∀ᵐ w ∂μ, let b := fun t => B t w
             0 < exitTime Ω b ∧ b (exitTime Ω b) ∈ frontier Ω ∧
               MapsTo b (Ico 0 (exitTime Ω b)) Ω := by
  filter_upwards [hc, hB.escapes R] with w hw he
  refine first_exit ho hw.1 (hw.2.symm ▸ ha) ?_
  obtain ⟨t, ht, h⟩ := he
  exact ⟨t, ht, fun hx => h.not_ge (hr _ hx)⟩

end BrownianGeometry
