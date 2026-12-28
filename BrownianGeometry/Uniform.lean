import BrownianGeometry.Walk
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! A probability on a circle with vanishing positive moments is uniform. -/
open Set MeasureTheory Real Topology AddCircle ComplexConjugate Filter

namespace BrownianGeometry
noncomputable section

variable {T : ℝ} [hT : Fact (0 < T)]

private def expectation (ν : Measure (AddCircle T)) [IsProbabilityMeasure ν] :
    C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t ∂ν
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
    1 fun f => by
      change ‖∫ t, f t ∂ν‖ ≤ 1 * ‖f‖
      simpa using norm_integral_le_of_norm_le_const
        (μ := ν) (f := ⇑f) (ae_of_all ν f.norm_coe_le_norm)

theorem uniform_of_positive_modes (ν : Measure (AddCircle T)) [IsProbabilityMeasure ν]
    (h : ∀ k : ℕ, k ≠ 0 → (∫ t, fourier (k : ℤ) t ∂ν) = 0) :
    ν = haarAddCircle := by
  have he : expectation ν = expectation haarAddCircle := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top) ?_
    rintro _ ⟨n, rfl⟩
    change (∫ t, fourier n t ∂ν) = ∫ t, fourier n t ∂(@haarAddCircle T _)
    by_cases hz : n = 0
    · simp [hz]
    rw [integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index hz hT.elim)]
    cases n with
    | ofNat k => exact h k (by intro hk; subst k; exact hz rfl)
    | negSucc k =>
      have hk := h (k+1) (by omega)
      rw [Nat.cast_succ] at hk
      simp_rw [Int.negSucc_eq, fourier_neg, integral_conj, hk, map_zero]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AddCircle T, ℂ) := ⟨fun t => ↑(f t), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := DFunLike.congr_fun he g
  change (∫ t, (f t : ℂ) ∂ν) = ∫ t, (f t : ℂ) ∂(@haarAddCircle T _) at hg
  rw [integral_complex_ofReal, integral_complex_ofReal] at hg
  exact Complex.ofReal_injective hg

omit hT in
private theorem fourier_nat_pow (k : ℕ) (t : AddCircle T) :
    fourier (k : ℤ) t = (fourier 1 t)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- The angular law of the first target hit. The angle θ is any
measurable parametrization of the hit in the indicated circle. -/
theorem SourceWalk.uniform_direction {W : Type*} [MeasurableSpace W]
    {μ : Measure W} [IsProbabilityMeasure μ] {U : Set ℂ} {a : ℂ}
    {x : ℕ → W → ℂ} {r : ℕ → W → ℝ} (hw : SourceWalk μ U a x r)
    {H : ℂ → ℂ} {Y : W → ℂ} {R : ℝ} (hU : MeasurableSet U)
    (hd : ∀ z ∈ U, ContDiffAt ℂ 1 H z)
    (hR : ∀ z ∈ U, ‖H z - H a‖ ≤ R) (pos : 0 < R)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => H (x n w)) atTop (𝓝 (Y w)))
    {θ : W → AddCircle T} (hm : Measurable θ)
    (hp : ∀ᵐ w ∂μ, Y w - H a = R * fourier 1 (θ w)) :
    μ.map θ = haarAddCircle := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hm.aemeasurable
  apply uniform_of_positive_modes
  intro k hk
  rw [integral_map hm.aemeasurable (fourier (k : ℤ)).continuous.aestronglyMeasurable]
  have h := hw.circle_moment hU hd hR hl k hk
  have eq : (fun w => (Y w - H a)^k) =ᵐ[μ]
      fun w => (R : ℂ)^k * fourier (k : ℤ) (θ w) := by
    filter_upwards [hp] with w he
    rw [he, mul_pow, fourier_nat_pow]
  rw [integral_congr_ae eq, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pos.ne'))

end
end BrownianGeometry
