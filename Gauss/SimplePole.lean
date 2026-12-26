import Mathlib

/-! A simple pole at one, including a contour formula for its residue.
All assertions are independent of the value assigned to the function at one. -/

open Filter Topology Metric Complex

namespace Gauss.Continuation

/-- A complex simple pole at one with residue `c`. -/
structure HasSimplePole (f : ℂ → ℂ) (c : ℂ) : Prop where
  meromorphic : MeromorphicAt f 1
  order : meromorphicOrderAt f 1 = -1
  trailing : meromorphicTrailingCoeffAt f 1 = c
  nonzero : c ≠ 0
  limit : Tendsto (fun s => (s - 1) * f s) (𝓝[≠] 1) (𝓝 c)
  blows_up : Tendsto (fun s => ‖f s‖) (𝓝[≠] 1) atTop
  circle : ∀ᶠ r : ℝ in 𝓝[>] 0,
    (∮ s in C((1 : ℂ), r), f s) / (2 * Real.pi * I) = c
  regular : ∃ a : ℂ → ℂ, AnalyticAt ℂ a 1 ∧
    f =ᶠ[𝓝[≠] 1] fun s => c / (s - 1) + a s

/-- Cauchy's formula, applied on any sufficiently small circle. -/
theorem residue_circle {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 1)
    (h : f =ᶠ[𝓝[≠] 1] fun s => g s / (s - 1)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∮ s in C((1 : ℂ), r), f s) / (2 * Real.pi * I) = g 1 := by
  have hh : ∀ᶠ s in 𝓝 (1 : ℂ),
      (s ≠ 1 → f s = (s - 1)⁻¹ • g s) ∧ DifferentiableAt ℂ g s := by
    filter_upwards [eventually_nhdsWithin_iff.mp h, hg.eventually_analyticAt] with s hs han
    exact ⟨fun hne => by rw [hs hne, div_eq_inv_mul, smul_eq_mul], han.differentiableAt⟩
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hh
  filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hpos
  have hp : 0 < r := hpos
  have hd : DifferentiableOn ℂ g (closedBall 1 r) :=
    fun s hs => (he ((mem_closedBall.mp hs).trans_lt hr)).2.differentiableWithinAt
  have heq : Set.EqOn f (fun s => (s - 1)⁻¹ • g s) (sphere 1 r) := by
    intro s hs
    have ht := mem_sphere.mp hs
    exact (he (ht.trans_lt hr)).1 (dist_pos.mp (hp.trans_eq ht.symm))
  rw [circleIntegral.integral_congr hp.le heq,
    hd.circleIntegral_sub_inv_smul (mem_ball_self hp), smul_eq_mul]
  exact mul_div_cancel_left₀ _ (by simp [Real.pi_ne_zero, I_ne_zero])

/-- The analytic numerator supplies both the residue and the regular part. -/
theorem simple_pole {g f : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) (h0 : g 1 ≠ 0)
    (h : f =ᶠ[𝓝[≠] 1] fun s => g s / (s - 1)) : HasSimplePole f (g 1) := by
  have he : f =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (s - 1) ^ (-1 : ℤ) • g s := by
    filter_upwards [h] with s hs
    rw [hs, zpow_neg_one, smul_eq_mul, div_eq_inv_mul]
  have hm : MeromorphicAt f 1 := by
    rw [MeromorphicAt.meromorphicAt_congr he]
    fun_prop
  have ho : meromorphicOrderAt f 1 = ((-1 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hm).mpr ⟨g, hg, h0, he⟩
  refine ⟨hm, by simpa using ho, hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE h0 he,
    h0, ?_, ?_, residue_circle hg h, ?_⟩
  · apply (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [h, self_mem_nhdsWithin] with s hs hne
    have hne' : s ≠ 1 := hne
    rw [hs]
    field_simp [sub_ne_zero.mpr hne']
  · rw [tendsto_norm_atTop_iff_cobounded]
    apply tendsto_cobounded_of_meromorphicOrderAt_neg
    rw [ho]
    exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  · refine ⟨dslope g 1, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hg
      exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
    · filter_upwards [h, self_mem_nhdsWithin] with s hs hne
      rw [hs, dslope_of_ne g (show s ≠ 1 from hne), slope_def_field]
      ring

end Gauss.Continuation
