import BrownianGeometry.Regularity

/-!
The variation of the real coordinate already determines the complex
derivative. Its continuity follows from the smoothing of that coordinate.
-/

open Filter MeasureTheory Set Topology

namespace BrownianGeometry

theorem regular_from_real {Ω : Set ℂ} (ho : IsOpen Ω) {H : ℂ → ℂ} {u : ℂ → ℝ}
    (hd : ∀ z ∈ Ω, DifferentiableAt ℂ H z)
    (re : ∀ z ∈ Ω, (H z).re = u z)
    (hu : ContDiffOn ℝ 1 u Ω) :
    ∀ z ∈ Ω, ContDiffAt ℂ 1 H z := by
  have du := hu.continuousOn_fderiv_of_isOpen ho le_rfl
  have ct (v : ℂ) : ContinuousOn (fun z => (fderiv ℝ u z v : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn (du.clm_apply continuousOn_const)
  have cd : ContinuousOn (deriv H) Ω := by
    refine ((ct 1).sub ((ct Complex.I).mul (continuousOn_const (c := Complex.I)))).congr ?_
    intro z hz
    have eq : u =ᶠ[𝓝 z] Complex.re ∘ H :=
      Filter.Eventually.mono (ho.mem_nhds hz) fun y hy => (re y hy).symm
    have deriv := Complex.reCLM.hasFDerivAt.comp z
      ((hd z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have h (v : ℂ) : fderiv ℝ u z v = (v * _root_.deriv H z).re := by
      rw [(deriv.congr_of_eventuallyEq eq).fderiv]
      rfl
    simp only [h,one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
      zero_sub,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,Complex.re_add_im]
  have h1 : ContDiffOn ℂ (0+1) H Ω :=
    (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr
      ⟨fun z hz => (hd z hz).differentiableWithinAt,by simp,contDiffOn_zero.mpr cd⟩
  exact fun z hz => h1.contDiffAt (ho.mem_nhds hz)

end BrownianGeometry
