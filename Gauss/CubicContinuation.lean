import Gauss.LatticeContinuation
import Gauss.SectionSeven
import Gauss.SimplePole
import Gauss.ZetaRegular

/-!
The combination of the two weights which kills the columns divisible
by three gives a holomorphic continuation of ζ_K / ζ to Re s > 1/2.
Multiplying by the regularized Riemann zeta function then gives the
holomorphic numerator of ζ_K at its pole.
-/

namespace Gauss.Continuation
noncomputable section
open Real Filter Topology Products NumberField
open Gauss.Cubic (K)

variable {s z : ℂ}

def quotient (z s : ℂ) := (continued false z s - (3:ℂ)^(-s) * continued true z s) / 2

theorem quotient_analytic (hz : IsPrimitiveRoot z 3) :
    AnalyticOnNhd ℂ (quotient z) (halfPlane (1/2)) := by
  have h : Differentiable ℂ (fun w : ℂ => (3:ℂ)^(-w)) :=
    fun _ => differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))
  unfold quotient
  simp only [div_eq_mul_inv]
  exact ((continued_analytic false hz).sub
    ((h.differentiableOn.analyticOnNhd (open_halfPlane _)).mul
      (continued_analytic true hz))).mul analyticOnNhd_const

private theorem powers (s : ℂ) :
    (3:ℂ)^(1-2*s) - 3^(-s) = 3^(-s) * columnFactor s := by
  rw [show 1-2*s = -s+(1-s) by ring,Complex.cpow_add _ _ (by norm_num),columnFactor]
  ring

private theorem quotient_real (hz : IsPrimitiveRoot z 3) {t : ℝ} (ht : 1 < t) :
    quotient z t * riemannZeta t = dedekindZeta K t := by
  have hs : 1 < (t:ℂ).re := ht
  have hS : continued false z t = complexSeries z t := by
    rw [continued_eq false hz hs,ordinary_real false _ ht]
    rfl
  have hc : (↑(((3 : ℝ) ^ (1 - 2*t) - (3 : ℝ) ^ (-t)) / 2 * unweighted t) : ℂ) =
      (3:ℂ)^(-(t:ℂ)) * continued true z t := by
    rw [column_eq hz hs,Z_real ht,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_cpow (by norm_num),Complex.ofReal_cpow (by norm_num)]
    push_cast
    rw [powers]
    ring
  rw [quotient,hS,Cubic.equation_six hz ht,hc,add_sub_cancel_right]
  have hn := riemannZeta_ne_zero_of_one_le_re hs.le
  field_simp

theorem riemann_analytic : AnalyticOnNhd ℂ riemannZeta (halfPlane 1) := by
  apply DifferentiableOn.analyticOnNhd _ (open_halfPlane _)
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_riemannZeta
  exact fun h => (show 1 < w.re from hw).ne (by rw [h,Complex.one_re])

theorem quotient_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    quotient z s * riemannZeta s = dedekindZeta K s := by
  have hf : AnalyticOnNhd ℂ (quotient z) (halfPlane 1) :=
    fun w hw => quotient_analytic hz w (lt_trans (by norm_num : (1:ℝ)/2 < 1) hw)
  exact extend (hf.mul riemann_analytic) (dedekind_analytic K) (fun _ ht => quotient_real hz ht) hs

/-- Equation (6) on the open half-plane of absolute convergence. -/
theorem equation_six_complex (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    ordinary false z s = 2 * dedekindZeta K s / riemannZeta s +
      ((3:ℂ)^(1-2*s) - 3^(-s)) / 2 * Z s := by
  rw [← continued_eq false hz hs,← quotient_eq hz hs,quotient,column_eq hz hs,powers]
  have hn := riemannZeta_ne_zero_of_one_le_re hs.le
  field_simp
  ring


def numerator (z s : ℂ) := quotient z s * rζ s
def Kext (z s : ℂ) := numerator z s / (s-1)

theorem numerator_analytic (hz : IsPrimitiveRoot z 3) :
    AnalyticOnNhd ℂ (numerator z) (halfPlane (1/2)) :=
  (quotient_analytic hz).mul (fun s _ => rζ_analytic s (Set.mem_univ _))

theorem Kext_meromorphic (hz : IsPrimitiveRoot z 3) :
    MeromorphicOn (Kext z) (halfPlane (1/2)) :=
  fun s hs => ((numerator_analytic hz s hs).meromorphicAt).div
    (analyticAt_id.sub analyticAt_const).meromorphicAt

theorem Kext_analytic (hz : IsPrimitiveRoot z 3) (hs : 1/2 < s.re) (hn : s ≠ 1) :
    AnalyticAt ℂ (Kext z) s :=
  (numerator_analytic hz s hs).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hn)

theorem numerator_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    numerator z s = (s-1) * dedekindZeta K s := by
  have hn : s ≠ 1 := fun h => hs.ne (by rw [h,Complex.one_re])
  rw [numerator,rζ_eq hn,← quotient_eq hz hs]
  ring

theorem Kext_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    Kext z s = dedekindZeta K s := by
  have hn : s ≠ 1 := fun h => hs.ne (by rw [h,Complex.one_re])
  rw [Kext,numerator_eq hz hs,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem one_mem_half : (1:ℂ) ∈ halfPlane (1/2) := by
  change 1/2 < (1:ℂ).re
  norm_num

theorem numerator_one (hz : IsPrimitiveRoot z 3) :
    numerator z 1 = ↑(dedekindZeta_residue K) := by
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (1:ℝ)) (s := Set.Ioi 1)).tendsto
  refine tendsto_nhds_unique
    ((numerator_analytic hz 1 one_mem_half).continuousAt.tendsto.comp hc) ?_
  apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (numerator_eq hz (show 1 < (t:ℂ).re from ht)).symm

/-- The order, leading coefficient, punctured limit and contour integral
of the continuation obtained from either primitive cube root. -/
theorem Kext_pole (hz : IsPrimitiveRoot z 3) :
    HasSimplePole (Kext z) ↑(π * NumberField.Units.regulator K / (3*√3)) := by
  rw [← Cubic.residue,← numerator_one hz]
  apply simple_pole (numerator_analytic hz 1 one_mem_half) _ EventuallyEq.rfl
  rw [numerator_one hz]
  exact Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)

/-- The continuation, with the original ideal coefficients on Re s > 1
and the explicit logarithmic residue. -/
theorem dedekind_residue :
    ∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane (1/2)) ∧
      (∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s) ∧
      (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → AnalyticAt ℂ F s) ∧
      HasSimplePole F ↑(π * log (1+alpha+alpha^2) / (3*√3)) := by
  refine ⟨Kext zeta, Kext_meromorphic zeta_primitive, fun _ => Kext_eq zeta_primitive,
    fun _ => Kext_analytic zeta_primitive, ?_⟩
  rw [← Cubic.regulator_by_series]
  exact Kext_pole zeta_primitive

end
end Gauss.Continuation
