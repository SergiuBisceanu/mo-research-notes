import Gauss.LatticeContinuation
import Gauss.SimplePole
import Gauss.EllipseCount

/-!
# The pole of the unweighted ellipse series

The column identity gives the continuation by division. Its denominator
has a simple zero at one. The real counting estimate then determines the
value of the analytic numerator there.
-/

namespace Gauss.Continuation
noncomputable section
open Real Filter Topology

variable {z s : ℂ}

def Zext (z s : ℂ) := 2 * continued true z s / columnFactor s

theorem column_ne (hs : 1 < s.re) : columnFactor s ≠ 0 := by
  have h : ‖(3:ℂ) ^ (1-s)‖ < 1 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num),
      Complex.sub_re, Complex.one_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs)
  exact sub_ne_zero.mpr (fun he => by rw [he, norm_one] at h; exact lt_irrefl _ h)

theorem Zext_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) : Zext z s = Z s := by
  rw [Zext, column_eq hz hs, div_eq_iff (column_ne hs)]
  ring

theorem Zext_meromorphic (hz : IsPrimitiveRoot z 3) :
    MeromorphicOn (Zext z) (halfPlane (1/2)) :=
  ((analyticOnNhd_const (v := (2:ℂ))).mul (continued_analytic true hz)).meromorphicOn.div
    (column_diff.differentiableOn.analyticOnNhd (open_halfPlane _)).meromorphicOn

theorem column_deriv : deriv columnFactor 1 = -Complex.log 3 := by
  have h := ((((hasDerivAt_id' (1:ℂ)).const_sub 1).const_cpow
    (Or.inl (by norm_num : (3:ℂ) ≠ 0))).sub_const 1).deriv
  change deriv columnFactor 1 = _ at h
  simpa using h

private def regularZ (z s : ℂ) := 2 * continued true z s / dslope columnFactor 1 s

private theorem Zext_div (z s : ℂ) : Zext z s = regularZ z s / (s-1) := by
  have h := sub_smul_dslope columnFactor 1 s
  rw [smul_eq_mul, show columnFactor 1 = 0 by simp [columnFactor], sub_zero] at h
  rw [Zext, regularZ, ← h, div_mul_eq_div_div_swap]

private theorem regularZ_analytic (hz : IsPrimitiveRoot z 3) :
    AnalyticAt ℂ (regularZ z) 1 := by
  have hd : AnalyticAt ℂ (dslope columnFactor 1) 1 :=
    ((Complex.differentiableOn_dslope univ_mem).mpr column_diff.differentiableOn).analyticOnNhd
      isOpen_univ _ (Set.mem_univ _)
  have h : (1:ℂ) ∈ halfPlane (1/2) := by norm_num [halfPlane]
  refine ((analyticAt_const (v := (2:ℂ))).mul (continued_analytic true hz 1 h)).div hd ?_
  rw [dslope_same, column_deriv, neg_ne_zero, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_log (by norm_num), Complex.ofReal_ne_zero]
  exact (Real.log_pos (by norm_num)).ne'

private theorem regularZ_one (hz : IsPrimitiveRoot z 3) :
    regularZ z 1 = ↑(π / √3) := by
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  apply tendsto_nhds_unique ((regularZ_analytic hz).continuousAt.tendsto.comp hc)
  apply ((Complex.continuous_ofReal.tendsto _).comp Ellipse.residue_from_count).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 1 < t := ht
  have hn : (t:ℂ) ≠ 1 := by exact_mod_cast ht'.ne'
  rw [Function.comp_apply, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, ← Z_real ht', ← Zext_eq hz (show 1 < (t:ℂ).re from ht'),
    Zext_div, mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]

theorem Zext_pole (hz : IsPrimitiveRoot z 3) :
    HasSimplePole (Zext z) ↑(π / √3) := by
  rw [← regularZ_one hz]
  exact simple_pole (regularZ_analytic hz)
    (by rw [regularZ_one hz, Complex.ofReal_ne_zero]; positivity)
    (Eventually.of_forall (Zext_div z))

end
end Gauss.Continuation
