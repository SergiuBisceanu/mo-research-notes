import Gauss.ThetaSplit
import Gauss.Residue
import Gauss.EllipseCount
/-! Remove the pole from the two corrections. We use the ellipse
count in §7. Gauss.Residue gives a second proof by integral comparison. -/
namespace Gauss.Forms
open Real Filter Topology Products
noncomputable section

theorem swap_scalar :
    Tendsto (fun s : ℝ => ((3:ℝ)^(1-s)-1)/2*unweighted s)
      (𝓝[>] 1) (𝓝 (-π/(2*√3)*log 3)) := by
  let f : ℝ → ℝ := fun s => exp (log 3 * (1-s))
  have hd : HasDerivAt f (-log 3) 1 := by
    simpa [f] using (((hasDerivAt_id' (1:ℝ)).const_sub 1).const_mul (log 3)).exp
  have ht := ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.div_const 2).mul Ellipse.residue_from_count
  rw [show -log 3 / 2 * (π/√3) = -π/(2*√3)*log 3 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  rw [slope_def_field, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  simp only [f,sub_self,mul_zero,exp_zero]
  field_simp

theorem swap_limit {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    Tendsto (fun s : ℝ => ∑' x, swapped z s x) (𝓝[>] 1)
      (𝓝 ((-π/(2*√3)*log 3 : ℝ):ℂ)) := by
  apply ((Complex.continuous_ofReal.tendsto _).comp (swap_scalar)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (swapped_value hz hs).symm

theorem third_limit :
    Tendsto (fun s : ℝ => ((3:ℝ)^(1-2*s)-(3:ℝ)^(-s))/2*unweighted s)
      (𝓝[>] 1) (𝓝 (-π/(6*√3)*log 3)) := by
  have h : Continuous (fun s : ℝ => (3:ℝ)^(-s)) := by fun_prop (disch := norm_num)
  have ht : Tendsto (fun s : ℝ => (3:ℝ)^(-s)) (𝓝[>] 1) (𝓝 ((3:ℝ)^(-(1:ℝ)))) :=
    (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have hh := ht.mul (swap_scalar)
  rw [Real.rpow_neg_one,show (3:ℝ)⁻¹*(-π/(2*√3)*log 3) = -π/(6*√3)*log 3 by ring] at hh
  apply hh.congr
  intro s
  rw [show 1-2*s = -s+(1-s) by ring,Real.rpow_add (by norm_num : (0:ℝ)<3)]
  ring

theorem difference_limit :
    Tendsto (fun s => seriesA s - seriesB s) (𝓝[>] 1)
      (𝓝 (2*π/(3*√3)*log (1+alpha+alpha^2))) := by
  have ht := ((Complex.continuous_re.tendsto _).comp
    (complex_right_value zeta_primitive)).sub (third_limit)
  have ha : 0 < alpha := by unfold alpha; positivity
  have eq : (result : ℂ).re - -π/(6*√3)*log 3 =
      2*π/(3*√3)*log (1+alpha+alpha^2) := by
    rw [Complex.ofReal_re, result, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by norm_num : (0:ℝ)<3)]
    ring
  rw [eq] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,theta_split zeta_primitive hs, Complex.ofReal_re, add_sub_cancel_right]

/-- The character exponent is evaluated on residue pairs (m,r) with m a unit. -/
theorem multiplicative :
    ∀ x y v w : ZMod 3, x ≠ 0 → v ≠ 0 →
       (x*w+y*v)/(x*v-3*y*w) = y/x+w/v := by
  intro x y v w hx hv
  rw [show (3:ZMod 3) = 0 by decide,zero_mul,zero_mul,sub_zero]
  field_simp
  ring

theorem rotate :
    ∀ x y : ZMod 3, x ≠ 0 →
      ((x-y)/2)/(-(x+3*y)/2) = y/x-1 := by
  intro x y hx
  have hn : (2:ZMod 3) ≠ 0 := by decide
  rw [show (3:ZMod 3) = 0 by decide,zero_mul,add_zero]
  field_simp
  ring

end
end Gauss.Forms
