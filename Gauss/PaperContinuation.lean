import Gauss.CubicContinuation
import Gauss.EllipsePole

/-! Equation (6) in its printed normalization, with both zeta functions
given by their ideal coefficients, and the values of the two regular series. -/
namespace Gauss.Continuation
noncomputable section
open Real Filter Topology Products NumberField
open Gauss.Cubic (K)

variable {s z : ℂ}

def latticeTerm (w : Point → ℂ) (s : ℂ) (p : Point) :=
  if p = 0 then (0 : ℂ) else w p / ((p.1:ℂ)^2 + 3*(p.2:ℂ)^2)^s

theorem lattice_sum (i : Bool) (hz : ‖z‖ = 1) (hs : 1 < s.re) :
    HasSum (latticeTerm (fun p => z ^ coord i p) s) (ordinary i z s) := by
  have hd : Summable (fun p : Point => if p = 0 then (1:ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  have he : (∑' p : Point, if p = 0 then (1:ℂ) else 0) = 1 := by simp
  rw [ordinary_eq i hz hs,← he]
  apply ((term_summable i hz hs).hasSum.sub hd.hasSum).congr_fun
  intro p
  simp only [latticeTerm]
  by_cases hp : p = 0
  · subst p
    have hc : coord i 0 = 0 := by cases i <;> rfl
    simp [term,hc,power,height]
  rw [if_neg hp,if_neg hp,sub_zero,term,power,height_eq hp,Complex.cpow_neg,div_eq_mul_inv]
  push_cast
  rfl

theorem Z_sum (hs : 1 < s.re) :
    HasSum (latticeTerm (fun _ => 1) s) (Z s) := by
  simpa only [one_zpow] using lattice_sum false (norm_one : ‖(1:ℂ)‖ = 1) hs

theorem rational_eq (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  exact extend (dedekind_analytic ℚ) riemann_analytic (fun _ ht => Cubic.rational_zeta ht) hs

theorem equation_six (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    HasSum (latticeTerm (fun p => z ^ p.2) s)
      (2 * dedekindZeta K s / dedekindZeta ℚ s +
        ((3:ℂ)^(1-2*s) - 3^(-s)) / 2 * ∑' p, latticeTerm (fun _ => 1) s p) := by
  rw [rational_eq hs,(Z_sum hs).tsum_eq,← equation_six_complex hz hs]
  exact lattice_sum false (hz.norm'_eq_one (by decide)) hs

theorem other_index (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    HasSum (latticeTerm (fun p => z ^ p.1) s)
      (((3:ℂ)^(1-s) - 1) / 2 * Z s) := by
  rw [← columnFactor,← column_eq hz hs,continued_eq true hz hs]
  exact lattice_sum true (hz.norm'_eq_one (by decide)) hs

private theorem at_one (i : Bool) (hz : IsPrimitiveRoot z 3) :
    Tendsto (fun t : ℝ => ∑' p, z ^ coord i p * (mass t p : ℂ)) (𝓝[>] 1)
      (𝓝 (continued i z 1)) := by
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (1:ℝ)) (s := Set.Ioi 1)).tendsto
  apply ((continued_analytic i hz 1 one_mem_half).continuousAt.tendsto.comp hc).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (continued_eq i hz (show 1 < (t:ℂ).re from ht)).trans (ordinary_real i z ht)

theorem weighted_one (hz : IsPrimitiveRoot z 3) : continued false z 1 = ↑result :=
  tendsto_nhds_unique (at_one false hz) (complex_right_value hz)

theorem other_one (hz : IsPrimitiveRoot z 3) :
    continued true z 1 = ↑(-π/(2*√3)*log 3 : ℝ) :=
  tendsto_nhds_unique (at_one true hz) (Forms.swap_limit hz)

end
end Gauss.Continuation
