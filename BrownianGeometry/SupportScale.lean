import BrownianGeometry.Support

/-!
# A passage probability independent of scale

Translate and rotate the starting point to the inner square. One step
places the path below the rectangle. A fixed number of upward steps
then takes it across. Only the relative accuracy of a step matters.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology TopologicalSpace
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {a z y u b : ℂ} {r : ℝ}

namespace PlanarMotion

noncomputable def cap (μ : Measure W) (X : ℝ → W → ℂ) : ℝ≥0∞ :=
  μ ((hit X 1) ⁻¹' ball 1 (1/100))

theorem cap_pos (h : PlanarMotion F μ X) : 0 < cap μ X := by
  simpa [cap] using h.hit_arc_pos (a := 1) one_ne_zero (show (0:ℝ) < 1/100 by norm_num)

private theorem prob (h : PlanarMotion F μ X) {R : ℝ} (pos : 0 < R) (a : ℂ) (d : ℝ) :
    (μ.real (hit X R ⁻¹' ball a d) : ℂ) =
    circleAverage ((ball a d).indicator (fun _ => (1 : ℂ))) 0 R := by
  have meas : Measurable (hit X R) :=
    h.gaussian.measurable_exitPoint h.complete isOpen_ball h.adapted
      (h.paths.mono fun _ hw => hw.1) (R := R)
      (fun z hz => (Complex.abs_re_le_norm _).trans (by
        rw [← dist_eq_norm]; exact (mem_ball.mp hz).le))
  rw [← h.uniform_hit pos 0 (measurable_const.indicator isOpen_ball.measurableSet)
    (M := 1) (by intro w; by_cases hw : w ∈ ball a d <;> simp [hw])]
  simp_rw [zero_add]
  have eq : (fun w => (ball a d).indicator (fun _ => (1 : ℂ)) (hit X R w)) =
      (hit X R ⁻¹' ball a d).indicator (fun _ => (1 : ℂ)) := by
    funext w
    by_cases hw : hit X R w ∈ ball a d <;> simp [hw]
  rw [eq,integral_indicator_const _ (meas isOpen_ball.measurableSet)]
  simp

/-- A cap of fixed relative size has the same mass for every radius and direction. -/
theorem cap_eq (h : PlanarMotion F μ X) (ha : a ≠ 0) :
    μ ((hit X ‖a‖) ⁻¹' ball a (‖a‖/100)) = cap μ X := by
  unfold cap
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
  apply Complex.ofReal_injective
  change (μ.real _ : ℂ) = (μ.real _ : ℂ)
  rw [h.prob (norm_pos_iff.mpr ha), h.prob one_pos,
    circleAverage_eq_integral_add a.arg, circleAverage_eq_integral_add 0]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have eq : circleMap 0 ‖a‖ (θ + a.arg) = a * circleMap 0 1 (θ + 0) := by
    simp only [circleMap,zero_add,add_zero, Complex.ofReal_add, add_mul,Complex.exp_add,
      Complex.ofReal_one,one_mul]
    rw [mul_comm (Complex.exp (↑θ * Complex.I)),← mul_assoc,Complex.norm_mul_exp_arg_mul_I]
  rw [eq]
  have iff : a * circleMap 0 1 (θ + 0) ∈ ball a (‖a‖/100) ↔
      circleMap 0 1 (θ + 0) ∈ ball (1:ℂ) (1/100) := by
    rw [mem_ball,mem_ball,dist_eq_norm,dist_eq_norm,
      show a * circleMap 0 1 (θ + 0) - a = a * (circleMap 0 1 (θ + 0)-1) by ring,
      norm_mul,show ‖a‖/100 = ‖a‖*(1/100) by ring,mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)]
  by_cases hx : a * circleMap 0 1 (θ + 0) ∈ ball a (‖a‖/100)
  · rw [indicator_of_mem hx,indicator_of_mem (iff.mp hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt iff.mpr hx)]

end PlanarMotion

namespace Passage

theorem upward (P : Passage F μ) (h : PlanarMotion F μ X) (hu : ‖u‖ = 1)
    (hr : 0 < r) (n : ℕ) :
    ∃ Q : Passage F μ, μ Q.event = μ P.event * PlanarMotion.cap μ X ^ n ∧
      ∀ᵐ w ∂μ, w ∈ Q.event → w ∈ P.event ∧ P.time w ≤ Q.time w ∧
        let Y := fun t => u * (X t w - X (P.time w) w)
        |(Y (Q.time w)).re| ≤ n * (r/25) ∧
        n * (3*r) ≤ (Y (Q.time w)).im ∧
        ∀ s ∈ Icc (P.time w) (Q.time w),
          |(Y s).re| ≤ n * (r/25) + 4*r ∧ ‖Y s‖ ≤ n * (4*r) := by
  let v : ℂ := ⟨0,4*r⟩
  let a := v/u
  have un : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have size : ‖a‖ = 4*r := by
    rw [show a = v/u from rfl,norm_div,hu,div_one]
    rw [show v = (↑(4*r) : ℂ) * Complex.I by apply Complex.ext <;> simp [v], norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have pos : 0 < ‖a‖ := size.symm ▸ (by positivity : 0 < 4*r)
  induction n with
  | zero =>
    refine ⟨P,by simp,ae_of_all _ ?_⟩
    intro w hw
    refine ⟨hw,le_rfl,?_⟩
    simp [hr.le]
  | succ n ih =>
    obtain ⟨Q, mass, spec⟩ := ih
    obtain ⟨L, next, step⟩ := Q.advance h (norm_pos_iff.mp pos) (div_pos pos (by norm_num : (0:ℝ)<100))
    rw [mass,h.cap_eq (norm_pos_iff.mp pos),mul_assoc,← pow_succ] at next
    refine ⟨L,next,?_⟩
    filter_upwards [spec,step] with w hQ hL
    intro hw
    obtain ⟨hq,late,hit,stay⟩ := hL hw
    obtain ⟨hp,prior,x,y,tube⟩ := hQ hq
    refine ⟨hp,prior.trans late,?_⟩
    let Y := fun t => u * (X t w - X (P.time w) w)
    have de (s : ℝ) :
        Y s - Y (Q.time w) = u * (X s w - X (Q.time w) w) := by unfold Y; ring
    have err : ‖Y (L.time w) - Y (Q.time w) - v‖ < r/25 := by
      have ua : u * a = v := mul_div_cancel₀ _ un
      rw [de,show u * (X (L.time w) w - X (Q.time w) w) - v =
          u * (X (L.time w) w - X (Q.time w) w - a) by
            rw [mul_sub u _ a,ua], norm_mul,hu,one_mul,← dist_eq_norm]
      rw [size] at hit
      exact hit.trans_eq (by ring)
    have dx := abs_le.mp ((Complex.abs_re_le_norm _).trans err.le)
    have dy := abs_le.mp ((Complex.abs_im_le_norm _).trans err.le)
    simp only [Complex.sub_re,Complex.sub_im,show v.re = 0 from rfl,show v.im = 4*r from rfl] at dx dy
    change |(Y (Q.time w)).re| ≤ _ at x
    change _ ≤ (Y (Q.time w)).im at y
    simp only [Nat.cast_add,Nat.cast_one]
    constructor
    · change |(Y (L.time w)).re| ≤ _
      rw [abs_le]
      constructor <;> linarith only [dx,abs_le.mp x]
    constructor
    · change _ ≤ (Y (L.time w)).im
      linarith only [dy,y,hr]
    intro s hs
    change |(Y s).re| ≤ _ ∧ ‖Y s‖ ≤ _
    have endsize : ‖Y (Q.time w)‖ ≤ n * (4*r) := (tube _ ⟨prior,le_rfl⟩).2
    rcases le_total s (Q.time w) with pre | post
    · obtain ⟨xx,yy⟩ := tube s ⟨hs.1,pre⟩
      change |(Y s).re| ≤ _ at xx
      change ‖Y s‖ ≤ _ at yy
      constructor <;> linarith only [xx,yy,hr]
    have small : ‖Y s - Y (Q.time w)‖ ≤ 4*r := by
      rw [de,norm_mul,hu,one_mul,← dist_eq_norm,← size]
      exact stay _ ⟨post,hs.2⟩
    have d := abs_le.mp ((Complex.abs_re_le_norm _).trans small)
    rw [Complex.sub_re] at d
    constructor
    · rw [abs_le]
      constructor <;> linarith only [d,abs_le.mp x,hr]
    · linarith only [small,endsize,norm_le_norm_sub_add (Y s) (Y (Q.time w))]

end Passage

end BrownianGeometry
