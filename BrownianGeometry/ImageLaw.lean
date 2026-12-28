import BrownianGeometry.ImageWindow

/-! # The entire sequence in the strip has the Brownian law. -/
open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {H : ℂ → ℂ} {p q : ℂ} {ρ : ℂ → ℝ}
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def angleAt (s v : ℂ) : AddCircle (2 * π) := Complex.arg (v-s)

private theorem measurable_angleAt (s : ℂ) : Measurable (angleAt s) :=
  (AddCircle.continuous_mk' (2 * π)).measurable.comp
    (Complex.measurable_arg.comp (measurable_id.sub_const _))

theorem StripFunction.first_law (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    let Y := (g.window r).first X z
    (∀ᵐ w ∂μ, Y w ∈ Ω ∧ dist (H (Y w)) (H z) = ρ (H z)) ∧
    μ.map (angleAt (H z) ∘ H ∘ Y) = AddCircle.haarAddCircle := by
  let V := (fun u => z + u) ⁻¹' Ω
  let G := fun u => H (z+u)
  have vf : IsOpen V := g.opened.preimage (continuous_const.add continuous_id)
  have vz : 0 ∈ V := by simpa [V]
  have bd : Bornology.IsBounded V := by
    obtain ⟨R,b⟩ := (isBounded_iff_subset_closedBall z).mp g.bounded
    refine (isBounded_iff_subset_closedBall 0).mpr ⟨R, fun v hv => ?_⟩
    simpa [mem_closedBall, dist_eq_norm] using (b (show z+v ∈ Ω from hv))
  have gd (v) (hv : v ∈ V) : ContDiffAt ℂ 1 G v :=
    (g.regular _ hv).comp v (contDiffAt_const.add contDiffAt_id)
  have gw (v : ℂ) (hv : v ∈ frontier V) (hp : v ≠ p-z) (hq : v ≠ q-z) :
      ContinuousWithinAt (fun u => (G u).re) V v ∧
      ((G v).re = 0 ∨ (G v).re = 1) := by
    have mem : z+v ∈ frontier Ω := by
      change v ∈ (Homeomorph.addLeft z) ⁻¹' frontier Ω
      rw [Homeomorph.preimage_frontier]
      exact hv
    obtain ⟨hc, hw⟩ := g.wall _ mem (fun e => hp (by rw [← e]; abel))
      (fun e => hq (by rw [← e]; abel))
    exact ⟨hc.comp (continuous_const.add continuous_id).continuousWithinAt
      (show MapsTo (fun u => z+u) V Ω from fun _ hv' => hv'), hw⟩
  have hp := sub_ne_zero.mpr (show p ≠ z from fun e => g.leftEnd (e.symm ▸ hz))
  have hq := sub_ne_zero.mpr (show q ≠ z from fun e => g.rightEnd (e.symm ▸ hz))
  have gm : Measurable G := g.measurable.comp (measurable_const.add measurable_id)
  obtain ⟨hr,hl,hr'⟩ := r.fits _ (g.values hz)
  have h0 : G 0 = H z := by simp [G]
  obtain ⟨ha,hb⟩ := h.strip_circle vf vz bd gm gd hp hq gw hr
    (by rwa [h0]) (by rwa [h0])
  rw [h0] at ha hb
  dsimp only [Function.comp_def, Window.first]
  rw [g.win_eq r hz]
  exact ⟨ha.mono fun _ hw => ⟨hw.2.1,hw.2.2.1⟩,hb⟩

theorem StripRadius.first_law (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {s : ℂ} (hs : s ∈ verticalStrip) :
    let Y := r.window.first X s
    (∀ᵐ w ∂μ, dist (Y w) s = ρ s) ∧
    μ.map (angleAt s ∘ Y) = AddCircle.haarAddCircle := by
  have hp := (r.fits s hs).1
  have he := h.gaussian.exit_ae isOpen_ball (mem_ball_self hp) h.paths
    (R := ρ s) (fun u hu => (Complex.abs_re_le_norm _).trans
      (by rw [← dist_eq_norm]; exact (mem_ball.mp hu).le))
  have hnorm : ∀ᵐ w ∂μ, ‖PlanarMotion.out X (ball 0 (ρ s)) w‖ = ρ s := by
    filter_upwards [he] with w hw
    have ht : PlanarMotion.out X (ball 0 (ρ s)) w ∈ frontier (ball 0 (ρ s)) := hw.2.1
    rwa [frontier_ball _ hp.ne', mem_sphere, dist_zero_right] at ht
  have hi := h.image_exit isOpen_ball (mem_ball_self hp) isBounded_ball hp
    (H := id) (fun _ _ => contDiffAt_id) (fun u hu => by
      rw [← dist_eq_norm]; exact (mem_ball.mp hu).le)
    (hnorm.mono fun w hw => ⟨continuousAt_id, by simp [hw]⟩) measurable_id
  simpa only [Window.first, r.win_eq, dist_eq_norm, Function.comp_def,
    angleAt, id_eq, add_sub_cancel_left, sub_zero] using And.intro hnorm hi

omit [IsProbabilityMeasure μ] in
private theorem reconstruct {Y : W → ℂ} {s : ℂ} {R : ℝ} (hy : Measurable Y)
    (hs : ∀ᵐ w ∂μ, dist (Y w) s = R) :
    μ.map Y = (μ.map (angleAt s ∘ Y)).map
      (fun a : AddCircle (2 * π) => s + R * fourier 1 a) := by
  rw [Measure.map_map (continuous_const.add
    (continuous_const.mul (fourier 1).continuous)).measurable ((measurable_angleAt s).comp hy)]
  apply Measure.map_congr
  filter_upwards [hs] with w hw
  rw [dist_eq_norm] at hw
  simp only [Function.comp_apply, angleAt, fourier_one, AddCircle.toCircle_apply_mk,
    div_self (show 2 * π ≠ 0 by positivity), one_mul, Circle.coe_exp, ← hw,
    Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

/-- Equality in law on the whole sequence space, with the original
source times and the Brownian strip times generally different. -/
theorem StripFunction.joint_samples (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    IdentDistrib ((g.window r).record H X z) (r.window.record id X (H z)) μ μ := by
  apply Window.same_law _ _ h g.measurable (g.narrow r) (fun _ _ => r.narrow _)
    (fun _ ha => (g.first_law r h ha).1.mono fun _ hw => hw.1) _ hz
  intro a ha
  have hd := g.measurable.comp (Window.measurable_first h (g.narrow r a ha))
  have he := Window.measurable_first h (r.narrow (H a))
  refine ⟨hd.aemeasurable, he.aemeasurable, ?_⟩
  obtain ⟨hi,hl⟩ := g.first_law r h ha
  obtain ⟨he',hl'⟩ := r.first_law h (g.values ha)
  rw [reconstruct hd (s := H a) (R := ρ (H a)) (hi.mono fun _ hw => hw.2),
    reconstruct he he', hl, hl']


end
end BrownianGeometry
