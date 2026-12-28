import BrownianGeometry.Polarity

/-!
# A circle in the strip

Translate the source so that the motion starts at zero. The first
contact is the exit from the inverse image of the open disk. Only the
real part of the map is prescribed on the boundary, with two exceptions.
No inverse, nonvanishing derivative or Brownian time change is required.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology

namespace BrownianGeometry.PlanarMotion

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {H : ℂ → ℂ} {R : ℝ}

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

omit [IsProbabilityMeasure μ] in
private theorem edge {b : ℂ} (ho : IsOpen Ω) (hc : ContinuousOn H Ω)
    (left : R < (H 0).re) (right : R < 1 - (H 0).re)
    (wall : b ∈ frontier Ω →
        ContinuousWithinAt (fun z => (H z).re) Ω b ∧ ((H b).re = 0 ∨ (H b).re = 1))
    (hu' : b ∈ frontier (Ω ∩ H ⁻¹' ball (H 0) R)) :
    b ∈ Ω ∧ dist (H b) (H 0) = R := by
  let U := Ω ∩ H ⁻¹' ball (H 0) R
  change b ∈ frontier U at hu'
  have hu : IsOpen U := hc.isOpen_inter_preimage ho isOpen_ball
  have su : U ⊆ Ω := inter_subset_left
  have disk : MapsTo H U (closedBall (H 0) R) := by
    intro z h'
    have hz : H z ∈ ball (H 0) R := h'.2
    exact ball_subset_closedBall hz
  rw [hu.frontier_eq] at hu'
  have inside : b ∈ Ω := by
    by_contra hb
    have fr : b ∈ frontier Ω := by
      rw [ho.frontier_eq]
      exact ⟨closure_mono su hu'.1, hb⟩
    obtain ⟨cnt, side⟩ := wall fr
    have proj : MapsTo (fun z => (H z).re) U (closedBall (H 0).re R) := by
      intro z h'
      change dist (H z).re (H 0).re ≤ R
      have hh : dist (H z) (H 0) ≤ R := disk h'
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hh
      exact (Complex.abs_re_le_norm (H z - H 0)).trans hh
    have near := (cnt.mono su).mem_closure hu'.1 proj
    rw [isClosed_closedBall.closure_eq, mem_closedBall, Real.dist_eq, abs_le] at near
    change -R ≤ (H b).re - (H 0).re ∧ (H b).re - (H 0).re ≤ R at near
    rcases side with hl | hl
    · rw [hl, zero_sub, neg_le_neg_iff] at near
      exact left.not_ge near.1
    · rw [hl] at near
      exact right.not_ge near.2
  have hb := ((hc b inside).mono su).mem_closure hu'.1 disk
  rw [isClosed_closedBall.closure_eq, mem_closedBall] at hb
  exact ⟨inside, hb.antisymm (le_of_not_gt fun lt => hu'.2 ⟨inside, lt⟩)⟩

theorem strip_circle (h : PlanarMotion F μ X) (ho : IsOpen Ω) (hz : 0 ∈ Ω)
    (bound : Bornology.IsBounded Ω) (hm : Measurable H)
    (hd : ∀ z ∈ Ω, ContDiffAt ℂ 1 H z)
    {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (walls : ∀ b ∈ frontier Ω, b ≠ p → b ≠ q →
        ContinuousWithinAt (fun z => (H z).re) Ω b ∧ ((H b).re = 0 ∨ (H b).re = 1))
    (pos : 0 < R) (left : R < (H 0).re) (right : R < 1 - (H 0).re) :
    let U := Ω ∩ H ⁻¹' ball (H 0) R
    (∀ᵐ w ∂μ, let τ := exitTime U (fun s => X s w); 0 < τ ∧
               X τ w ∈ Ω ∧ dist (H (X τ w)) (H 0) = R ∧
               ∀ t ∈ Ico 0 τ, X t w ∈ Ω ∧ dist (H (X t w)) (H 0) < R) ∧
    μ.map (fun w => (Complex.arg (H (out X U w) - H 0) : AddCircle (2 * π))) =
      AddCircle.haarAddCircle := by
  let U := Ω ∩ H ⁻¹' ball (H 0) R
  have hc : ContinuousOn H Ω := fun z h' => (hd z h').continuousAt.continuousWithinAt
  have hu : IsOpen U := hc.isOpen_inter_preimage ho isOpen_ball
  have su : U ⊆ Ω := inter_subset_left
  have hu0 : 0 ∈ U := ⟨hz, mem_ball_self (x := H 0) pos⟩
  have disk : MapsTo H U (closedBall (H 0) R) := by
    intro z h'
    have hz : H z ∈ ball (H 0) R := h'.2
    exact ball_subset_closedBall hz
  obtain ⟨M, bd⟩ := (isBounded_iff_subset_closedBall 0).mp bound
  have hex := h.gaussian.exit_ae hu hu0 h.paths (R := M) (fun z h' =>
    (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact mem_closedBall.mp (bd (su h'))))
  have ends : ∀ᵐ w ∂μ, out X U w ∈ Ω ∧ dist (H (out X U w)) (H 0) = R := by
    filter_upwards [hex, h.points_polar hp, h.points_polar hq] with w hx missp missq
    let b := out X U w
    exact edge (b := b) ho hc left right
      (fun fr => walls b fr (missp _ hx.1.le) (missq _ hx.1.le)) hx.2.1
  constructor
  · filter_upwards [hex, ends] with w hx hy
    exact ⟨hx.1, hy.1, hy.2, fun t ht => ⟨(hx.2.2 ht).1, (hx.2.2 ht).2⟩⟩
  · refine h.image_exit hu hu0 (bound.subset su) pos (fun _ hz' => hd _ (su hz'))
      (fun z hu' => ?_) ?_ hm
    · rw [← dist_eq_norm]
      exact (show dist (H z) (H 0) ≤ R from disk hu')
    · filter_upwards [ends] with w hw
      exact ⟨(hd _ hw.1).continuousAt, by rw [← dist_eq_norm]; exact hw.2⟩

end BrownianGeometry.PlanarMotion
