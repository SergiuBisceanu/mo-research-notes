import BrownianGeometry.JointSamples
import BrownianGeometry.Wall

/-!
# Comparing a source path with a strip path

The source window stops on leaving the inverse image of the disk in the
strip. Its first point is described by the Fourier calculation. We compare
the whole sequence to successive first contacts in the strip.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

/-- Conditions on the function, before injectivity and surjectivity. -/
structure StripFunction (Ω : Set ℂ) (H : ℂ → ℂ) (p q : ℂ) : Prop where
  opened : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  measurable : Measurable H
  diff : ∀ z ∈ Ω, DifferentiableAt ℂ H z
  regular : ∀ z ∈ Ω, ContDiffAt ℂ 1 H z
  values : MapsTo H Ω verticalStrip
  leftEnd : p ∉ Ω
  rightEnd : q ∉ Ω
  wall : ∀ b ∈ frontier Ω, b ≠ p → b ≠ q →
    ContinuousWithinAt (fun z => (H z).re) Ω b ∧ ((H b).re = 0 ∨ (H b).re = 1)

/-- The choice is free at each step, subject to strict containment. -/
structure StripRadius (ρ : ℂ → ℝ) : Prop where
  cont : Continuous ρ
  fits : ∀ s ∈ verticalStrip, 0 < ρ s ∧ ρ s < s.re ∧ ρ s < 1 - s.re

def meshRadius (ε : ℝ) (s : ℂ) : ℝ := min ε (min s.re (1 - s.re) / 2)

theorem mesh_fits {ε : ℝ} (he : 0 < ε) : StripRadius (meshRadius ε) := by
  refine ⟨continuous_const.min ((Complex.continuous_re.min
    (continuous_const.sub Complex.continuous_re)).div_const _), ?_⟩
  intro s hs
  have hp : 0 < min s.re (1 - s.re) := lt_min hs.1 (sub_pos.mpr hs.2)
  have hl := lt_of_le_of_lt (min_le_right ε _) (half_lt_self hp)
  exact ⟨lt_min he (half_pos hp), hl.trans_le (min_le_left _ _),
    hl.trans_le (min_le_right _ _)⟩

namespace StripFunction

variable {Ω : Set ℂ} {H : ℂ → ℂ} {p q : ℂ} {ρ : ℂ → ℝ}

theorem continuous (g : StripFunction Ω H p q) : ContinuousOn H Ω :=
  fun z hz => (g.diff z hz).continuousAt.continuousWithinAt

def window (g : StripFunction Ω H p q) (r : StripRadius ρ) : Window where
  region := {a | a.1 ∈ Ω ∧ a.1 + a.2 ∈ Ω ∧ dist (H (a.1 + a.2)) (H a.1) < ρ (H a.1)}
  open_region := by
    let V := {a : ℂ × ℂ | a.1 ∈ Ω ∧ a.1 + a.2 ∈ Ω}
    have hv : IsOpen V := (g.opened.preimage continuous_fst).inter
      (g.opened.preimage (continuous_fst.add continuous_snd))
    have c := g.continuous.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst V Ω from fun _ ha => ha.1)
    have d := g.continuous.comp (continuous_fst.add continuous_snd).continuousOn
      (show MapsTo (fun a : ℂ × ℂ => a.1 + a.2) V Ω from fun _ ha => ha.2)
    have e := (continuous_dist.comp_continuousOn (d.prodMk c)).sub
      (r.cont.comp_continuousOn c)
    have h := e.isOpen_inter_preimage hv (isOpen_Iio (a := 0))
    convert h using 1
    ext a
    change _ ↔ (a.1 ∈ Ω ∧ a.1 + a.2 ∈ Ω) ∧ dist (H (a.1 + a.2)) (H a.1) - ρ (H a.1) < 0
    rw [sub_neg, and_assoc]
    rfl
  proper := ⟨(p,0), fun h => g.leftEnd h.1⟩

theorem win_eq (g : StripFunction Ω H p q) (r : StripRadius ρ)
    {z : ℂ} (hz : z ∈ Ω) :
    (g.window r).fromPoint z = (fun u => z + u) ⁻¹' Ω ∩
      (fun u => H (z + u)) ⁻¹' ball (H z) (ρ (H z)) := by
  ext u
  exact and_iff_right hz

theorem narrow (g : StripFunction Ω H p q) (r : StripRadius ρ) (z : ℂ) (_ : z ∈ Ω) :
    (g.window r).narrow z := by
  obtain ⟨R,bd⟩ := (isBounded_iff_subset_closedBall z).mp g.bounded
  refine ⟨R, fun v hv => (Complex.abs_re_le_norm _).trans ?_⟩
  have h := mem_closedBall.mp (bd (show z+v ∈ Ω from hv.2.1))
  simpa [dist_eq_norm] using h

end StripFunction

namespace StripRadius

variable {ρ : ℂ → ℝ}

def window (r : StripRadius ρ) : Window where
  region := {a | ‖a.2‖ < ρ a.1}
  open_region := isOpen_lt continuous_snd.norm (r.cont.comp continuous_fst)
  proper := ⟨(0,(ρ 0 : ℂ)), fun h => (lt_irrefl (ρ 0))
    (lt_of_le_of_lt (by simp [le_abs_self]) (show ‖(ρ 0 : ℂ)‖ < ρ 0 from h))⟩

theorem win_eq (r : StripRadius ρ) (z : ℂ) : r.window.fromPoint z = ball 0 (ρ z) := by
  ext u
  simp [Window.fromPoint, window, mem_ball]

theorem narrow (r : StripRadius ρ) (z : ℂ) : r.window.narrow z := by
  refine ⟨ρ z, fun v hv => (Complex.abs_re_le_norm _).trans ?_⟩
  rw [sub_zero]
  exact (show ‖v‖ < ρ z from hv).le

end StripRadius

end
end BrownianGeometry
