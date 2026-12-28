import BrownianGeometry.ImageLaw
import BrownianGeometry.WallMean

/-!
# Relating the measurable record to the original clocks

The record only sees first contacts. The times witnessing those contacts
need not be measurable functions of the record. Pathwise uniqueness
identifies them with the hits used to construct the record.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

def Clocked (b : ℝ → ℂ) (τ : ℝ) (ρ : ℂ → ℝ) (a : ℕ → ℂ) : Prop :=
  ∃ t : ℕ → ℝ, t 0 = 0 ∧ StrictMono t ∧ (∀ n, t n ∈ Ico 0 τ) ∧
    (∀ n, dist (a (n+1)) (a n) = ρ (a n)) ∧ WithinSteps b t ρ ∧
    Tendsto t atTop (𝓝[<] τ) ∧ a = b ∘ t

theorem Clocked.limit {b : ℝ → ℂ} {τ : ℝ} {ρ : ℂ → ℝ} {a : ℕ → ℂ} {Z : ℂ}
    (c : Clocked b τ ρ a) (hz : Tendsto a atTop (𝓝 Z)) :
    Tendsto b (𝓝[<] τ) (𝓝 Z) := by
  obtain ⟨t, _, _, hi, hs, hw, ht, rfl⟩ := c
  exact hw.tendsto ht (fun n => (hi n).2) hz (sampled_radii_tendsto_zero hz hs)

private theorem time_of_hit {U : Set ℂ} {b : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (out : b s ∉ U) (within : MapsTo b (Ico 0 s) U) : exitTime U b = s := by
  let A := Ici (0 : ℝ) ∩ b ⁻¹' Uᶜ
  have ha : s ∈ A := ⟨hs,out⟩
  exact le_antisymm (csInf_le (show BddBelow A from ⟨0,fun _ h => h.1⟩) ha)
    (le_csInf (show A.Nonempty from ⟨s,ha⟩) fun _ h =>
      le_of_not_gt fun lt => h.2 (within ⟨h.1,lt⟩))

variable {ρ : ℂ → ℝ} {Ω : Set ℂ} {H : ℂ → ℂ} {p q : ℂ}

private def atTime (z : ℂ) (b : ℝ → ℂ) (t : ℝ) : Window.State :=
  (z+b t, fun u : ℝ≥0 => b (t+u) - b t)

theorem Window.clocked (D : Window) (r : StripRadius ρ)
    (hd : ∀ x ∈ Ω, ∀ v, x + v ∈ Ω →
      (v ∈ D.fromPoint x ↔ dist (H (x+v)) (H x) < ρ (H x)))
    (hc : ContinuousOn H Ω) (hs : MapsTo H Ω verticalStrip)
    (z : ℂ) {b : ℝ → ℂ} (hb : ContinuousOn b (Ici 0)) (start : b 0 = 0)
    {τ : ℝ} (hp : 0 < τ) (hin : MapsTo (fun t => z+b t) (Ico 0 τ) Ω)
    {a : ℝ} (ha : a = 0 ∨ a = 1)
    (edge : Tendsto (fun t => (H (z+b t)).re) (𝓝[<] τ) (𝓝 a)) :
    Clocked (fun t => H (z+b t)) τ ρ (D.samples H (z,fun u : ℝ≥0 => b u)) := by
  let B := fun t => H (z+b t)
  have cont : ContinuousOn B (Ico 0 τ) := hc.comp
    (continuousOn_const.add (hb.mono Ico_subset_Ici_self)) hin
  have fits (s) (h : s ∈ Ico 0 τ) := r.fits _ (hs (hin h))
  have small (s) (h : s ∈ Ico 0 τ) : ρ (B s) < |a - (B s).re| := by
    rcases ha with rfl | rfl
    · rw [zero_sub, abs_neg]
      exact (fits s h).2.1.trans_le (le_abs_self _)
    · exact (fits s h).2.2.trans_le (le_abs_self _)
  have esc := sampling_escape_of_projection (f := Complex.re) (b := B)
    (fun x y => Complex.abs_re_le_norm (x-y)) edge small
  obtain ⟨t,t0,inc,inside,step,prior,balls,lim⟩ := exists_circle_sampling hp cont
    (r.cont.comp_continuousOn cont) (fun s ht => (fits s ht).1) esc
  have adv (n : ℕ) : D.advance (atTime z b (t n)) = atTime z b (t (n+1)) := by
    let d := fun u => b (t n+u) - b (t n)
    have dc : ContinuousOn d (Ici 0) :=
      (hb.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hu => add_nonneg (inside n).1 hu)).sub continuousOn_const
    have eq (u : ℝ) : z + b (t n) + d u = z + b (t n + u) := by unfold d; abel
    have iff' (u : ℝ) (hu : 0 ≤ u) (ht : t n + u ≤ t (n+1)) :
        d u ∈ D.fromPoint (z + b (t n)) ↔ dist (B (t n + u)) (B (t n)) < ρ (B (t n)) := by
      have hh : t n + u ∈ Ico 0 τ := ⟨add_nonneg (inside n).1 hu, ht.trans_lt (inside _).2⟩
      rw [hd _ (hin (inside n)) _ (by rw [eq]; exact hin hh), eq]
    have stop : exitTime (D.fromPoint (z + b (t n))) d = t (n+1) - t n := by
      have nn := sub_nonneg.mpr (inc.monotone (Nat.le_succ n))
      apply time_of_hit nn
      · rw [iff' _ nn (by simp), add_sub_cancel, step]
        exact lt_irrefl _
      · intro u hu
        have lt : t n + u < t (n+1) := by linarith [hu.2]
        exact (iff' _ hu.1 lt.le).mpr (prior n _ ⟨le_add_of_nonneg_right hu.1, lt⟩)
    unfold atTime
    rw [D.advance_eq (z+b (t n)) dc, stop, eq, add_sub_cancel]
    congr 1
    funext u
    unfold d
    rw [← add_assoc, add_sub_cancel]
    abel
  have same (n : ℕ) : D.advance^[n] (z,fun u : ℝ≥0 => b u) = atTime z b (t n) := by
    induction n with
    | zero => simp [t0, atTime, start]
    | succ n ih => rw [Function.iterate_succ_apply', ih, adv]
  have record : D.samples H (z, fun u : ℝ≥0 => b u) = B ∘ t := by
    funext n
    rw [Window.samples, same]
    rfl
  rw [record]
  exact ⟨t,t0,inc,inside,step,balls,lim,rfl⟩

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}

theorem StripRadius.clocked (r : StripRadius ρ) (h : PlanarMotion F μ X) {s : ℂ}
    (hs : s ∈ verticalStrip) :
    ∀ᵐ w ∂μ, let b := fun t => s + X t w
      Clocked b (exitTime verticalStrip b) ρ (r.window.record id X s w) ∧
        Tendsto (r.window.record id X s w) atTop (𝓝 (stripExit X s w)) := by
  filter_upwards [h.paths, h.strip_exit_ae hs, h.stripExit_eq s, h.walls_ae hs]
    with w hw he eq wall
  let b := fun t => s + X t w
  let τ := exitTime verticalStrip b
  have hc : ContinuousOn b (Ici 0) := continuousOn_const.add hw.1
  have hb : Tendsto b (𝓝[<] τ) (𝓝 (stripExit X s w)) := by
    rw [eq]
    exact (hc τ he.1.le).tendsto.mono_left (nhdsWithin_le_of_mem
      ((le_mem_nhds he.1).filter_mono nhdsWithin_le_nhds))
  have sch : Clocked b τ ρ (r.window.record id X s w) :=
    r.window.clocked r (H := id) (Ω := verticalStrip)
      (fun x _ v _ => by simp [r.win_eq, mem_ball, dist_eq_norm])
      continuousOn_id (fun _ hx => hx) s hw.1 hw.2 he.1 he.2.2 wall
      (Complex.continuous_re.continuousAt.tendsto.comp hb)
  refine ⟨sch, ?_⟩
  obtain ⟨t,_,_,_,_,_,lim,e⟩ := sch
  rw [e]
  exact hb.comp lim

variable [IsProbabilityMeasure μ]

theorem StripFunction.clocked (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    ∀ᵐ w ∂μ, let b := fun t => z + X t w
      Clocked (H ∘ b) (exitTime Ω b) ρ ((g.window r).record H X z w) := by
  obtain ⟨R,bd⟩ := (isBounded_iff_subset_closedBall z).mp g.bounded
  have hz1 := sub_ne_zero.mpr (show p ≠ z from fun e => g.leftEnd (e.symm ▸ hz))
  have hz2 := sub_ne_zero.mpr (show q ≠ z from fun e => g.rightEnd (e.symm ▸ hz))
  filter_upwards [h.paths, h.gaussian.escapes R, h.points_polar hz1, h.points_polar hz2]
    with w hw far hp hq
  let b := fun u => z + X u w
  let τ := exitTime Ω b
  have hc : ContinuousOn b (Ici 0) := continuousOn_const.add hw.1
  have esc : ∃ t, 0 ≤ t ∧ b t ∉ Ω := by
    obtain ⟨t,ht,out⟩ := far
    refine ⟨t,ht,fun h' => out.not_ge ((Complex.abs_re_le_norm _).trans ?_)⟩
    simpa [b,dist_eq_norm] using mem_closedBall.mp (bd h')
  obtain ⟨ht, fr, inner⟩ := first_exit g.opened hc (by simpa [b,hw.2] using hz) esc
  have miss (a : ℂ) (ha : ∀ t ≥ 0, X t w ≠ a-z) : b τ ≠ a := by
    intro he
    exact ha τ ht.le (by rw [← he]; unfold b; abel)
  obtain ⟨ct,wall⟩ := g.wall (b τ) fr (miss _ hp) (miss _ hq)
  have past : Ico 0 τ ∈ 𝓝[<] τ :=
    inter_mem ((le_mem_nhds ht).filter_mono nhdsWithin_le_nhds) self_mem_nhdsWithin
  have lim : Tendsto b (𝓝[<] τ) (𝓝[Ω] (b τ)) := tendsto_nhdsWithin_iff.mpr
    ⟨(hc τ ht.le).tendsto.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset past Ico_subset_Ici_self)), mem_of_superset past inner⟩
  apply (g.window r).clocked r _ g.continuous g.values z hw.1 hw.2 ht inner wall
    (ct.tendsto.comp lim)
  intro x hx v hv
  exact and_iff_right hx |>.trans (and_iff_right hv)


end
end BrownianGeometry
