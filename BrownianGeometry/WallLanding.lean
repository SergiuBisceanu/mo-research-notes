import BrownianGeometry.WallRecovery
import BrownianGeometry.Passages

/-!
The exit of the image path and the original boundary point belong to
the same sample.  Restrict that sample to one wall.  Its two real
coordinates are the position on the open arc and the limiting height.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

variable {Ω C A D : Set ℂ} {H : ℂ → ℂ} {p q : ℂ} {x : ℝ} {pos : ℂ → ℝ}

/-- A parametrized open arc and its side. A window for an interval is an
open extension of the domain across a piece of just that interval. -/
structure WallArc (Ω D : Set ℂ) (H : ℂ → ℂ) (p q : ℂ) (x : ℝ) (pos : ℂ → ℝ) where
  point : ℝ → ℂ
  continuous : Continuous point
  meas : Measurable pos
  onArc : ∀ v, point v ∈ D
  coord : ∀ v, pos (point v) = v
  param : ∀ z ∈ D, point (pos z) = z
  edge : ∀ z ∈ D, z ∈ frontier Ω ∧ (H z).re = x
  side : ∀ z ∈ frontier Ω, z ≠ p → z ≠ q → (H z).re = x → z ∈ D
  window : ∀ a b : ℝ, a < b → ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ Ω ⊆ U ∧
    (∃ z ∈ U, z ∉ closure Ω) ∧ U ∩ frontier Ω ⊆ D ∩ pos ⁻¹' Ioo a b

def sourceEnd (X : ℝ → W → ℂ) (Ω : Set ℂ) (s : ℂ) (w : W) :=
  domainHit Ω (s, trajectory X w)

def onSide (Z : W → ℂ) (x : ℝ) : Set W := {w | (Z w).re = x}

theorem measurable_onSide {Z : W → ℂ} (hm : Measurable Z) (x : ℝ) :
    MeasurableSet (onSide Z x) :=
  measurableSet_eq_fun (Complex.continuous_re.measurable.comp hm) measurable_const

namespace StripFunction

variable [IsProbabilityMeasure μ] {Z : W → ℂ}

theorem source_avoids (g : StripFunction Ω H p q) (h : PlanarMotion F μ X) (hs : s ∈ Ω)
    (b : ℂ) : ∀ᵐ w ∂μ, sourceEnd X Ω s w ≠ b := by
  rcases eq_or_ne b s with rfl | ne
  · filter_upwards [g.source_paths h hs] with w hw
    have hu := hw.2.2.1
    rw [g.opened.frontier_eq] at hu
    exact fun eq => hu.2 ((hw.2.2.2.2.2.symm.trans eq).symm ▸ hs)
  filter_upwards [g.source_paths h hs, h.points_polar (sub_ne_zero.mpr ne)] with w he hp
  unfold sourceEnd
  rw [he.2.2.2.2.2]
  intro eq
  apply hp _ he.1.le
  rw [eq_sub_iff_add_eq, add_comm]
  exact eq

def ImagePair (Ω : Set ℂ) (H : ℂ → ℂ) (μ : Measure W) (X : ℝ → W → ℂ)
    (s : ℂ) (Z : W → ℂ) : Prop :=
  Measurable Z ∧ μ.map Z = stripLaw μ X (H s) ∧
  ∀ᵐ w ∂μ, let b := fun t => s + X t w
    Tendsto (H ∘ b) (𝓝[<] (exitTime Ω b)) (𝓝 (Z w))

theorem pair_limits (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (pair : ImagePair Ω H μ X s Z) :
    ∀ᵐ w ∂μ, let b := sourceEnd X Ω s w
      b ∈ frontier Ω ∧ b ≠ p ∧ b ≠ q ∧ (H b).re = (Z w).re ∧
      ∀ U : Set ℂ, b ∈ U → Landing Ω U (Complex.im ∘ H) b (Z w).im := by
  filter_upwards [h.paths, g.source_paths h hs, pair.2.2] with w hw src lim
  let γ := fun u => s + X u w
  let T := exitTime Ω γ
  have ct : ContinuousOn γ (Ici 0) := continuousOn_const.add hw.1
  obtain ⟨ht,inner,fr,hn,hn',e⟩ := src
  have lt : Tendsto γ (𝓝[<] T) (𝓝[Ω] (γ T)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((ct.continuousAt (Ici_mem_nhds ht)).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ico_mem_nhdsLT ht] with u hu
    exact inner hu
  have h₁ := (g.wall _ fr hn hn').1.tendsto.comp lt
  have h₂ := (Complex.continuous_re.tendsto _).comp lim
  have same : (H (γ T)).re = (Z w).re := tendsto_nhds_unique h₁ h₂
  dsimp only [sourceEnd]
  rw [e]
  exact ⟨fr,hn,hn',same,fun U hu => landing_at_exit (γ := γ) (T := T) ht (ct.mono Icc_subset_Ici_self)
    inner hu ((Complex.continuous_im.tendsto _).comp lim)⟩

theorem pair_height (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (pair : ImagePair Ω H μ X s Z) (hx : x = 0 ∨ x = 1) :
    FullCoordinate (μ.restrict (onSide Z x)) (Complex.im ∘ Z) := by
  have hm := Complex.continuous_im.measurable.comp pair.1
  have same (U : Set ℂ) (hu : MeasurableSet U) :
      μ (Z ⁻¹' U) = μ (stripExit X (H s) ⁻¹' U) := by
    rw [← Measure.map_apply pair.1 hu, pair.2.1, stripLaw,
      Measure.map_apply (h.stripExit_measurable _) hu]
  refine ⟨hm, fun v => ae_restrict_of_ae ?_, fun a b lt => ?_⟩
  · rw [ae_iff]
    change μ (Z ⁻¹' {z | ¬ z.im ≠ v}) = 0
    rw [same _ (by
      simp only [ne_eq, not_not]
      exact measurableSet_eq_fun Complex.continuous_im.measurable measurable_const)]
    exact ae_iff.mp (h.stripHeight_diffuse (g.values hs) v)
  · rw [Measure.restrict_apply (hm measurableSet_Ioo)]
    change 0 < μ (Z ⁻¹' ((Complex.im ⁻¹' Ioo a b) ∩ {z | z.re = x}))
    rw [same _ ((Complex.continuous_im.measurable measurableSet_Ioo).inter
      (measurableSet_eq_fun Complex.continuous_re.measurable measurable_const))]
    exact h.strip_wall_interval (g.values hs) hx lt


theorem pair_coords (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (pair : ImagePair Ω H μ X s Z) (arc : WallArc Ω D H p q x pos) :
    (∀ᵐ w ∂μ.restrict (onSide Z x),
      Landing Ω D (Complex.im ∘ H) (sourceEnd X Ω s w) (Z w).im) ∧
    FullCoordinate (μ.restrict (onSide Z x)) (pos ∘ sourceEnd X Ω s) := by
  have land : ∀ᵐ w ∂μ.restrict (onSide Z x),
      Landing Ω D (Complex.im ∘ H) (sourceEnd X Ω s w) (Z w).im := by
    apply (ae_restrict_iff' (measurable_onSide pair.1 x)).mpr
    filter_upwards [g.pair_limits h hs pair] with w hw
    exact fun hx => hw.2.2.2.2 D (arc.side _ hw.1 hw.2.1 hw.2.2.1
      (hw.2.2.2.1.trans hx))
  have hm : Measurable (pos ∘ sourceEnd X Ω s) := arc.meas.comp
    ((measurable_domainHit g.opened).comp (measurable_const.prodMk h.trajectory_measurable))
  refine ⟨land, hm, fun t => ?_, fun a b lt => ?_⟩
  · filter_upwards [land, ae_restrict_of_ae (g.source_avoids h hs (arc.point t))] with w hw hp
    intro he
    exact hp ((arc.param _ hw.1).symm.trans (congrArg arc.point he))
  · rw [Measure.restrict_apply (hm measurableSet_Ioo)]
    obtain ⟨U,opn,pc,sub,⟨t,ht,out⟩,win⟩ := arc.window a b lt
    have p₀ := h.support_arc opn pc (sub hs) ht g.opened hs out win
    have p₁ : 0 < μ (sourceEnd X Ω s ⁻¹' (D ∩ pos ⁻¹' Ioo a b)) :=
      pos_iff_ne_zero.mpr fun eq => p₀.ne' (by
        change μ.real (sourceEnd X Ω s ⁻¹' (D ∩ pos ⁻¹' Ioo a b)) = 0
        rw [measureReal_def,eq,ENNReal.toReal_zero])
    apply p₁.trans_le
    apply measure_mono_ae
    filter_upwards [g.pair_limits h hs pair] with w hw
    exact fun hp => ⟨hp.2, hw.2.2.2.1.symm.trans (arc.edge _ hp.1).2⟩

theorem pair_landing (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (pair : ImagePair Ω H μ X s Z) (hx : x = 0 ∨ x = 1)
    (arc : WallArc Ω D H p q x pos) :
    LandingLaw (μ.restrict (onSide Z x)) Ω D (Complex.im ∘ H) pos
      (sourceEnd X Ω s) (Complex.im ∘ Z) := by
  obtain ⟨land, coords⟩ := g.pair_coords h hs pair arc
  exact ⟨land,coords.diffuse,(g.pair_height h hs pair hx).diffuse⟩

theorem wall_matches (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (c : WallArc Ω C H p q 0 pos) (a : WallArc Ω A H p q 1 pos)
    (geom : BandGeometry Ω C A (Complex.re ∘ H) (Complex.im ∘ H) pos) :
    ∃ (v : ℂ → ℝ) (ψC ψA : ℝ ≃o ℝ), (v = Complex.im ∘ H ∨ v = -(Complex.im ∘ H)) ∧
      Couples Ω C v pos ψC ∧ Couples Ω A v pos ψA := by
  obtain ⟨Z,hZ⟩ : ∃ Z, ImagePair Ω H μ X s Z := g.image_exit_law h hs
  have l := g.pair_height h hs hZ (Or.inl rfl)
  have r := g.pair_height h hs hZ (Or.inr rfl)
  haveI : NeZero (μ.restrict (onSide Z 0)) := ⟨by
    intro e
    have lt := l.positive 0 1 zero_lt_one
    rw [e, Measure.coe_zero, Pi.zero_apply] at lt
    exact lt_irrefl _ lt⟩
  obtain ⟨hl,cl⟩ := g.pair_coords h hs hZ c
  obtain ⟨hr,cr⟩ := g.pair_coords h hs hZ a
  exact geom.both_walls hl hr cl l cr r

end StripFunction
end
end BrownianGeometry
