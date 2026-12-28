import BrownianGeometry.SupportArc
import BrownianGeometry.ComplexRegularity
import BrownianGeometry.WallLanding

/-!
# Wall data from the Jordan presentation

The parametrization fixes a common real coordinate on the two open arcs.
Every interval in either coordinate contains a window through the boundary.
Brownian exit probabilities therefore take values strictly between zero and one.
The exterior strand estimate gives continuity up to both open arcs.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology

open scoped NNReal

namespace BrownianGeometry
namespace Jordan

variable (e : ℂ ≃ₜ ℂ) {H : ℂ → ℂ} {z : ℂ}

private theorem arc_window {a : ℝ} (ha : |a| = 1) {D : Set ℂ}
    (pt : ∀ t, point e a t ∈ D)
    (open_arc : ∀ z ∈ D, D ∈ 𝓝[frontier (region e)] z)
    (nz : ∀ z ∈ D, (e z).re ≠ 0) (l u : ℝ) (lt : l < u) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ region e ⊆ U ∧
      (∃ z ∈ U, z ∉ closure (region e)) ∧ U ∩ frontier (region e) ⊆ D ∩ position e ⁻¹' Ioo l u := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr lt
  have hn := position_continuous e (nz _ (pt t))
  have mem : position e (point e a t) ∈ Ioo l u := by rw [position_point e ha];exact ht
  have nb := inter_mem (open_arc _ (pt t))
    (mem_nhdsWithin_of_mem_nhds (hn.preimage_mem_nhds (isOpen_Ioo.mem_nhds mem)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp nb
  exact window e (point_edge e ha t) hr sub

noncomputable def leftWall (left : ∀ b ∈ leftArc e, (H b).re = 0)
    (right : ∀ b ∈ rightArc e, (H b).re = 1) :
    WallArc (region e) (leftArc e) H (e.symm (-Complex.I)) (e.symm Complex.I) 0 (position e) where
  point := point e (-1)
  continuous := point_continuous e _
  meas := position_measurable e
  onArc := point_left e
  coord := position_point e (by norm_num)
  param := fun _ hz => point_position_left e hz
  edge := fun b hb => ⟨hb.1,left b hb⟩
  side := fun b hb hp hq he => (arcs_cover e hb hp hq).resolve_right
    (fun ha => zero_ne_one (he.symm.trans (right b ha)))
  window := arc_window e (by norm_num) (point_left e) (fun _ hz => left_open e hz)
    (fun _ hz => hz.2.ne)

noncomputable def rightWall (left : ∀ b ∈ leftArc e, (H b).re = 0)
    (right : ∀ b ∈ rightArc e, (H b).re = 1) :
    WallArc (region e) (rightArc e) H (e.symm (-Complex.I)) (e.symm Complex.I) 1 (position e) where
  point := point e 1
  continuous := point_continuous e _
  meas := position_measurable e
  onArc := point_right e
  coord := position_point e (by norm_num)
  param := fun _ hz => point_position_right e hz
  edge := fun b hb => ⟨hb.1,right b hb⟩
  side := fun b hb hp hq he => (arcs_cover e hb hp hq).resolve_left
    (fun hc => one_ne_zero (he.symm.trans (left b hc)))
  window := arc_window e (by norm_num) (point_right e) (fun _ hz => right_open e hz)
    (fun _ hz => hz.2.ne')

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ]

theorem right_range (h : PlanarMotion F μ X) (hz : z ∈ region e) :
    arcProbability μ X (region e) (rightArc e) z ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp (left_open e (point_left e 0))
  exact h.jordan_arc_mem_Ioo e hz (measurable_right e)
    ⟨_,(point_right e 0).1,Metric.mem_nhdsWithin_iff.mp (right_open e (point_right e 0))⟩
    ⟨_,(point_left e 0).1,r,hr,fun _ hu hx => (sub hu).2.not_gt hx.2⟩

theorem limit_left (h : PlanarMotion F μ X) (hz : z ∈ leftArc e) :
    Tendsto (arcProbability μ X (region e) (rightArc e)) (𝓝[region e] z) (𝓝 0) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp (left_open e hz)
  exact h.arc_zero (isOpen_region e) (bounded_region e) (exterior_strand e hz.1) hr
    (fun _ hf near ha => (sub ⟨near,hf⟩).2.not_gt ha.2)

theorem limit_right (h : PlanarMotion F μ X) (hz : z ∈ rightArc e) :
    Tendsto (arcProbability μ X (region e) (rightArc e)) (𝓝[region e] z) (𝓝 1) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp (right_open e hz)
  exact h.arc_one (isOpen_region e) (bounded_region e) (exterior_strand e hz.1)
    (measurable_right e) hr (fun _ hf near => sub ⟨near,hf⟩)


/-- The extension is continuous in the relative topology of the domain
together with the two open arcs. The two endpoints are excluded. -/
theorem continuous_horizontal (h : PlanarMotion F μ X) {u : ℂ → ℝ}
    (inside : ∀ b ∈ region e, u b = arcProbability μ X (region e) (rightArc e) b)
    (left : ∀ b ∈ leftArc e, u b = 0) (right : ∀ b ∈ rightArc e, u b = 1) :
    ContinuousOn u (region e ∪ (leftArc e ∪ rightArc e)) := by
  intro b hb
  have eq : arcProbability μ X (region e) (rightArc e) =ᶠ[𝓝[region e] b] u :=
    eventually_mem_nhdsWithin.mono fun z hz => (inside z hz).symm
  rcases hb with inner | arc
  · have hc := (h.arc_smooth (isOpen_region e) (bounded_region e) (measurable_right e)).continuousOn
    exact ((hc.congr inside).continuousAt ((isOpen_region e).mem_nhds inner)).continuousWithinAt
  have sub : leftArc e ∪ rightArc e ⊆ frontier (region e) :=
    union_subset (fun _ hz => hz.1) (fun _ hz => hz.1)
  apply ContinuousWithinAt.union
  · rw [ContinuousWithinAt]
    rcases arc with l | r
    · rw [left b l]
      exact (limit_left e h l).congr' eq
    rw [right b r]
    exact (limit_right e h r).congr' eq
  rcases arc with l | r
  · apply continuousWithinAt_const.congr_of_eventuallyEq _ (left b l)
    filter_upwards [nhdsWithin_mono _ sub (left_open e l)] with z hz
    exact left _ hz
  apply continuousWithinAt_const.congr_of_eventuallyEq _ (right b r)
  filter_upwards [nhdsWithin_mono _ sub (right_open e r)] with z hz
  exact right _ hz

/-- All boundary and range conditions of the stopped-image argument. -/
theorem strip (h : PlanarMotion F μ X)
    (hm : Measurable H) (hd : ∀ z ∈ region e, DifferentiableAt ℂ H z)
    (real : ∀ z ∈ region e, (H z).re = arcProbability μ X (region e) (rightArc e) z)
    (left : ∀ b ∈ leftArc e, (H b).re = 0) (right : ∀ b ∈ rightArc e, (H b).re = 1) :
    StripFunction (region e) H (e.symm (-Complex.I)) (e.symm Complex.I) := by
  have reg := regular_from_real (isOpen_region e) hd real
    ((h.arc_smooth (isOpen_region e) (bounded_region e) (measurable_right e)).of_le (by simp))
  refine ⟨isOpen_region e,bounded_region e,hm,hd,reg,?_,?_,?_,?_⟩
  · intro z hz
    change (H z).re ∈ Ioo (0:ℝ) 1
    rw [real z hz]
    exact right_range e h hz
  · simp [region,mem_ball]
  · simp [region,mem_ball]
  intro b hb hp hq
  have arc := arcs_cover e hb hp hq
  refine ⟨((continuous_horizontal e h (u := Complex.re ∘ H) real left right) b
    (Or.inr arc)).mono subset_union_left,?_⟩
  exact arc.imp (left b) (right b)


omit [IsProbabilityMeasure μ] in
/-- The probability function already defined on the whole plane has
the required boundary values. A path started on the boundary exits at zero. -/
theorem hit_at_start (h : PlanarMotion F μ X) (hz : z ∈ frontier (region e)) :
    ∀ᵐ w ∂μ, domainHit (region e) (z,trajectory X w) = z := by
  rw [(isOpen_region e).frontier_eq] at hz
  filter_upwards [h.paths] with w hw
  let b := fun t => z + X t w
  have eq : exitTime (region e) b = 0 := by
    refine le_antisymm ?_ (exitTime_nonneg _ _)
    apply csInf_le (show BddBelow (Ici 0 ∩ b ⁻¹' (region e)ᶜ) from ⟨0,fun _ ht => ht.1⟩)
    exact ⟨Set.left_mem_Ici, by simpa [b,hw.2] using hz.2⟩
  change domainHit (region e) (z,fun t : ℝ≥0 => X t w) = z
  rw [domainHit_eq (isOpen_region e) hw.1,eq,hw.2,add_zero]

theorem left_value (h : PlanarMotion F μ X) (hz : z ∈ leftArc e) :
    arcProbability μ X (region e) (rightArc e) z = 0 := by
  rw [arcProbability,measureReal_eq_zero_iff (measure_ne_top μ _)]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hit_at_start e h hz.1] with w hw
  rw [hw]
  exact fun ha => hz.2.not_gt ha.2

theorem right_value (h : PlanarMotion F μ X) (hz : z ∈ rightArc e) :
    arcProbability μ X (region e) (rightArc e) z = 1 := by
  have eq : {w | domainHit (region e) (z,trajectory X w) ∈ rightArc e} =ᵐ[μ] univ := by
    filter_upwards [hit_at_start e h hz.1] with w hw
    exact propext (iff_of_true (show domainHit (region e) (z,trajectory X w) ∈ rightArc e
      by rw [hw];exact hz) (mem_univ w))
  exact (measureReal_congr eq).trans measureReal_univ_eq_one

theorem continuous_probability (h : PlanarMotion F μ X) :
    ContinuousOn (arcProbability μ X (region e) (rightArc e))
      (region e ∪ (leftArc e ∪ rightArc e)) :=
  continuous_horizontal e h (fun _ _ => rfl) (fun _ => left_value e h)
    (fun _ => right_value e h)

theorem probability_strip (h : PlanarMotion F μ X)
    (hm : Measurable H) (hd : ∀ z ∈ region e, DifferentiableAt ℂ H z)
    (real : ∀ z, (H z).re = arcProbability μ X (region e) (rightArc e) z) :
    StripFunction (region e) H (e.symm (-Complex.I)) (e.symm Complex.I) :=
  strip e h hm hd (fun z _ => real z) (fun b hb => (real b).trans (left_value e h hb))
    (fun b hb => (real b).trans (right_value e h hb))

end Jordan

end BrownianGeometry
