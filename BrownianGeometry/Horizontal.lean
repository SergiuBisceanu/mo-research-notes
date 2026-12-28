import BrownianGeometry.WallLanding

/-!
Choose a horizontal band and prescribe its exit wall. The event that the
whole record stays in a narrower band and tends to this wall has positive
probability in the strip. Its pullback gives a path in the domain, including
the last stretch before exit. A finite list of forbidden endpoints costs
no probability.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology

namespace BrownianGeometry
noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω C A : Set ℂ} {H : ℂ → ℂ} {p q : ℂ}

private def across (x y d : ℝ) : Set (ℕ → ℂ) :=
  {a | (recordLimit a).re = x ∧ ∀ n, (a n).im ∈ Ioo (y-d) (y+d)}

private theorem measurable_across (x y d : ℝ) : MeasurableSet (across x y d) := by
  have e : across x y d = {a | (recordLimit a).re = x} ∩
      ⋂ n : ℕ, {a : ℕ → ℂ | (a n).im ∈ Ioo (y-d) (y+d)} := by
    ext a
    simp [across]
  rw [e]
  exact (measurableSet_eq_fun (Complex.continuous_re.measurable.comp
    measurable_recordLimit) measurable_const).inter
    (MeasurableSet.iInter fun n =>
      (Complex.continuous_im.measurable.comp (measurable_pi_apply n)) measurableSet_Ioo)

private theorem strip_across (h : PlanarMotion F μ X) {s : ℂ} (hs : s ∈ verticalStrip)
    {x : ℝ} (hx : x = 0 ∨ x = 1) {d : ℝ} (hd : 0 < d) {ρ : ℂ → ℝ} (r : StripRadius ρ) :
    0 < μ (r.window.record id X s ⁻¹' across x s.im d) := by
  let V := (Complex.re ⁻¹' Ioo (x-1) (x+1)) ∩ (Complex.im ⁻¹' Ioo (s.im-d) (s.im+d))
  let y : ℂ := ⟨2*x-1/2, s.im⟩
  have hv : IsOpen V := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hc : Convex ℝ V := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  have hy : y ∈ V := by
    change (x-1 < 2*x-1/2 ∧ 2*x-1/2 < x+1) ∧ (s.im-d < s.im ∧ s.im < s.im+d)
    rcases hx with rfl|rfl <;> constructor <;> constructor <;> linarith
  have start : s ∈ V := by
    change (x-1 < s.re ∧ s.re < x+1) ∧ (s.im-d < s.im ∧ s.im < s.im+d)
    rcases hx with rfl|rfl <;> constructor <;> constructor <;> linarith [hs.1,hs.2]
  have support := h.support_tube hv hc.isPreconnected start hy
    (show (0:ℝ) < 1 / 4 by norm_num)
  refine support.trans_le (measure_mono_ae ?_)
  filter_upwards [h.strip_exit_ae hs, h.stripExit_eq s, h.walls_ae hs, r.clocked h hs]
    with w he eq wall clock
  rintro ⟨u,hn,near,inV⟩
  let b := fun t => s + X t w
  let τ := exitTime verticalStrip b
  have time : τ ≤ u := by
    by_contra! hlt
    have hu := he.2.2 (show u ∈ Ico 0 τ from ⟨hn,hlt⟩)
    have dist' := abs_lt.mp ((Complex.abs_re_le_norm (b u-y)).trans_lt near)
    change -((1:ℝ)/4) < (b u).re - (2*x-1/2) ∧ (b u).re - (2*x-1/2) < 1/4 at dist'
    rcases hx with rfl|rfl <;> linarith [hu.1,hu.2]
  change r.window.record id X s w ∈ across x s.im d
  constructor
  · rw [recordLimit_eq clock.2]
    have ends : stripExit X s w ∈ V := eq.symm ▸ inV ⟨he.1.le,time⟩
    have re : x-1 < (stripExit X s w).re ∧ (stripExit X s w).re < x+1 := ends.1
    rcases wall with hl|hl <;> rcases hx with rfl|rfl <;> linarith
  · obtain ⟨t,_,_,times,_,_,_,e⟩ := clock.1
    rw [e]
    exact fun n => (inV ⟨(times n).1, (times n).2.le.trans time⟩).2

theorem StripFunction.horizontal (g : StripFunction Ω H p q)
    (h : PlanarMotion F μ X) {x : ℝ} (hx : x = 0 ∨ x = 1)
    (side : ∀ a ∈ frontier Ω, a ≠ p → a ≠ q → (H a).re = x → a ∈ A) :
    HorizontalSupport Ω A (Complex.im ∘ H) := by
  intro z hz J ho hj L fin
  obtain ⟨δ,pos,sub⟩ := Metric.isOpen_iff.mp ho _ hj
  let r := mesh_fits (half_pos pos)
  have hits := strip_across h (g.values hz) hx (half_pos pos) r
  rw [← (g.joint_samples r h hz).measure_mem_eq (measurable_across _ _ _)] at hits
  have pair : ImagePair Ω H μ X z (g.landing r X z) :=
    ⟨g.measurable_landing r h z,(g.landing_law r h hz).map_eq,g.image_converges r h hz⟩
  have avoids : ∀ᵐ w ∂μ, ∀ a ∈ L, sourceEnd X Ω z w ≠ a :=
    (ae_ball_iff fin.countable).mpr fun a _ => g.source_avoids h hz a
  obtain ⟨w,hw,path,src,clock,miss,ends⟩ := exists_good_witness hits
    (h.paths.and ((g.source_paths h hz).and ((g.clocked r h hz).and
      (avoids.and (g.pair_limits h hz pair)))))
  let b := fun u => z + X u w
  let τ := exitTime Ω b
  let a := sourceEnd X Ω z w
  change (g.window r).record H X z w ∈ across x (H z).im (δ/2) at hw
  refine ⟨a,side _ ends.1 ends.2.1 ends.2.2.1 (ends.2.2.2.1.trans hw.1),
    fun ha => miss a ha rfl,?_⟩
  obtain ⟨t,t0,_,_,_,inner,lim,e⟩ := clock
  have along : MapsTo (H ∘ b) (Ico 0 τ) (Complex.im ⁻¹' J) := by
    refine inner.tube lim t0 ?_
    intro n u hu
    have band := hw.2 n
    rw [e] at band
    change (H (b (t n))).im ∈ Ioo ((H z).im-δ/2) ((H z).im+δ/2) at band
    have close := abs_le.mp ((Complex.abs_im_le_norm (u - H (b (t n)))).trans
      ((mem_closedBall.mp hu).trans (min_le_left _ _)))
    rw [Complex.sub_im] at close
    apply sub
    rw [mem_ball,Real.dist_eq,Function.comp_apply]
    exact abs_lt.mpr ⟨by linarith [band.1],by linarith [band.2]⟩
  have through : MapsTo b (Icc 0 τ) (insert a (Ω ∩ (Complex.im ∘ H) ⁻¹' J)) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | lt
    · exact .inl src.2.2.2.2.2.symm
    · exact .inr ⟨src.2.1 ⟨hu.1,lt⟩,along ⟨hu.1,lt⟩⟩
  have joined := joined_during (b := b) (continuousOn_const.add path.1) src.1.le through
  have eq : a = b τ := src.2.2.2.2.2
  rw [show b 0 = z by simp [b,path.2], ← eq] at joined
  exact joined


theorem StripFunction.bandGeometry (g : StripFunction Ω H p q)
    (h : PlanarMotion F μ X) {pos : ℂ → ℝ}
    (left : WallArc Ω C H p q 0 pos) (right : WallArc Ω A H p q 1 pos)
    (cont : ContinuousOn (Complex.re ∘ H) (Ω ∪ (C ∪ A)))
    (sep : Separates Ω C A pos) (aligned : Aligned Ω C A pos) :
    BandGeometry Ω C A (Complex.re ∘ H) (Complex.im ∘ H) pos := by
  refine ⟨fun _ hz => g.values hz,cont,fun _ hz => (left.edge _ hz).2,
    fun _ hz => (right.edge _ hz).2,Complex.continuous_im.comp_continuousOn g.continuous,
    g.horizontal h (.inl rfl) left.side,g.horizontal h (.inr rfl) right.side,
    g.up h,g.down h,sep,aligned,?_⟩
  intro a ha b hb eq
  exact (left.param _ ha).symm.trans ((congrArg left.point eq).trans (left.param _ hb))


end
end BrownianGeometry
