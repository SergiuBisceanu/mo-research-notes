import BrownianGeometry.ImageExit
import BrownianGeometry.WallProfile

/-! # Passage through a thin tube

An observation just before the target lies within the mesh of it. Use a
narrower tube on the strip side. On the source side the margin left over
keeps every intervening arc within the required open set.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology

namespace BrownianGeometry
noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {H : ℂ → ℂ} {p q : ℂ}

private def visit (U : Set ℂ) (s : ℂ) (δ : ℝ) : Set (ℕ → ℂ) :=
  {a | ∃ N : ℕ, dist (a N) s < δ ∧ ∀ n ≤ N, a n ∈ U}

private theorem measurable_visit {U : Set ℂ} (ho : IsOpen U) (s : ℂ) (δ : ℝ) :
    MeasurableSet (visit U s δ) := by
  have eq : visit U s δ =
      ⋃ N : ℕ, {a : ℕ → ℂ | dist (a N) s < δ} ∩ ⋂ n ≤ N, {a | a n ∈ U} := by
    ext a
    simp [visit]
  rw [eq]
  exact MeasurableSet.iUnion fun n => (measurableSet_lt
    ((measurable_pi_apply n).dist measurable_const) measurable_const).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurable_pi_apply k ho.measurableSet)

omit [IsProbabilityMeasure μ] in
theorem exists_good_witness {E : Set W} (hp : 0 < μ E) {P : W → Prop}
    (good : ∀ᵐ w ∂μ, P w) : ∃ w ∈ E, P w := by
  by_contra! h
  exact hp.ne' (measure_mono_null (fun w hw => h w hw) (ae_iff.mp good))

theorem joined_during {b : ℝ → ℂ} (hc : ContinuousOn b (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    {U : Set ℂ} (hi : MapsTo b (Icc 0 t) U) : JoinedIn U (b 0) (b t) := by
  have sub : MapsTo (fun u => t*u) unitInterval (Icc 0 t) :=
    fun u hu => ⟨mul_nonneg ht hu.1, mul_le_of_le_one_right ht hu.2⟩
  apply JoinedIn.ofLine (hc.comp (continuous_const.mul continuous_id).continuousOn
    (sub.mono_right Icc_subset_Ici_self))
  · simp
  · simp
  exact ((hi.comp sub).image_subset)

theorem StripFunction.source_paths (g : StripFunction Ω H p q)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    ∀ᵐ w ∂μ, let b := fun t => z + X t w
      let τ := exitTime Ω b
      0 < τ ∧ MapsTo b (Ico 0 τ) Ω ∧ b τ ∈ frontier Ω ∧
        b τ ≠ p ∧ b τ ≠ q ∧ domainHit Ω (z,trajectory X w) = b τ := by
  obtain ⟨R,bd⟩ := (isBounded_iff_subset_closedBall z).mp g.bounded
  have hz1 := sub_ne_zero.mpr (show p ≠ z from fun e => g.leftEnd (e.symm ▸ hz))
  have hz2 := sub_ne_zero.mpr (show q ≠ z from fun e => g.rightEnd (e.symm ▸ hz))
  filter_upwards [h.paths, h.gaussian.escapes R, h.points_polar hz1, h.points_polar hz2]
    with w hw far hp hq
  let b := fun u => z + X u w
  have esc : ∃ t, 0 ≤ t ∧ b t ∉ Ω := by
    obtain ⟨t,ht,out⟩ := far
    refine ⟨t,ht,fun h' => out.not_ge ((Complex.abs_re_le_norm _).trans ?_)⟩
    simpa [b,dist_eq_norm] using mem_closedBall.mp (bd h')
  obtain ⟨ht, fr, inner⟩ := first_exit g.opened (b := b) (continuousOn_const.add hw.1)
    (by simpa [b,hw.2] using hz) esc
  have miss (a : ℂ) (ha : ∀ t ≥ 0, X t w ≠ a-z) : b (exitTime Ω b) ≠ a := by
    intro he
    exact ha _ ht.le (by rw [← he]; unfold b; abel)
  exact ⟨ht,inner,fr,miss _ hp,miss _ hq,domainHit_eq g.opened hw.1⟩

theorem StripFunction.visit_image (g : StripFunction Ω H p q)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω)
    {U V : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (hu : U ⊆ verticalStrip)
    (start : H z ∈ U) {s : ℂ} (hs : s ∈ U) {δ : ℝ} (hp : 0 < δ)
    (margin : ∀ x ∈ U, closedBall x δ ⊆ V) :
    0 < μ {w | let b := fun t => z + X t w
          ∃ t ∈ Ico 0 (exitTime Ω b), dist (H (b t)) s < δ ∧
            MapsTo (H ∘ b) (Icc 0 t) V} := by
  have pos := half_pos hp
  let r := mesh_fits pos
  let E := visit U s δ
  have support := h.support_tube ho hc start hs pos
  have visits : 0 < μ (r.window.record id X (H z) ⁻¹' E) := by
    refine support.trans_le (measure_mono_ae ?_)
    filter_upwards [h.strip_exit_ae (g.values hz), h.stripExit_eq (H z),
      r.clocked h (g.values hz)] with w he eq path
    rintro ⟨u,hn,near,inU⟩
    let b := fun t => H z + X t w
    let τ := exitTime verticalStrip b
    have out : b τ ∉ verticalStrip := by
      have fr := he.2.1
      rw [isOpen_verticalStrip.frontier_eq,eq] at fr
      exact fr.2
    have time : u < τ := lt_of_not_ge fun le => out (hu (inU ⟨he.1.le,le⟩))
    obtain ⟨t,t0,inc,_,_,inner,lim,e⟩ := path.1
    obtain ⟨N,_,hN⟩ := sample_interval lim (N := 0) (s := u) (by rwa [t0,mem_Ico,
      and_iff_right hn])
    change r.window.record id X (H z) w ∈ E
    rw [e]
    have close : dist (b (t N)) (b u) ≤ δ / 2 := by
      rw [dist_comm]
      exact (inner N u hN).trans (min_le_left _ _)
    refine ⟨N, (dist_triangle _ (b u) _).trans_lt ?_, fun n le => inU ?_⟩
    · simpa only [add_halves] using add_lt_add_of_le_of_lt close near
    · exact ⟨t0 ▸ inc.monotone (Nat.zero_le n), (inc.monotone le).trans hN.1⟩
  rw [← (g.joint_samples r h hz).measure_mem_eq (measurable_visit ho s δ)] at visits
  refine visits.trans_le (measure_mono_ae ?_)
  filter_upwards [g.clocked r h hz] with w path
  obtain ⟨t,t0,_,times,_,inner,_,e⟩ := path
  intro hv
  change (g.window r).record H X z w ∈ E at hv
  rw [e] at hv
  obtain ⟨N,near,prior⟩ := hv
  refine ⟨t N,times N,near,inner.tube_until t0 (fun n hn => ?_) ?_⟩
  · exact (closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hp.le))).trans
      (margin _ (prior n hn.le))
  · exact margin _ (prior _ le_rfl) (mem_closedBall_self hp.le)

theorem StripFunction.support {W : Type} {m : MeasurableSpace W}
    {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ} [IsProbabilityMeasure μ]
    (g : StripFunction Ω H p q) (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    StripSupport Ω verticalStrip H := by
  refine ⟨W,m,μ,(fun w t => H (z + X t w)),
    (fun w => exitTime Ω (fun u => z + X u w)), inferInstance, ?_, ?_⟩
  · filter_upwards [g.source_paths h hz] with w hw
    exact fun _ ht => ⟨_, hw.2.1 ht, rfl⟩
  intro s hs ε pos
  have visit := g.visit_image h hz isOpen_verticalStrip convex_verticalStrip.isPreconnected
    (Subset.refl _) (g.values hz) hs pos (V := univ) (fun _ _ => subset_univ _)
  apply visit.trans_le
  apply measure_mono
  rintro w ⟨u,hu,near,_⟩
  exact ⟨u,hu,(dist_comm _ _).trans_lt near⟩

private theorem climb (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (L : ℂ →ₗ[ℝ] ℝ) (lip : ∀ a b, |L a - L b| ≤ dist a b)
    (high : ∀ x y : ℝ, ∃ s : ℂ, s.re = x ∧ L s = y) :
    VerticalSupport Ω (Complex.re ∘ H) (L ∘ H) := by
  intro z hz l r c M l0 zl zr r1 zc
  simp only [Function.comp_apply] at zl zr zc
  let δ := min (min ((H z).re - l) (r - (H z).re)) (L (H z) - c) / 2
  have pos : 0 < δ := half_pos (lt_min (lt_min (sub_pos.mpr zl)
    (sub_pos.mpr zr)) (sub_pos.mpr zc))
  have small : l + δ < (H z).re ∧ (H z).re < r - δ ∧ c + δ < L (H z) := by
    have e : δ < min (min ((H z).re - l) (r - (H z).re)) (L (H z) - c) :=
      half_lt_self (lt_min (lt_min (sub_pos.mpr zl) (sub_pos.mpr zr)) (sub_pos.mpr zc))
    simp only [lt_min_iff] at e
    exact ⟨by linarith, by linarith, by linarith⟩
  let U := (Complex.re ⁻¹' Ioo (l+δ) (r-δ)) ∩ (L ⁻¹' Ioi (c+δ))
  let V := {s : ℂ | s.re ∈ Icc l r ∧ c < L s}
  have ho : IsOpen U := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioi.preimage L.continuous_of_finiteDimensional)
  have hc : Convex ℝ U := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioi _).linear_preimage L)
  have hu : U ⊆ verticalStrip := by
    rintro a ⟨⟨a1,a2⟩,_⟩
    exact ⟨by linarith,by linarith⟩
  have start : H z ∈ U := ⟨⟨small.1,small.2.1⟩,small.2.2⟩
  obtain ⟨s,sre,sim⟩ := high (H z).re (max (L (H z)) M + δ)
  have hs : s ∈ U := by
    change s.re ∈ Ioo _ _ ∧ c+δ < L s
    rw [sre, sim]
    exact ⟨start.1,by linarith [le_max_left (L (H z)) M]⟩
  have margin : ∀ a ∈ U, closedBall a δ ⊆ V := by
    rintro a ⟨⟨a1,a2⟩,a3⟩ b hb
    have re := abs_le.mp ((Complex.abs_re_le_norm (b-a)).trans
      (by rw [← dist_eq_norm] : ‖b-a‖ ≤ dist b a))
    have hba := mem_closedBall.mp hb
    rw [Complex.sub_re] at re
    have im := abs_le.mp ((lip b a).trans (mem_closedBall.mp hb))
    change c + δ < L a at a3
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  obtain ⟨w,⟨t,ht,close,inside⟩,hw,exit⟩ := exists_good_witness
    (g.visit_image h hz ho hc.isPreconnected hu start hs pos margin)
    (h.paths.and (g.source_paths h hz))
  let b := fun u => z + X u w
  refine ⟨b t, ?_, ?_⟩
  · have key := abs_lt.mp ((lip (H (b t)) s).trans_lt close)
    change M < L (H (b t))
    linarith [le_max_right (L (H z)) M]
  · have mem : MapsTo b (Icc 0 t) {x | x ∈ Ω ∧ (H x).re ∈ Icc l r ∧ c < L (H x)} :=
      fun _ hu => ⟨exit.2.1 ⟨hu.1,hu.2.trans_lt ht.2⟩, inside hu⟩
    have path := joined_during (b := b) (continuousOn_const.add hw.1) ht.1 mem
    rw [show b 0 = z by simp [b,hw.2]] at path
    exact path

theorem StripFunction.up (g : StripFunction Ω H p q) (h : PlanarMotion F μ X) :
    VerticalSupport Ω (Complex.re ∘ H) (Complex.im ∘ H) :=
  climb g h Complex.imLm (fun x y => Complex.abs_im_le_norm (x-y))
    (fun x y => ⟨⟨x,y⟩,rfl,rfl⟩)

theorem StripFunction.down (g : StripFunction Ω H p q) (h : PlanarMotion F μ X) :
    VerticalSupport Ω (Complex.re ∘ H) (-(Complex.im ∘ H)) := by
  refine climb g h (-Complex.imLm) (fun x y => ?_) (fun x y => ⟨⟨x,-y⟩,rfl,neg_neg y⟩)
  change |(-x.im) - (-y.im)| ≤ dist x y
  rw [neg_sub_neg, dist_comm]
  exact Complex.abs_im_le_norm (y-x)


end
end BrownianGeometry
