import MOResearchNotes.TurningHull

/-! # Closed sets of vertices

An angular set is represented on the real line by a closed lift. A nonempty
periodic lift meets every left half-line. The argument works with this latter
property alone. Arclength on one period gives the area functional of the
paper by the circular-segment formula. -/
namespace MOResearchNotes.CompactTurningHull
open MeasureTheory Filter Set Topology
open scoped Classical

structure AngularSet where
  carrier : Set ℝ
  closed : IsClosed carrier
  below : ∀ x : ℝ, (carrier ∩ Iic x).Nonempty

noncomputable def last (E : AngularSet) (x : ℝ) := sSup (E.carrier ∩ Iic x)
noncomputable def gap (E : AngularSet) (x : ℝ) := x-last E x

lemma last_mem (E : AngularSet) (x : ℝ) :
    last E x ∈ E.carrier ∩ Iic x :=
  (E.closed.inter isClosed_Iic).csSup_mem (E.below x)
    ⟨x, fun _ h => h.2⟩

lemma before_last (E : AngularSet) {x y : ℝ} (hy : y ∈ E.carrier) (h : y ≤ x) :
    y ≤ last E x :=
  le_csSup (show BddAbove (E.carrier ∩ Iic x) from ⟨x, fun _ v => v.2⟩) ⟨hy,h⟩

private lemma mono_last (E : AngularSet) : Monotone (last E) :=
  fun x _ h => before_last E (last_mem E x).1 ((last_mem E x).2.trans h)

lemma gap_meas (E : AngularSet) : Measurable (gap E) :=
  measurable_id.sub (mono_last E).measurable

private lemma gap_nonneg (E : AngularSet) (x : ℝ) : 0 ≤ gap E x :=
  sub_nonneg.mpr (last_mem E x).2

lemma gap_zero (E : AngularSet) (x : ℝ) : gap E x = 0 ↔ x ∈ E.carrier := by
  constructor
  · intro h
    have hh := sub_eq_zero.mp h
    exact hh ▸ (last_mem E x).1
  · intro h
    exact sub_eq_zero.mpr (le_antisymm (before_last E h le_rfl) (last_mem E x).2)

private lemma gap_slide (E : AngularSet) {x t : ℝ} (ht : 0 ≤ t) (hx : t ≤ gap E x) :
    gap E (x-t) = gap E x - t := by
  have ha := last_mem E x
  have hle : last E x ≤ x-t := by unfold gap at hx; linarith
  have eq := le_antisymm (mono_last E (show x-t ≤ x by linarith)) (before_last E ha.1 hle)
  simp only [gap, eq]
  ring

/-- Adjoin a copy rotated forward by t. -/
def turned (E : AngularSet) (t : ℝ) : AngularSet where
  carrier := E.carrier ∪ ((fun x => x-t) ⁻¹' E.carrier)
  closed := E.closed.union (E.closed.preimage (continuous_id.sub continuous_const))
  below := fun x => (E.below x).mono (by intro y hy; exact ⟨Or.inl hy.1,hy.2⟩)

theorem gap_turned (E : AngularSet) (t x : ℝ) :
    gap (turned E t) x = min (gap E x) (gap E (x-t)) := by
  have h₀ := last_mem E x
  have h₁ := last_mem E (x-t)
  have hy := last_mem (turned E t) x
  have a : last E x ≤ last (turned E t) x := before_last _ (Or.inl h₀.1) h₀.2
  have b : last E (x-t)+t ≤ last (turned E t) x := by
    apply before_last
    · exact Or.inr (by simpa using h₁.1)
    · have h : last E (x-t) ≤ x-t := h₁.2; linarith
  have c : last (turned E t) x ≤ max (last E x) (last E (x-t)+t) := by
    rcases hy.1 with h|h
    · exact (before_last _ h hy.2).trans (le_max_left _ _)
    · change last (turned E t) x-t ∈ E.carrier at h
      have hh := before_last E h (sub_le_sub_right hy.2 t)
      exact le_trans (by linarith : last (turned E t) x ≤ last E (x-t)+t) (le_max_right _ _)
  have hw := le_antisymm c (max_le a b)
  simp only [gap,hw]
  rcases le_total (last E x) (last E (x-t)+t) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith)]; ring
  · rw [max_eq_left h,min_eq_left (by linarith)]

noncomputable def areaIntegral (E : AngularSet) (μ : Measure ℝ) :=
  ∫ x, Real.cos (gap E x) ∂μ
noncomputable def variationIntegral (E : AngularSet) (μ : Measure ℝ) :=
  ∫ x, Real.sin (gap E x) ∂μ

private noncomputable def correction (E : AngularSet) (t x : ℝ) : ℝ :=
  if x ∈ E.carrier then 1-Real.cos t else 0
private noncomputable def err (E : AngularSet) (t x : ℝ) :=
  Real.cos (gap (turned E t) x) - Real.cos (gap E x-t) - correction E t x

private lemma err_zero_on_set (E : AngularSet) {x : ℝ} (hx : x ∈ E.carrier) (t : ℝ) :
    err E t x = 0 := by
  have hx' := (gap_zero E x).mpr hx
  simp [err,correction,hx,gap_turned,hx',min_eq_left (gap_nonneg E (x-t))]

private lemma err_zero_inside_gap (E : AngularSet) {x t : ℝ} (ht : 0 ≤ t)
    (hx : x ∉ E.carrier) (h : t ≤ gap E x) : err E t x = 0 := by
  have hd := gap_slide E ht h
  simp [err,correction,hx,gap_turned,hd,min_eq_right (by linarith : gap E x - t ≤ gap E x)]

private lemma err_bound (E : AngularSet) {x t : ℝ} (ht : 0 < t) (hpi : t ≤ Real.pi) :
    |err E t x| ≤ 1-Real.cos t := by
  by_cases hx : x ∈ E.carrier
  · rw [err_zero_on_set E hx,abs_zero]; linarith [Real.cos_le_one t]
  by_cases h : t ≤ gap E x
  · rw [err_zero_inside_gap E ht.le hx h,abs_zero]; linarith [Real.cos_le_one t]
  have hneg := gap_nonneg E x
  have d₁ := gap_nonneg (turned E t) x
  have d₂ : gap (turned E t) x ≤ gap E x := by rw [gap_turned]; exact min_le_left _ _
  have g₁ := Real.cos_le_cos_of_nonneg_of_le_pi d₁ hpi (by linarith : gap (turned E t) x ≤ t)
  have g₂ := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (gap E x-t)) hpi
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |gap E x-t| ≤ t)
  rw [Real.cos_abs] at g₂
  simp only [err,correction,if_neg hx,sub_zero,abs_le]
  constructor <;> linarith [Real.cos_le_one (gap (turned E t) x), Real.cos_le_one (gap E x-t)]

private lemma quotient_bound (E : AngularSet) {x t : ℝ} (ht : 0<t) (hpi : t ≤ Real.pi) :
    ‖err E t x/t^2‖ ≤ 1 := by
  have hcos := Real.cos_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at hcos
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (sq_pos_of_pos ht)]
  nlinarith [err_bound E (x := x) ht hpi, Real.sin_sq_le_sq (x := t/2),
    Real.sin_sq_add_cos_sq (t/2),sq_nonneg t]

private lemma error_meas (E : AngularSet) (t : ℝ) : Measurable (err E t) := by
  apply Measurable.sub
  · exact (Real.continuous_cos.measurable.comp (gap_meas _)).sub
        (Real.continuous_cos.measurable.comp ((gap_meas E).sub_const t))
  · exact Measurable.ite E.closed.measurableSet measurable_const measurable_const

theorem integrated_remainder (E : AngularSet) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => ∫ x, err E t x/t^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0:ℝ)) (F := fun t x => err E t x/t^2) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (Eventually.of_forall fun t => ((error_meas E t).div_const _).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with t ht htπ
      exact ae_of_all _ (fun x => quotient_bound E ht (le_of_lt htπ)))
    (integrable_const _) (ae_of_all _ (fun x => by
      by_cases hx : x ∈ E.carrier
      · simp [err_zero_on_set E hx]
      have hpos := lt_of_le_of_ne (gap_nonneg E x) (fun h => hx ((gap_zero E x).mp h.symm))
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with t ht ht'
      simp [err_zero_inside_gap E (le_of_lt ht) hx (le_of_lt ht')]))
  simpa using h

private lemma int_cos (f : ℝ → ℝ) (hf : Measurable f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.cos (f x)) μ :=
  (integrable_const (1:ℝ)).mono' (Real.continuous_cos.measurable.comp hf).aestronglyMeasurable
    (ae_of_all _ (fun x => Real.abs_cos_le_one (f x)))

lemma int_sin (f : ℝ → ℝ) (hf : Measurable f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.sin (f x)) μ :=
  (integrable_const (1:ℝ)).mono' (Real.continuous_sin.measurable.comp hf).aestronglyMeasurable
    (ae_of_all _ (fun x => Real.abs_sin_le_one (f x)))

private lemma correction_eq (E : AngularSet) (t : ℝ) :
    correction E t = E.carrier.indicator (fun _ => 1-Real.cos t) := rfl

/-- After removal of the mass carried by the set of angles itself, the
remainder is little-o of t². All measures are finite. For geometric area use
arclength on [0,2π] and multiply both sides by R²/2. -/
theorem compact_expansion (E : AngularSet) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ =>
      (areaIntegral (turned E t) μ - areaIntegral E μ * Real.cos t -
        variationIntegral E μ * Real.sin t - μ.real E.carrier * (1-Real.cos t))/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  apply (integrated_remainder E μ).congr
  intro t
  have hc := int_cos (gap E) (gap_meas E) μ
  have hs := int_sin (gap E) (gap_meas E) μ
  have hc' := int_cos (gap (turned E t)) (gap_meas _) μ
  have hcorr : Integrable (correction E t) μ := by
    rw [correction_eq]
    exact (integrable_const _).indicator E.closed.measurableSet
  have hx := (hc.mul_const (Real.cos t)).add (hs.mul_const (Real.sin t))
  rw [integral_div]
  unfold err
  simp_rw [Real.cos_sub]
  have e₁ := integral_sub (hc'.sub hx) hcorr
  have e₂ := integral_sub hc' hx
  have e₃ := integral_add (hc.mul_const (Real.cos t)) (hs.mul_const (Real.sin t))
  simp only [Pi.sub_apply,Pi.add_apply] at e₁ e₂ e₃
  rw [e₁,e₂,e₃,correction_eq,integral_indicator_const _ E.closed.measurableSet]
  simp only [integral_mul_const,areaIntegral,variationIntegral, smul_eq_mul]
  ring

/-- Countable compact vertex sets have zero arclength, and the formula
reduces to the same two terms as in the finite identity. -/
theorem null_vertex_expansion (E : AngularSet) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : μ E.carrier = 0) :
    Tendsto (fun t : ℝ =>
      (areaIntegral (turned E t) μ - areaIntegral E μ * Real.cos t -
        variationIntegral E μ * Real.sin t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  simpa [Measure.real,h] using compact_expansion E μ

end MOResearchNotes.CompactTurningHull
