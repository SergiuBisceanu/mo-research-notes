import MOResearchNotes.TurningGapLengths

/-! Rotational averaging separates the two gap coordinates.  The resulting
rectangular kernel is symmetric and has a closed antiderivative. -/
namespace MOResearchNotes.TurningMeanArea
open MeasureTheory Set intervalIntegral
open MOResearchNotes.CompactTurningHull MOResearchNotes.TurningGapLengths
open scoped Classical

private theorem cos_integrable {α : Type*} [MeasurableSpace α] (f : α → ℝ)
    (hf : Measurable f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun z => Real.cos (f z)) μ :=
  (integrable_const (1:ℝ)).mono' (Real.continuous_cos.measurable.comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

/-- Periodicity of the vertex set propagates to its backward angular distance. -/
theorem periodic_gap (E : AngularSet) (L : ℝ)
    (hp : ∀ x, x+L ∈ E.carrier ↔ x ∈ E.carrier) : Function.Periodic (gap E) L := by
  intro x
  have H := last_mem E x
  have G := last_mem E (x+L)
  have h₁ := before_last E ((hp _).mpr H.1) (add_le_add_right H.2 L)
  have h₂ : last E (x+L)-L ∈ E.carrier := (hp _).mp (by simpa using G.1)
  have h₃ := before_last E h₂ (show last E (x+L)-L ≤ x by have h : last E (x+L) ≤ x+L := G.2; linarith)
  unfold gap
  linarith

/-- Average over a relative rotation. The right side has independent angular
coordinates, with no regularity of the gaps beyond measurability. -/
theorem rotational_decoupling (E F : AngularSet) (L : ℝ) (hL : 0 ≤ L)
    (hF : Function.Periodic (gap F) L) :
    (∫ t in (0:ℝ)..L, ∫ x in (0:ℝ)..L, Real.cos (min (gap E x) (gap F (x-t)))) =
      ∫ x in (0:ℝ)..L, ∫ y in (0:ℝ)..L, Real.cos (min (gap E x) (gap F y)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 L)
  haveI : IsFiniteMeasure μ := by dsimp [μ];infer_instance
  have hi : Integrable (Function.uncurry (fun t x : ℝ => Real.cos (min (gap E x) (gap F (x-t))))) (μ.prod μ) :=
    cos_integrable _ (((gap_meas E).comp measurable_snd).min
      ((gap_meas F).comp (measurable_snd.sub measurable_fst))) _
  have hs := integral_integral_swap hi
  simp only [integral_of_le hL]
  change (∫ t, ∫ x, _ ∂μ ∂μ) = ∫ x, ∫ y, _ ∂μ ∂μ
  rw [hs]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  let f := fun y => Real.cos (min (gap E x) (gap F y))
  have hp : Function.Periodic f L := fun s => by dsimp [f]; rw [hF s]
  change (∫ t in Ioc 0 L, f (x-t)) = ∫ y in Ioc 0 L, f y
  rw [←integral_of_le hL,←integral_of_le hL,integral_comp_sub_left]
  simpa using hp.intervalIntegral_add_eq (x-L) 0

/-- One pair of gaps, shorter length first. -/
theorem rectangle_kernel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in (0:ℝ)..a, ∫ t in (0:ℝ)..b, Real.cos (min s t)) =
      2-2*Real.cos a+(b-a)*Real.sin a := by
  have inner (s : ℝ) (hs : s ∈ uIcc 0 a) :
      (∫ t in (0:ℝ)..b, Real.cos (min s t)) = Real.sin s+(b-s)*Real.cos s := by
    rw [uIcc_of_le ha] at hs
    have hc : Continuous (fun t : ℝ => Real.cos (min s t)) := by fun_prop
    rw [←integral_add_adjacent_intervals (b:=s) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h₁ : (∫ t in (0:ℝ)..s, Real.cos (min s t)) = ∫ t in (0:ℝ)..s, Real.cos t :=
      intervalIntegral.integral_congr (fun t ht => by rw [min_eq_right ((uIcc_of_le hs.1 ▸ ht).2)])
    have h₂ : (∫ t in s..b, Real.cos (min s t)) = ∫ _ in s..b, Real.cos s :=
      intervalIntegral.integral_congr (fun t ht => by rw [min_eq_left ((uIcc_of_le (hs.2.trans hab) ▸ ht).1)])
    rw [h₁,h₂,integral_cos,intervalIntegral.integral_const];simp
  rw [intervalIntegral.integral_congr inner]
  let f := fun x : ℝ => (b-x)*Real.sin x-2*Real.cos x
  have H (x : ℝ) : HasDerivAt f (Real.sin x+(b-x)*Real.cos x) x := by
    dsimp [f]
    convert ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_sin x)).sub
        ((Real.hasDerivAt_cos x).const_mul 2)) using 1
    simp; ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => H x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f];ring

private theorem bounded_on {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x|≤C)
    (a b : ℝ) : IntegrableOn f (Ioo a b) := by
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

/-- Push forward angular integration to one ordinary interval per gap. -/
theorem sum_gap_integrals {E : AngularSet} {ι : Type*} [Fintype ι] (G : Gaps E ι)
    (hE : volume E.carrier = 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    (∫ x in (0:ℝ)..2*Real.pi, f (gap E x)) =
      ∑ i, ∫ s in (0:ℝ)..G.right i-G.left i, f s := by
  have he : (Icc 0 (2*Real.pi) \ E.carrier) =ᵐ[volume] Icc 0 (2*Real.pi) :=
    diff_null_ae_eq_self hE
  rw [integral_of_le (by positivity),←MeasureTheory.integral_Icc_eq_integral_Ioc,
    ←setIntegral_congr_set he,←G.cover,integral_iUnion_fintype (fun _ => measurableSet_Ioo)
      G.disjoint (fun i => bounded_on (f:=fun x => f (gap E x)) (hf.comp (gap_meas E)) (fun x => hb _) _ _)]
  apply Finset.sum_congr rfl
  intro i _
  calc _ = ∫ x in Ioo (G.left i) (G.right i), f (x-G.left i) :=
            setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gap_on_interval G i hx])
       _ = ∫ x in G.left i..G.right i, f (x-G.left i) := by
            rw [integral_of_le (G.ordered i).le,integral_Ioc_eq_integral_Ioo]
       _ = _ := by rw [integral_comp_sub_right];simp

private theorem inner_data {f : ℝ → ℝ} (hf : Measurable f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun s => ∫ t, Real.cos (min s (f t)) ∂μ) ∧
    ∀ s, |∫ t, Real.cos (min s (f t)) ∂μ| ≤ μ.real univ := by
  have hm : Measurable (fun w : ℝ × ℝ => Real.cos (min w.1 (f w.2))) :=
    (measurable_fst.min (hf.comp measurable_snd)).cos
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, fun s => ?_⟩
  have H := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun t => Real.cos (min s (f t)))
    (C:=1) (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simpa [Real.norm_eq_abs, measureReal_def] using H

/-- Symmetric closed form of the pair integral. -/
noncomputable def kernel (a b : ℝ) : ℝ :=
  2-2*Real.cos (min a b)+(max a b-min a b)*Real.sin (min a b)

private theorem full_rectangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ s in (0:ℝ)..a, ∫ t in (0:ℝ)..b, Real.cos (min s t)) = kernel a b := by
  rcases le_total a b with h|h
  · simpa [kernel,min_eq_left h,max_eq_right h] using rectangle_kernel ha h
  · have H := rectangle_kernel hb h
    simp only [integral_of_le ha,integral_of_le hb] at H ⊢
    let μ : Measure ℝ := volume.restrict (Ioc 0 a)
    let ν : Measure ℝ := volume.restrict (Ioc 0 b)
    haveI : IsFiniteMeasure μ := by dsimp [μ];infer_instance
    haveI : IsFiniteMeasure ν := by dsimp [ν];infer_instance
    have hi : Integrable (Function.uncurry (fun s t : ℝ => Real.cos (min s t))) (μ.prod ν) :=
      cos_integrable _ (measurable_fst.min measurable_snd) _
    change (∫ s, ∫ t, Real.cos (min s t) ∂ν ∂μ) = _
    rw [integral_integral_swap hi]
    simpa [kernel,min_eq_right h,max_eq_left h,μ,ν,min_comm] using H

/-- Mixed gap multisets determine the complete averaged angular area integral. -/
theorem mean_from_gap_lengths {E F : AngularSet} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Gaps E ι) (H : Gaps F κ) (hE : volume E.carrier=0) (hF : volume F.carrier=0)
    (hper : Function.Periodic (gap F) (2*Real.pi)) :
    (∫ t in (0:ℝ)..2*Real.pi, ∫ x in (0:ℝ)..2*Real.pi,
         Real.cos (min (gap E x) (gap F (x-t)))) =
      ∑ i, ∑ j, kernel (G.right i-G.left i) (H.right j-H.left j) := by
  let L := 2*Real.pi
  have hL : 0 ≤ L := by dsimp [L];positivity
  let μ : Measure ℝ := volume.restrict (Ioc 0 L)
  haveI : IsFiniteMeasure μ := by dsimp [μ];infer_instance
  rw [rotational_decoupling E F L hL hper]
  have hμ := inner_data (gap_meas F) μ
  have outer := sum_gap_integrals G hE hμ.1 hμ.2
  simp only [integral_of_le hL]
  change (∫ x, ∫ t, Real.cos (min (gap E x) (gap F t)) ∂μ ∂μ) = _
  rw [←show (∫ x, ∫ t, Real.cos (min (gap E x) (gap F t)) ∂μ ∂μ) =
      ∫ x in (0:ℝ)..2*Real.pi, ∫ t, Real.cos (min (gap E x) (gap F t)) ∂μ from
      (integral_of_le hL).symm] at outer
  rw [outer]
  apply Finset.sum_congr rfl
  intro i _
  let a := G.right i-G.left i
  let b := fun j => H.right j-H.left j
  have ha : 0 ≤ a := sub_nonneg.mpr (G.ordered i).le
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr (H.ordered j).le
  have each (s : ℝ) : (∫ t, Real.cos (min s (gap F t)) ∂μ) =
        ∑ j, ∫ t in (0:ℝ)..b j, Real.cos (min s t) := by
    have h := sum_gap_integrals H hF (f:=fun t => Real.cos (min s t))
      (measurable_const.min measurable_id).cos (fun t => Real.abs_cos_le_one _)
    rwa [integral_of_le hL] at h
  simp_rw [each]
  rw [intervalIntegral.integral_finset_sum]
  · exact Finset.sum_congr rfl fun j _ => full_rectangle ha (hb j)
  · intro j _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    let ν : Measure ℝ := volume.restrict (Ioc 0 (b j))
    haveI : IsFiniteMeasure ν := by dsimp [ν];infer_instance
    have h := inner_data measurable_id ν
    simp only [integral_of_le (hb j)]
    exact (integrable_const (ν.real univ)).mono' h.1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using h.2 s)

end MOResearchNotes.TurningMeanArea
