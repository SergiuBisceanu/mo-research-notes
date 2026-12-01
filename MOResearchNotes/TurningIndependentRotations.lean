import MOResearchNotes.TurningGapTails

/-! Independent uniform rotations of a fixed angular vertex set. The product
measure gives the survival probability of the smallest backward distance, and
bounded Fubini translates it to the normalized angular area deficit. -/
noncomputable section
namespace MOResearchNotes.TurningIndependentRotations
open MeasureTheory Set intervalIntegral
open MOResearchNotes.CompactTurningHull MOResearchNotes.TurningGapLengths
open MOResearchNotes.TurningMeanArea MOResearchNotes.TurningGapTails
open scoped Classical

abbrev turn : ℝ := 2*Real.pi
private lemma turn_pos : 0<turn := by unfold turn; positivity

/-- Lebesgue measure on one turn, normalized to total mass one. -/
def uniformAngle : Measure ℝ := (ENNReal.ofReal turn)⁻¹ • volume.restrict (Ioc 0 turn)

instance : IsProbabilityMeasure uniformAngle := by
  constructor
  rw [uniformAngle,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr turn_pos) ENNReal.ofReal_ne_top

/-- Draw one rotation angle independently for each copy. -/
abbrev rotations (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi (fun _ => uniformAngle)

private lemma unif_int (f : ℝ → ℝ) :
    (∫ x, f x ∂uniformAngle) = turn⁻¹ * ∫ x in (0:ℝ)..turn, f x := by
  rw [uniformAngle,MeasureTheory.integral_smul_measure,integral_of_le turn_pos.le]
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal turn_pos.le,smul_eq_mul]

private lemma unif_tail {n : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (hp : Function.Periodic (gap E) turn) (x : ℝ) {s : ℝ} (hs : 0≤s) :
    uniformAngle.real {t | s < gap E (x-t)} = survival turn (fun i => G.right i-G.left i) s := by
  let f : ℝ → ℝ := (Ioi s).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hnorm (y : ℝ) : |f y| ≤ 1 := by by_cases h : s<y <;> simp [f,h]
  have hme : MeasurableSet {t | s < gap E (x-t)} := measurableSet_lt measurable_const
    ((gap_meas E).comp (measurable_const.sub measurable_id))
  have hfper : Function.Periodic (fun y => f (gap E y)) turn := fun y => congrArg f (hp y)
  have rotate : (∫ t in (0:ℝ)..turn, f (gap E (x-t))) = ∫ y in (0:ℝ)..turn, f (gap E y) := by
    rw [integral_comp_sub_left (fun y => f (gap E y))]
    simpa using hfper.intervalIntegral_add_eq (x-turn) 0
  have each (u : ℝ) (hu : 0≤u) : (∫ y in (0:ℝ)..u, f y)=max (u-s) 0 := by
    rw [integral_of_le hu,setIntegral_indicator measurableSet_Ioi]
    have he : Ioc 0 u ∩ Ioi s = Ioc s u := by
      ext y; simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.trans_lt h.1,h.2⟩,h.1⟩⟩
    rw [he,setIntegral_const,Real.volume_real_Ioc];simp
  rw [←integral_indicator_one (μ:=uniformAngle) hme,unif_int]
  change turn⁻¹*(∫ t in (0:ℝ)..turn, f (gap E (x-t))) = _
  rw [rotate,sum_gap_integrals G hE hf hnorm]
  simp_rw [each _ (sub_nonneg.mpr (G.ordered _).le)]
  unfold survival;ring

/-- The angular union of the independently translated lifts, for a sample of positive size. -/
def combined {k : ℕ} (E : AngularSet) (t : Fin (k+1) → ℝ) : AngularSet where
  carrier := ⋃ i, (fun x : ℝ => x-t i) ⁻¹' E.carrier
  closed := isClosed_iUnion_of_finite fun _ => E.closed.preimage (continuous_id.sub continuous_const)
  below := by
    intro x
    obtain ⟨y,hy,hy'⟩ := E.below (x-t 0)
    refine ⟨y+t 0,mem_iUnion.mpr ⟨0,?_⟩,?_⟩
    · simpa using hy
    · change y+t 0 ≤ x;change y≤x-t 0 at hy';linarith

/-- Backward distance to the finite union. -/
def nearest {k : ℕ} (E : AngularSet) (t : Fin (k+1) → ℝ) (x : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => gap E (x-t i))

theorem combined_gap {k : ℕ} (E : AngularSet) (t : Fin (k+1) → ℝ) (x : ℝ) :
    gap (combined E t) x = nearest E t x := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    have hm := last_mem E (x-t i)
    have z : last E (x-t i)+t i ∈ (combined E t).carrier :=
      mem_iUnion.mpr ⟨i,by simpa using hm.1⟩
    have h := before_last (combined E t) (x:=x) z (by have := hm.2;change last E (x-t i)≤x-t i at this;linarith)
    unfold gap;linarith
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (last_mem (combined E t) x).1
    have hl := (last_mem (combined E t) x).2
    change last (combined E t) x≤x at hl
    have B := before_last E hi (sub_le_sub_right hl (t i))
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by unfold gap;linarith)

private lemma nearest_meas {k : ℕ} (E : AngularSet) :
    Measurable (fun z : (Fin (k+1) → ℝ) × ℝ => nearest E z.1 z.2) := by
  apply measurable_of_Ioi
  intro a
  have eq : (fun z : (Fin (k+1) → ℝ) × ℝ => nearest E z.1 z.2) ⁻¹' Ioi a =
      ⋂ i, {z | a < gap E (z.2-z.1 i)} := by ext z; simp [nearest,Finset.lt_inf'_iff]
  rw [eq]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((gap_meas E).comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)))

/-- The probability of a tail event is an exact power, at every observation angle. -/
theorem minimum_tail {n k : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (hp : Function.Periodic (gap E) turn) (x : ℝ) {s : ℝ} (hs : 0≤s) :
    (rotations (k+1)).real {t | s < nearest E t x} = (survival turn (fun i => G.right i-G.left i) s)^(k+1) := by
  let S := {t : ℝ | s < gap E (x-t)}
  have he : {t : Fin (k+1) → ℝ | s < nearest E t x} = univ.pi (fun _ => S) := by
    ext t;simp [nearest,Finset.lt_inf'_iff,Set.mem_pi,S]
  rw [he,measureReal_def,rotations,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  rw [←measureReal_def,unif_tail G hE hp x hs]

private lemma bounded_gap {E : AngularSet} (per : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier)
    (x : ℝ) : gap E x ≤ turn := by
  by_contra! h
  have hlt : last E x+turn ≤ x := by unfold gap at h;linarith
  have H := before_last E ((per _).mpr (last_mem E x).1) hlt
  linarith [turn_pos]

private lemma integrable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x|≤C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x)

private lemma layer {d : ℝ} (hd : 0≤d) (hd' : d≤turn) :
    (∫ s in Ioc 0 turn, (if s<d then Real.sin s else 0)) = 1-Real.cos d := by
  change (∫ s in Ioc 0 turn, (Iio d).indicator Real.sin s) = _
  rw [setIntegral_indicator measurableSet_Iio]
  have he : Ioc 0 turn ∩ Iio d = Ioo 0 d := by
    ext x; simp only [mem_inter_iff,mem_Ioc,mem_Iio,mem_Ioo]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hd'⟩,h.2⟩⟩
  rw [he,←integral_Ioc_eq_integral_Ioo,←integral_of_le hd,integral_sin,Real.cos_zero]

/-- At each observation direction, independent uniformly rotated copies produce
exactly the same expected angular deficit. -/
theorem expected_at_angle {n k : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (per : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier) (x : ℝ) :
    (∫ t, 1-Real.cos (nearest E t x) ∂rotations (k+1)) =
      shortfall turn (fun i => G.right i-G.left i) (k+1) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 turn)
  haveI : IsFiniteMeasure ν := by dsimp [ν];infer_instance
  let f := fun (t : Fin (k+1) → ℝ) (s : ℝ) => if s<nearest E t x then Real.sin s else 0
  have hm : Measurable (fun t : Fin (k+1) → ℝ => nearest E t x) :=
    (nearest_meas (k:=k) E).comp (f:=fun t : Fin (k+1) → ℝ => (t,x)) (measurable_id.prodMk measurable_const)
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt measurable_snd (hm.comp measurable_fst)) measurable_snd.sin measurable_const
  have hint : Integrable (Function.uncurry f) ((rotations (k+1)).prod ν) :=
    integrable_bounded hf (C:=1) (fun z => by
      change |if z.2<nearest E z.1 x then Real.sin z.2 else 0| ≤ 1
      split_ifs <;> first | exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩ | norm_num)
  have piece (t : Fin (k+1) → ℝ) : 1-Real.cos (nearest E t x) = ∫ s, f t s ∂ν := by
    apply (layer _ _).symm
    · apply Finset.le_inf';intro i _; exact sub_nonneg.mpr (last_mem E _).2
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (k+1)))).trans (bounded_gap per _)
  simp_rw [piece]
  rw [integral_integral_swap hint,shortfall,integral_of_le turn_pos.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hset := measurableSet_lt (measurable_const (a:=s)) hm
  change (∫ t, {t | s < nearest E t x}.indicator (fun _ => Real.sin s) t ∂rotations (k+1)) = _
  rw [integral_indicator_const _ hset,minimum_tail G hE (periodic_gap E turn per) x hs.1.le,smul_eq_mul,mul_comm]

/-- Averaging the angular deficit of the actual finite union uses the product
law of the rotation angles, and normalized Lebesgue measure for the observation angle. -/
theorem expected_normalized_deficit {n k : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (per : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier) :
    (∫ t, ∫ x, 1-Real.cos (gap (combined E t) x) ∂uniformAngle ∂rotations (k+1)) =
      shortfall turn (fun i => G.right i-G.left i) (k+1) := by
  simp_rw [combined_gap]
  have hint : Integrable (Function.uncurry (fun (t : Fin (k+1) → ℝ) (x : ℝ) =>
      1-Real.cos (nearest E t x))) ((rotations (k+1)).prod uniformAngle) :=
    integrable_bounded (measurable_const.sub (nearest_meas E).cos) (C:=2) (fun z => by
      change |1-Real.cos (nearest E z.1 z.2)| ≤ 2
      exact abs_le.mpr ⟨by linarith [Real.cos_le_one (nearest E z.1 z.2)],
        by linarith [Real.neg_one_le_cos (nearest E z.1 z.2)]⟩)
  rw [integral_integral_swap hint]
  simp_rw [expected_at_angle G hE per]
  simp

/-- Disk area minus the mean area of the randomly rotated hull, using the
angular area convention `R²/2 * areaIntegral`. -/
theorem expected_area_deficit {n k : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (per : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier) (R : ℝ) :
    Real.pi*R^2 - (∫ t, R^2/2 * areaIntegral (combined E t) arcMeasure ∂rotations (k+1)) =
      Real.pi*R^2*shortfall turn (fun i => G.right i-G.left i) (k+1) := by
  let F (t : Fin (k+1) → ℝ) := ∫ x, Real.cos (nearest E t x) ∂uniformAngle
  have joint := (nearest_meas (k:=k) E).cos
  have intF : Integrable F (rotations (k+1)) := by
    apply integrable_bounded joint.stronglyMeasurable.integral_prod_right'.measurable (C:=1)
    intro t
    have H := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=uniformAngle)
      (f:=fun x => Real.cos (nearest E t x)) (C:=1) (Filter.Eventually.of_forall fun x =>
        by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (nearest E t x))
    simpa [F,Real.norm_eq_abs] using H
  have one (t : Fin (k+1) → ℝ) : (∫ x,1-Real.cos (nearest E t x) ∂uniformAngle) = 1-F t := by
    rw [MeasureTheory.integral_sub (integrable_const _)]; swap
    · apply integrable_bounded (C:=1) _ (fun x => Real.abs_cos_le_one (nearest E t x))
      exact joint.comp (f:=fun x : ℝ => (t,x)) (measurable_const.prodMk measurable_id)
    simp [F]
  have dis := expected_normalized_deficit (k:=k) G hE per
  simp_rw [combined_gap,one] at dis
  rw [MeasureTheory.integral_sub (integrable_const _) intF] at dis
  simp at dis
  have phys (t : Fin (k+1) → ℝ) : R^2/2 * areaIntegral (combined E t) arcMeasure =
    (Real.pi*R^2)*F t := by
    have hF : F t = turn⁻¹*areaIntegral (combined E t) arcMeasure := by
      dsimp only [F]
      rw [unif_int,areaIntegral,integral_of_le turn_pos.le]
      change _ = _ * (∫ x in Icc 0 turn, Real.cos (gap (combined E t) x))
      rw [integral_Icc_eq_integral_Ioc];simp_rw [combined_gap]
    rw [hF];unfold turn;field_simp [Real.pi_ne_zero]
  simp_rw [phys]
  rw [MeasureTheory.integral_const_mul,←dis]
  ring

/-- The gap lengths do add to the circumference in the angular-set model. -/
theorem gap_length_sum {n : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) : (∑ i : Fin n, (G.right i-G.left i)) = turn := by
  have H := sum_gap_integrals G hE (f:=fun _ => 1) measurable_const (C:=1) (fun _ => by norm_num)
  simpa [intervalIntegral.integral_const,turn] using H.symm

open Filter
open scoped Topology
/-- The expected physical area deficit, multiplied by the square of the number
of copies, converges to the spacing-independent constant of the paper. -/
theorem physical_leading_limit {n : ℕ} {E : AngularSet} (G : Gaps E (Fin n))
    (hE : volume E.carrier=0) (per : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier) (R : ℝ) :
    Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)^2 *
      (Real.pi*R^2 - ∫ t, R^2/2 * areaIntegral (combined E t) arcMeasure ∂rotations (k+1)))
      atTop (𝓝 (4*Real.pi^3*R^2/(n:ℝ)^2)) := by
  have len := gap_length_sum G hE
  have hn : 0<n := by
    by_contra! hz
    have H : n=0 := by omega
    subst n
    simp at len
  have H := leading_limit hn turn_pos (fun i => G.right i-G.left i)
    (fun i => sub_pos.mpr (G.ordered i)) len
  have hs := (H.comp (tendsto_add_atTop_nat 1)).const_mul (Real.pi*R^2)
  rw [show 4*Real.pi^3*R^2/(n:ℝ)^2 = Real.pi*R^2*(turn/n)^2 by unfold turn; ring]
  apply hs.congr
  intro k
  rw [expected_area_deficit G hE per R]
  simp only [Function.comp_apply]
  ring

/-- For two configurations of equal size, the difference of the mean physical
areas is exponentially small, uniformly with the stated shortest-gap cutoff. -/
theorem physical_exponential_comparison {n k : ℕ} {E F : AngularSet}
    (G : Gaps E (Fin n)) (H : Gaps F (Fin n)) (e : volume E.carrier=0) (f : volume F.carrier=0)
    (pe : ∀ y, y+turn ∈ E.carrier ↔ y ∈ E.carrier) (pf : ∀ y, y+turn ∈ F.carrier ↔ y ∈ F.carrier)
    (R : ℝ) {a : ℝ} (ha : 0<a) (hab : a≤turn)
    (au : ∀ i, a≤G.right i-G.left i) (av : ∀ i, a≤H.right i-H.left i) :
    |(∫ t, R^2/2 * areaIntegral (combined E t) arcMeasure ∂rotations (k+1)) -
     (∫ t, R^2/2 * areaIntegral (combined F t) arcMeasure ∂rotations (k+1))| ≤
      Real.pi*R^2*((1-n*a/turn)^(k+1)*(turn-a)) := by
  let u := fun i => G.right i-G.left i
  let v := fun i => H.right i-H.left i
  have dE := expected_area_deficit (k:=k) G e pe R
  have dF := expected_area_deficit (k:=k) H f pf R
  have eq : (∫ t, R^2/2 * areaIntegral (combined E t) arcMeasure ∂rotations (k+1)) -
      (∫ t, R^2/2 * areaIntegral (combined F t) arcMeasure ∂rotations (k+1)) =
      Real.pi*R^2*(shortfall turn v (k+1)-shortfall turn u (k+1)) := by
    dsimp [u,v];linear_combination dF - dE
  rw [eq,abs_mul,abs_of_nonneg (show 0≤Real.pi*R^2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exponential_comparison turn_pos ha hab v u (gap_length_sum H f) (gap_length_sum G e) av au _

end MOResearchNotes.TurningIndependentRotations
