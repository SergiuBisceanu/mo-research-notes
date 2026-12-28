import BrownianGeometry.Window

/-!
# The joint law of successive observations

After the first stop the point in the source is known. Conditional on it,
the remaining observations have the law of a fresh path from that point.
Induction on the number of observations therefore compares joint laws even
if the source point cannot be recovered from its image.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric Real Topology
open scoped NNReal ENNReal

namespace BrownianGeometry.Window
noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {H : ℂ → ℂ}

def first (D : Window) (X : ℝ → W → ℂ) (z : ℂ) (w : W) :=
  z + PlanarMotion.out X (D.fromPoint z) w

def record (D : Window) (H : ℂ → ℂ) (X : ℝ → W → ℂ) (z : ℂ) (w : W) :=
  D.samples H (z, trajectory X w)

theorem measurable_record (D : Window) (h : PlanarMotion F μ X) (hm : Measurable H) (z : ℂ) :
    Measurable (D.record H X z) :=
  (D.measurable_samples hm).comp (measurable_const.prodMk h.trajectory_measurable)

def cons (z : ℂ) (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => z
  | n+1 => v n

theorem measurable_cons (z : ℂ) : Measurable (cons z) := by
  apply measurable_pi_lambda
  rintro (_|n)
  · exact measurable_const
  · exact measurable_pi_apply n

variable [IsProbabilityMeasure μ]

def narrow (D : Window) (z : ℂ) :=
  ∃ R : ℝ, ∀ v ∈ D.fromPoint z, |(v - 0).re| ≤ R

omit [IsProbabilityMeasure μ] in
theorem measurable_first {D : Window} (h : PlanarMotion F μ X) {z : ℂ} (hn : D.narrow z) :
    Measurable (D.first X z) := by
  obtain ⟨_,bd⟩ := hn
  exact measurable_const.add (h.gaussian.measurable_exitPoint h.complete (D.isOpen_fromPoint z)
    h.adapted (h.paths.mono fun _ hw => hw.1) bd)

theorem restart_samples (D : Window) (h : PlanarMotion F μ X) (hm : Measurable H)
    {z : ℂ} (hn : D.narrow z) {f : (ℕ → ℂ) → ℂ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M) :
    (∫ w, f (D.record H X z w) ∂μ) =
      ∫ w, ∫ w', f (cons (H z) (D.record H X (D.first X z w) w')) ∂μ ∂μ := by
  obtain ⟨_, bd⟩ := hn
  let T (w : W) := exitTime (D.fromPoint z) (fun u => X u w)
  have st : IsStoppingTime F T := h.gaussian.stopping_exit h.complete (D.isOpen_fromPoint z)
    h.adapted (h.paths.mono fun _ hw => hw.1) bd
  have nn (w) : 0 ≤ T w := exitTime_nonneg _ _
  have past : Measurable[st.measurableSpace] (D.first X z) :=
    measurable_const.add (measurable_nonneg_stoppedValue_ae h.complete h.adapted
      (h.paths.mono fun _ hw => hw.1) st nn)
  let g (p : State) := f (cons (H z) (D.samples H p))
  have hg : Measurable g := hf.comp ((measurable_cons _).comp (D.measurable_samples hm))
  refine Eq.trans ?_ (h.restart_test st nn past hg (M := M) (fun _ => hb _))
  apply integral_congr_ae
  filter_upwards [h.paths] with w hw
  change f (D.samples H (z, trajectory X w)) =
    f (cons (H z) (D.samples H (D.first X z w, restart X T w)))
  have eq : D.advance (z, trajectory X w) = (D.first X z w, restart X T w) :=
    D.advance_eq z hw.1
  rw [← eq]
  apply congrArg f
  funext n
  cases n with
  | zero => rfl
  | succ n => rfl

/-- Test on any finite prefix. The starting points on the right are images
of the full source state on the left. -/
theorem prefix_law (D E : Window) (h : PlanarMotion F μ X) (hm : Measurable H)
    {Ω : Set ℂ} (narrowD : ∀ z ∈ Ω, D.narrow z)
    (narrowE : ∀ z ∈ Ω, E.narrow (H z))
    (inside : ∀ z ∈ Ω, ∀ᵐ w ∂μ, D.first X z w ∈ Ω)
    (step : ∀ z ∈ Ω, IdentDistrib (H ∘ D.first X z) (E.first X (H z)) μ μ)
    (n : ℕ) {z : ℂ} (hz : z ∈ Ω) {f : (ℕ → ℂ) → ℂ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ a, ‖f a‖ ≤ M)
    (dep : ∀ a b, (∀ i ≤ n, a i = b i) → f a = f b) :
    (∫ w, f (D.record H X z w) ∂μ) = ∫ w, f (E.record id X (H z) w) ∂μ := by
  induction n generalizing f z with
  | zero =>
    apply integral_congr_ae
    filter_upwards with w
    exact dep _ _ fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; rfl
  | succ n ih =>
    rw [D.restart_samples h hm (narrowD z hz) hf hb,
        E.restart_samples h measurable_id (narrowE z hz) hf hb]
    let g := f ∘ cons (H z)
    have hg : Measurable g := hf.comp (measurable_cons _)
    have gb (a) : ‖g a‖ ≤ M := hb _
    have gd (a b) (he : ∀ i ≤ n, a i = b i) : g a = g b := by
      apply dep
      rintro (_|i) hi
      · rfl
      · exact he _ (Nat.le_of_succ_le_succ hi)
    have hg' : Measurable (fun p : ℂ × W => g (E.record id X p.1 p.2)) :=
      hg.comp ((E.measurable_samples measurable_id).comp
        (measurable_fst.prodMk (h.trajectory_measurable.comp measurable_snd)))
    have eq := ((step z hz).comp
      (hg'.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable).integral_eq
    refine Eq.trans (integral_congr_ae ?_) eq
    filter_upwards [inside z hz] with w hw
    exact ih hw hg gb gd

theorem same_law (D E : Window) (h : PlanarMotion F μ X) (hm : Measurable H)
    {Ω : Set ℂ} (narrowD : ∀ z ∈ Ω, D.narrow z)
    (narrowE : ∀ z ∈ Ω, E.narrow (H z))
    (inside : ∀ z ∈ Ω, ∀ᵐ w ∂μ, D.first X z w ∈ Ω)
    (step : ∀ z ∈ Ω, IdentDistrib (H ∘ D.first X z) (E.first X (H z)) μ μ)
    {z : ℂ} (hz : z ∈ Ω) :
    IdentDistrib (D.record H X z) (E.record id X (H z)) μ μ := by
  have hd := D.measurable_record h hm z
  have he := E.measurable_record h measurable_id (H z)
  refine ⟨hd.aemeasurable, he.aemeasurable, ?_⟩
  apply (map_eq_iff_forall_finset_map_restrict_eq (𝓧 := fun _ : ℕ => ℂ)
    (X := fun n w => D.record H X z w n) (Y := fun n w => E.record id X (H z) w n)
    hd.aemeasurable he.aemeasurable).mpr
  intro I
  ext A ha
  have hi := I.measurable_restrict (X := fun _ => ℂ)
  change μ.map (I.restrict ∘ D.record H X z) A = μ.map (I.restrict ∘ E.record id X (H z)) A
  rw [Measure.map_apply (hi.comp hd) ha, Measure.map_apply (hi.comp he) ha]
  let B : Set (ℕ → ℂ) := I.restrict ⁻¹' A
  have bm : MeasurableSet B := hi ha
  let f := B.indicator (fun _ => (1 : ℂ))
  have bf (a) : ‖f a‖ ≤ 1 := by by_cases h' : a ∈ B <;> simp [f,h']
  have dep (a b) (hh : ∀ i ≤ I.sup id, a i = b i) : f a = f b := by
    have eq : I.restrict a = I.restrict b := by
      funext i
      exact hh i (Finset.le_sup (f := id) i.property)
    by_cases hs : I.restrict a ∈ A
    · have ht : I.restrict b ∈ A := eq ▸ hs
      rw [show f a = 1 from indicator_of_mem (show a ∈ B from hs) _,
          show f b = 1 from indicator_of_mem (show b ∈ B from ht) _]
    · have ht : I.restrict b ∉ A := eq ▸ hs
      rw [show f a = 0 from indicator_of_notMem (show a ∉ B from hs) _,
          show f b = 0 from indicator_of_notMem (show b ∉ B from ht) _]
  have key := D.prefix_law E h hm narrowD narrowE inside step _ hz
    (measurable_const.indicator bm) bf dep
  have eval (Y : W → ℕ → ℂ) (hy : Measurable Y) :
      (∫ w, f (Y w) ∂μ) = (μ.real (Y ⁻¹' B) : ℂ) := by
    have eq : (fun w => f (Y w)) = (Y ⁻¹' B).indicator (fun _ => (1 : ℂ)) := by
      funext w
      by_cases hh : Y w ∈ B <;> simp [f, hh]
    rw [eq, integral_indicator_const _ (hy bm)]
    simp
  change (∫ w, f (D.record H X z w) ∂μ) = ∫ w, f (E.record id X (H z) w) ∂μ at key
  rw [eval _ hd, eval _ he] at key
  exact (ENNReal.toReal_eq_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
    (Complex.ofReal_injective key)

end
end BrownianGeometry.Window
