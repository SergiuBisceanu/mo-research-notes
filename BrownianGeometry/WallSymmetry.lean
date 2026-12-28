import BrownianGeometry.WallBridge
import BrownianGeometry.Horizontal

/-!
Symmetries of the strip exit. At one circle stop complex conjugation
negates the uniform angle. Restart at each successive stop and take
limits. Vertical translation uses the very same Brownian path.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

open scoped ComplexConjugate

namespace PlanarMotion

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem circle_recovery {Y : W → ℂ} {s : ℂ} {R : ℝ} (hy : Measurable Y)
    (hs : ∀ᵐ w ∂μ, dist (Y w) s = R) :
    μ.map Y = (μ.map (angleAt s ∘ Y)).map
      (fun a : AddCircle (2 * π) => s + R * fourier 1 a) := by
  have ha : Measurable (angleAt s) := (AddCircle.continuous_mk' (2 * π)).measurable.comp
    (Complex.measurable_arg.comp (measurable_id.sub_const _))
  rw [Measure.map_map (continuous_const.add
    (continuous_const.mul (fourier 1).continuous)).measurable (ha.comp hy)]
  apply Measure.map_congr
  filter_upwards [hs] with w hw
  rw [dist_eq_norm] at hw
  simp only [Function.comp_apply, angleAt, fourier_one, AddCircle.toCircle_apply_mk,
    div_self (show 2 * π ≠ 0 by positivity), one_mul, Circle.coe_exp, ← hw,
    Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

variable [IsProbabilityMeasure μ]

theorem strip_conj (h : PlanarMotion F μ X) (hs : s ∈ verticalStrip) :
    (stripLaw μ X s).map conj = stripLaw μ X (conj s) := by
  let r := mesh_fits one_pos
  have hj : IdentDistrib (r.window.record conj X s) (r.window.record id X (conj s)) μ μ := by
    refine Window.same_law _ _ h Complex.continuous_conj.measurable
      (fun _ _ => r.narrow _) (fun _ _ => r.narrow _) ?_ ?_ hs
    · intro a ha
      filter_upwards [(r.first_law h ha).1] with w hw
      let z := r.window.first X a w
      have hh := Complex.abs_re_le_norm (z-a)
      rw [← dist_eq_norm,hw,Complex.sub_re] at hh
      obtain ⟨_,l,u⟩ := r.fits _ ha
      exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
    · intro a ha
      have m := Window.measurable_first h (r.narrow a)
      have m' := Window.measurable_first h (r.narrow (conj a))
      have c := Complex.continuous_conj.measurable.comp m
      obtain ⟨d,l⟩ := r.first_law h ha
      obtain ⟨d',l'⟩ := r.first_law h (s := conj a) ha
      refine ⟨c.aemeasurable,m'.aemeasurable,?_⟩
      have eq : ∀ᵐ w ∂μ, dist ((conj ∘ r.window.first X a) w) (conj a) = meshRadius 1 a := by
        filter_upwards [d] with w hw
        simpa [dist_eq_norm, ← map_sub] using hw
      rw [circle_recovery c eq,circle_recovery m' d',l']
      have ang : angleAt (conj a) ∘ conj ∘ r.window.first X a =
          Neg.neg ∘ (angleAt a ∘ r.window.first X a) := by
        funext w
        simp only [Function.comp_apply, angleAt, ← map_sub]
        exact Complex.arg_conj_coe_angle _
      have hm : Measurable (angleAt a) := (AddCircle.continuous_mk' (2 * π)).measurable.comp
        (Complex.measurable_arg.comp (measurable_id.sub_const _))
      rw [ang, ← Measure.map_map measurable_neg (hm.comp m),l,
        (Measure.measurePreserving_neg AddCircle.haarAddCircle).map_eq]
      rfl
  have eq := (hj.comp measurable_recordLimit).map_eq
  have eq₁ : recordLimit ∘ r.window.record conj X s =ᵐ[μ] conj ∘ stripExit X s := by
    filter_upwards [r.clocked h hs] with w hw
    exact recordLimit_eq ((Complex.continuous_conj.tendsto _).comp hw.2)
  have eq₂ : recordLimit ∘ r.window.record id X (conj s) =ᵐ[μ] stripExit X (conj s) := by
    filter_upwards [r.clocked h (s := conj s) hs] with w hw
    exact recordLimit_eq hw.2
  rw [Measure.map_congr eq₁, Measure.map_congr eq₂] at eq
  rw [stripLaw,Measure.map_map Complex.continuous_conj.measurable (h.stripExit_measurable _)]
  exact eq

omit [IsProbabilityMeasure μ] in
theorem strip_translate (h : PlanarMotion F μ X) (s : ℂ) (d : ℝ) :
    (stripLaw μ X s).map (fun z => z - d * Complex.I) =
      stripLaw μ X (s - d * Complex.I) := by
  rw [stripLaw,stripLaw,Measure.map_map (show Measurable (fun z : ℂ => z - d * Complex.I) from measurable_id.sub measurable_const)
    (h.stripExit_measurable _)]
  apply Measure.map_congr
  filter_upwards [h.stripExit_translate (s := s) (t := s - d * Complex.I) (by simp)] with w hw
  apply Complex.ext
  · simpa using hw.1
  · have eq := hw.2
    simp at eq
    simp
    linarith

end PlanarMotion

/-- Choose the sense of height, then place the third mark at height zero. -/
def normalize (flip : Bool) (d : ℝ) (z : ℂ) : ℂ :=
  (if flip then conj z else z) - d * Complex.I

@[simp] theorem normalize_re (b : Bool) (d : ℝ) (z : ℂ) :
    (normalize b d z).re = z.re := by cases b <;> simp [normalize]

theorem normalize_cont (b : Bool) (d : ℝ) : Continuous (normalize b d) := by
  cases b
  · exact continuous_id.sub continuous_const
  · exact Complex.continuous_conj.sub continuous_const

theorem normalize_mem (b : Bool) (d : ℝ) (hs : s ∈ verticalStrip) :
    normalize b d s ∈ verticalStrip := by simpa [verticalStrip] using hs

theorem normalize_inverse (b : Bool) (d : ℝ) (z : ℂ) :
    normalize b d (normalize b (if b then d else -d) z) = z := by
  cases b <;> apply Complex.ext <;> simp [normalize]

theorem normalize_dist (b : Bool) (d : ℝ) (s t : ℂ) :
    dist (normalize b d s) (normalize b d t) = dist s t := by
  cases b <;> simp [normalize, dist_eq_norm, ← map_sub]

theorem PlanarMotion.normalize_law [IsProbabilityMeasure μ] (h : PlanarMotion F μ X)
    (hs : s ∈ verticalStrip) (b : Bool) (d : ℝ) :
    (stripLaw μ X s).map (normalize b d) = stripLaw μ X (normalize b d s) := by
  cases b
  · exact h.strip_translate s d
  · have hm := h.strip_translate (conj s) d
    rw [← h.strip_conj hs, Measure.map_map (show Measurable (fun z : ℂ => z - d * Complex.I) from measurable_id.sub measurable_const)
      Complex.continuous_conj.measurable] at hm
    exact hm

theorem StripSupport.reorient {Ω : Set ℂ} {H : ℂ → ℂ}
    (lift : StripSupport Ω verticalStrip H) (b : Bool) (d : ℝ) :
    StripSupport Ω verticalStrip (normalize b d ∘ H) := by
  obtain ⟨W,m,P,Z,τ,hp,live,hit⟩ := lift
  refine ⟨W,m,P,(fun w => normalize b d ∘ Z w),τ,hp,?_,?_⟩
  · filter_upwards [live] with w hw
    intro t ht
    obtain ⟨y,hy,eq⟩ := hw t ht
    exact ⟨y,hy,congrArg _ eq⟩
  intro s hs ε pos
  refine (hit _ (normalize_mem b (if b then d else -d) hs) ε pos).trans_le (measure_mono ?_)
  rintro w ⟨t,ht,near⟩
  exact ⟨t,ht,by rwa [← normalize_dist b d, normalize_inverse] at near⟩

theorem normalize_diff {H : ℂ → ℂ} (b : Bool) (d : ℝ) (hs : DifferentiableAt ℂ H s) :
    DifferentiableAt ℝ (normalize b d ∘ H) s ∧
      ExitChart.QuarterTurn (fderiv ℝ (normalize b d ∘ H) s) := by
  have real := hs.restrictScalars ℝ
  have eq := (differentiableAt_complex_iff_differentiableAt_real.mp hs).2
  cases b
  · have hd : DifferentiableAt ℂ (normalize false d ∘ H) s := hs.sub_const _
    exact ⟨hd.restrictScalars ℝ, .inl (differentiableAt_complex_iff_differentiableAt_real.mp hd).2⟩
  · have hd := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp s real.hasFDerivAt).sub_const
        (d * Complex.I)
    refine ⟨hd.differentiableAt,.inr ?_⟩
    rw [show fderiv ℝ (normalize true d ∘ H) s = _ from hd.fderiv]
    simp [eq, smul_eq_mul]

end
end BrownianGeometry
