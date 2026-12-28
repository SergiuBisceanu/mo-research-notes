import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory Topology

/-!
# The crossing construction

The local inputs are the forward regression at two stops, exchangeability
and the conditional exit probability. The angular symmetry lemma supplies
exchangeability from independent symmetric increments. The global inputs
are the signed area change of variables on an edge, additivity of transverse
crossings and the decomposition of a closed walk into oriented faces.

The local and global calculations meet in `chord_height`. The final section
also gives a direct circle-mean argument on the complex unit circle.
-/

namespace BrownianGeometry

section Symmetry

variable {Ω G : Type*} [MeasurableSpace Ω] [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → G}

/-- In angular coordinates the interchange of directions sends (a,b) to
    (a+b,-b), where b is the increment. Rotation, reflection and independence
    suffice. In particular no transition density is needed. -/
theorem exchangeable_of_symmetry
    [(μ.map X).IsAddRightInvariant] [(μ.map (fun w => Y w - X w)).IsNegInvariant]
    (hx : Measurable X) (hy : Measurable Y) (hind : IndepFun X (fun w => Y w - X w) μ) :
    IdentDistrib (fun w => (X w, Y w)) (fun w => (Y w, X w)) μ μ := by
  let d := fun w => Y w - X w
  have hd : Measurable d := by simpa [d, sub_eq_add_neg] using hy.add hx.neg
  have prod : MeasurePreserving (fun w => (X w, d w)) μ ((μ.map X).prod (μ.map d)) :=
    ⟨hx.prodMk hd, (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hd.aemeasurable).mp hind⟩
  have swap : MeasurePreserving (fun w => (Y w, -d w)) μ ((μ.map X).prod (μ.map d)) := by
    have h := ((MeasurePreserving.id (μ.map X)).prod
      (Measure.measurePreserving_neg (μ.map d))).comp
        ((measurePreserving_add_prod (μ.map X) (μ.map d)).comp prod)
    simpa [Function.comp_def, Prod.map, d, add_comm] using h
  have law : IdentDistrib (fun w => (X w, d w)) (fun w => (Y w, -d w)) μ μ :=
    ⟨prod.measurable.aemeasurable, swap.measurable.aemeasurable, prod.map_eq.trans swap.map_eq.symm⟩
  simpa [Function.comp_def, d, add_comm] using
    law.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))

end Symmetry

section Circles

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [mV : MeasurableSpace V]
  {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma weighted_cond {m : MeasurableSpace Ω} {g f h : Ω → ℝ} (hm : m ≤ mΩ)
    (hf : StronglyMeasurable[m] f) (hg : Integrable g μ) (hfg : Integrable (f * g) μ)
    (he : μ[g | m] =ᵐ[μ] h) :
    (∫ w, f w * g w ∂μ) = ∫ w, f w * h w ∂μ := by
  calc
    _ = ∫ w, μ[f * g | m] w ∂μ := (integral_condExp (f := f * g) hm).symm
    _ = _ := integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hf hfg hg).trans <|
      he.mono fun w hw => by simp [hw])

abbrev pairSigma (X Y : Ω → V) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w => (X w, Y w)) (inferInstance : MeasurableSpace (V × V))

/-- The Brownian inputs at two radii. The scalar projection n is fixed throughout.
    The Markov property conditions the payoff on *both* directions. -/
structure CirclePair (μ : Measure Ω) (X Y : Ω → V) (n f : V → ℝ)
    (pay : Ω → ℝ) (s r : ℝ) : Prop where
  inner : Measurable X
  outer : Measurable Y
  exchange : IdentDistrib (fun w => (X w, Y w)) (fun w => (Y w, X w)) μ μ
  stopped : μ[n ∘ Y | MeasurableSpace.comap X mV] =ᵐ[μ] fun w => s / r * n (X w)
  markov : μ[pay | pairSigma X Y] =ᵐ[μ] f ∘ Y

/-- A projected exit moment. In the application pay is the indicator of the exit arc. -/
noncomputable def moment (μ : Measure Ω) (X : Ω → V) (n : V → ℝ) (pay : Ω → ℝ) : ℝ :=
  ∫ w, n (X w) * pay w ∂μ

variable {X Y : Ω → V} {n f : V → ℝ} {pay : Ω → ℝ} {s r : ℝ}

/-- Reverse regression, by testing the forward conditional expectation on
    inverse images of arbitrary measurable sets of directions. -/
theorem CirclePair.reverse_regression (p : CirclePair μ X Y n f pay s r)
    (hn : Measurable n) (bn : ∀ t, ‖n t‖ ≤ 1) :
    μ[n ∘ X | MeasurableSpace.comap Y mV] =ᵐ[μ] fun w => s / r * n (Y w) := by
  have int {Z : Ω → V} (hz : Measurable Z) : Integrable (n ∘ Z) μ :=
    (integrable_const (1 : ℝ)).mono' (hn.comp hz).aestronglyMeasurable
      (Eventually.of_forall fun w => bn (Z w))
  have hy : Measurable[MeasurableSpace.comap Y mV] Y := Measurable.of_comap_le le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq p.outer.comap_le (int p.inner)
    (fun _ _ _ => ((int p.outer).const_mul (s / r)).integrableOn) ?_
    (measurable_const.mul (hn.comp hy)).aestronglyMeasurable).symm
  intro S hS _
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hx : MeasurableSet[MeasurableSpace.comap X mV] (X ⁻¹' B) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
  have swap (a b : V → ℝ) (ha : Measurable a) (hb : Measurable b) :
      (∫ w in Y ⁻¹' B, a (Y w) * b (X w) ∂μ) = ∫ w in X ⁻¹' B, a (X w) * b (Y w) ∂μ := by
    rw [← integral_indicator (p.outer hB), ← integral_indicator (p.inner hB)]
    have key := (p.exchange.symm.comp
      (((ha.comp measurable_fst).mul (hb.comp measurable_snd)).indicator
        (measurable_fst hB))).integral_eq
    simpa [Function.comp_def, Set.indicator, Set.preimage] using key
  calc
    _ = ∫ w in X ⁻¹' B, s / r * n (X w) ∂μ := by
      simpa using swap (fun t => s / r * n t) (fun _ => 1)
        (measurable_const.mul hn) measurable_const
    _ = ∫ w in X ⁻¹' B, μ[n ∘ Y | MeasurableSpace.comap X mV] w ∂μ :=
      integral_congr_ae (ae_restrict_of_ae p.stopped.symm)
    _ = ∫ w in X ⁻¹' B, (n ∘ Y) w ∂μ := setIntegral_condExp p.inner.comap_le (int p.outer) hx
    _ = _ := by
      simpa using (swap (fun _ => 1) n measurable_const hn).symm

/-- The inner moment is s/r times the outer moment. Only the *forward*
    conditional regression is assumed. The reverse one follows by swapping. -/
theorem CirclePair.moment_eq (p : CirclePair μ X Y n f pay s r)
    (hn : Measurable n) (bn : ∀ t, ‖n t‖ ≤ 1) (hf : Measurable f)
    (bf : ∀ t, ‖f t‖ ≤ 1) (hp : Integrable pay μ) :
    moment μ X n pay = s / r * moment μ Y n pay := by
  have hm : pairSigma X Y ≤ mΩ := (p.inner.prodMk p.outer).comap_le
  have hpair : Measurable[pairSigma X Y] (fun w => (X w, Y w)) := Measurable.of_comap_le le_rfl
  have hy : Measurable[MeasurableSpace.comap Y mV] Y := Measurable.of_comap_le le_rfl
  have hi : Integrable (n ∘ X) μ := (integrable_const (1 : ℝ)).mono'
    (hn.comp p.inner).aestronglyMeasurable (Eventually.of_forall fun w => bn (X w))
  calc
    _ = ∫ w, n (X w) * f (Y w) ∂μ := weighted_cond hm
      (hn.comp hpair.fst).stronglyMeasurable hp
      (hp.bdd_mul (hn.comp p.inner).aestronglyMeasurable ⟨1, fun w => bn (X w)⟩) p.markov
    _ = ∫ w, f (Y w) * n (X w) ∂μ := by simp only [mul_comm]
    _ = ∫ w, f (Y w) * (s / r * n (Y w)) ∂μ := weighted_cond p.outer.comap_le
      (hf.comp hy).stronglyMeasurable hi
      (hi.bdd_mul (hf.comp p.outer).aestronglyMeasurable ⟨1, fun w => bf (Y w)⟩)
      (p.reverse_regression hn bn)
    _ = s / r * ∫ w, n (Y w) * f (Y w) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun w => by ring)
    _ = _ := congrArg (s / r * ·) (weighted_cond hm
      (hn.comp hpair.snd).stronglyMeasurable hp
      (hp.bdd_mul (hn.comp p.outer).aestronglyMeasurable ⟨1, fun w => bn (Y w)⟩) p.markov).symm

/-- Conditioning on the first hit replaces the payoff by its mean from there. -/
theorem CirclePair.outer_moment (p : CirclePair μ X Y n f pay s r)
    (hn : Measurable n) (bn : ∀ t, ‖n t‖ ≤ 1) (hf : Measurable f)
    (hp : Integrable pay μ) {ν : Measure V} (hu : IdentDistrib Y id μ ν) :
    moment μ Y n pay = ∫ v, n v * f v ∂ν := by
  have hm : pairSigma X Y ≤ mΩ := (p.inner.prodMk p.outer).comap_le
  have hpair : Measurable[pairSigma X Y] (fun w => (X w, Y w)) :=
    Measurable.of_comap_le le_rfl
  calc
    _ = ∫ w, n (Y w) * f (Y w) ∂μ := weighted_cond hm
      (hn.comp hpair.snd).stronglyMeasurable hp
      (hp.bdd_mul (hn.comp p.outer).aestronglyMeasurable ⟨1, fun w => bn (Y w)⟩) p.markov
    _ = _ := (hu.comp (hn.mul hf)).integral_eq

/-- Local data at a fixed point, for all circles up to radius R. In the plane ν is
    uniform on the circle, n is projection onto the right normal, f t v = u(z + t v). -/
structure CircleLaw (μ : Measure Ω) (ν : Measure V) (ξ : ℝ → Ω → V) (n : V → ℝ)
    (f : ℝ → V → ℝ) (pay : Ω → ℝ) (R : ℝ) : Prop where
  proj : Measurable n
  proj_bound : ∀ v, ‖n v‖ ≤ 1
  payoff : Integrable pay μ
  exit : ∀ t ∈ Ioc 0 R, Measurable (f t)
  exit_bound : ∀ t ∈ Ioc 0 R, ∀ v, ‖f t v‖ ≤ 1
  uniform : ∀ t ∈ Ioc 0 R, IdentDistrib (ξ t) id μ ν
  nested : ∀ t ∈ Ioc 0 R, ∀ a ∈ Ioc 0 t, CirclePair μ (ξ a) (ξ t) n (f t) pay a t

/-- Signed area per unit length, weighted at the endpoint of the step. -/
noncomputable def chordDensity (ν : Measure V) (n : V → ℝ) (f : ℝ → V → ℝ) (r : ℝ) :=
  4 / r ^ 2 * ∫ s in (0 : ℝ)..r, ∫ v, n v * f s v ∂ν

variable {ν : Measure V} {ξ : ℝ → Ω → V} {u : ℝ → V → ℝ} {R : ℝ}

/-- The inner angular integral depends *linearly* on the length s still to go. -/
theorem CircleLaw.angular_integral (h : CircleLaw μ ν ξ n u pay R)
    (hr : 0 < R) (hs : s ∈ Ioc 0 R) :
    (∫ v, n v * u s v ∂ν) = s / R * moment μ (ξ R) n pay := by
  have hR : R ∈ Ioc 0 R := ⟨hr, le_rfl⟩
  rw [← (h.nested s hs s ⟨hs.1, le_rfl⟩).outer_moment h.proj h.proj_bound
    (h.exit s hs) h.payoff (h.uniform s hs)]
  exact (h.nested R hR s hs).moment_eq h.proj h.proj_bound (h.exit R hR)
    (h.exit_bound R hR) h.payoff

/-- The integral over lengths produces the exact factor 4/r².
    Every admissible r gives the same answer, evaluated here on the outer circle R. -/
theorem CircleLaw.chordDensity_eq (h : CircleLaw μ ν ξ n u pay R) (hr : r ∈ Ioc 0 R) :
    chordDensity ν n u r = 2 / R * moment μ (ξ R) n pay := by
  have hr0 := hr.1
  have hR := lt_of_lt_of_le hr0 hr.2
  have key : (∫ s in (0 : ℝ)..r, ∫ v, n v * u s v ∂ν) =
      ∫ s in (0 : ℝ)..r, s * (moment μ (ξ R) n pay / R) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le hr0.le] at hs
    rw [h.angular_integral hR ⟨hs.1, hs.2.trans hr.2⟩]
    ring
  unfold chordDensity
  rw [key, intervalIntegral.integral_mul_const, integral_id]
  field_simp
  ring

theorem CircleLaw.independent (h : CircleLaw μ ν ξ n u pay R)
    (hs : s ∈ Ioc 0 R) (hr : r ∈ Ioc 0 R) :
    chordDensity ν n u s = chordDensity ν n u r :=
  (h.chordDensity_eq hs).trans (h.chordDensity_eq hr).symm

end Circles

section Conservation

variable {G V : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSpace V] {area : Measure G} [SFinite area] [area.IsAddRightInvariant]
  {ν : Measure V} [IsProbabilityMeasure ν] {D U : Set G} {u : G → ℝ} {d : V → G}

/-- A step starts at x and ends at x + d v. The sign counts outward crossings. -/
noncomputable def flux (D : Set G) (d : V → G) (p : G × V) : ℝ :=
  D.indicator (fun _ => (1 : ℝ)) p.1 -
    D.indicator (fun _ => (1 : ℝ)) (p.1 + d p.2)

/-- Outward and inward masses agree. Only translation invariance and one
    circle mean on D are used. -/
theorem flux_integral_zero (hD : MeasurableSet D) (hfin : area D ≠ ⊤)
    (hu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ 1) (hd : Measurable d)
    (mean : ∀ x ∈ D, ∫ v, u (x + d v) ∂ν = u x) :
    (∫ p, flux D d p * u (p.1 + d p.2) ∂area.prod ν) = 0 := by
  let out : G × V → ℝ := fun p => D.indicator (fun x => u (x + d p.2)) p.1
  let inn : G × V → ℝ := fun p => D.indicator u (p.1 + d p.2)
  have he : Measurable (fun p : G × V => p.1 + d p.2) :=
    measurable_fst.add (hd.comp measurable_snd)
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) area :=
    (integrable_indicator_iff hD).mpr (integrableOn_const hfin)
  have hio : Integrable out (area.prod ν) := by
    have e : out = fun p => u (p.1 + d p.2) * D.indicator (fun _ => (1 : ℝ)) p.1 := by
      funext p
      by_cases hx : p.1 ∈ D <;> simp [out, hx]
    rw [e]
    exact (hi.comp_fst ν).bdd_mul (hu.comp he).aestronglyMeasurable
      ⟨1, fun p => bu (p.1 + d p.2)⟩
  have hii : Integrable inn (area.prod ν) := by
    have hiu : Integrable (D.indicator u) area := by
      refine hi.mono' (hu.indicator hD).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D
      · simpa [hx] using bu x
      · simp [hx]
    refine (integrable_prod_iff' ((hu.indicator hD).comp he).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun v => hiu.comp_add_right (d v)), ?_⟩
    change Integrable (fun v => ∫ x, ‖D.indicator u (x + d v)‖ ∂area) ν
    simp_rw [integral_add_right_eq_self (fun x => ‖D.indicator u x‖)]
    exact integrable_const _
  have split : (fun p => flux D d p * u (p.1 + d p.2)) = fun p => out p - inn p := by
    funext p
    by_cases hx : p.1 ∈ D <;> by_cases hy : p.1 + d p.2 ∈ D <;>
      simp [flux, out, inn, hx, hy]
  rw [split, integral_sub hio hii, integral_prod _ hio, integral_prod_symm _ hii]
  have first : ∀ x, (∫ v, out (x, v) ∂ν) = D.indicator u x := by
    intro x
    by_cases hx : x ∈ D
    · simpa [out, hx] using mean x hx
    · simp [out, hx]
  have second : ∀ v, (∫ x, inn (x, v) ∂area) = ∫ x, D.indicator u x ∂area :=
    fun v => integral_add_right_eq_self (D.indicator u) (d v)
  simp_rw [first, second]
  simp

/-- The area measure is scaled so its restriction to U is the uniform law.
    F records the start and the direction, extended to unsafe starts. The
    payoff is zero when the disk does not fit. Its conditional mean is
    needed only where an endpoint lies in D. -/
theorem kept_flux_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Ω → G × V} {pay : Ω → ℝ}
    (hU : MeasurableSet U) (hD : MeasurableSet D) (hfin : area D ≠ ⊤)
    (hu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ 1) (hd : Measurable d)
    (mean : ∀ x ∈ D, ∫ v, u (x + d v) ∂ν = u x)
    (clear : ∀ x v, x ∈ D ∨ x + d v ∈ D → x ∈ U)
    (hF : Measurable F) (law : IdentDistrib F id μ ((area.restrict U).prod ν))
    (hp : Integrable pay μ)
    (keep : ∀ᵐ w ∂μ, (F w).1 ∈ D ∨ (F w).1 + d (F w).2 ∈ D →
      μ[pay | MeasurableSpace.comap F inferInstance] w = u ((F w).1 + d (F w).2)) :
    (∫ w, flux D d (F w) * pay w ∂μ) = 0 := by
  have he : Measurable (fun p : G × V => p.1 + d p.2) :=
    measurable_fst.add (hd.comp measurable_snd)
  have hb : Measurable (D.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hD
  have hm : Measurable (flux D d) := (hb.comp measurable_fst).sub (hb.comp he)
  have hself : Measurable[MeasurableSpace.comap F inferInstance] F := Measurable.of_comap_le le_rfl
  have hbound : ∀ p, ‖flux D d p‖ ≤ 1 := by
    intro p
    by_cases hx : p.1 ∈ D <;> by_cases hy : p.1 + d p.2 ∈ D <;> simp [flux, hx, hy]
  let g : G × V → ℝ := fun p => flux D d p * u (p.1 + d p.2)
  have hg : Measurable g := hm.mul (hu.comp he)
  calc
    _ = ∫ w, flux D d (F w) * μ[pay | MeasurableSpace.comap F inferInstance] w ∂μ :=
      weighted_cond hF.comap_le (hm.comp hself).stronglyMeasurable hp
        (hp.bdd_mul (hm.comp hF).aestronglyMeasurable ⟨1, fun w => hbound (F w)⟩)
        (EventuallyEq.refl _ _)
    _ = ∫ w, g (F w) ∂μ := by
      refine integral_congr_ae (keep.mono fun w hw => ?_)
      by_cases h : (F w).1 ∈ D ∨ (F w).1 + d (F w).2 ∈ D
      · simp [g, hw h]
      · simp [g, flux, not_or.mp h]
    _ = ∫ p, g p ∂(area.restrict U).prod ν := (law.comp hg).integral_eq
    _ = ∫ p, g p ∂area.prod ν := by
      rw [Measure.restrict_prod_eq_prod_univ, ← integral_indicator (hU.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      by_cases h : p.1 ∈ U
      · exact indicator_of_mem (show p ∈ U ×ˢ (univ : Set V) from ⟨h, mem_univ _⟩) g
      · have ho := not_or.mp (mt (clear p.1 p.2) h)
        simp [g, flux, h, ho.1, ho.2]
    _ = 0 := flux_integral_zero hD hfin hu bu hd mean

end Conservation

section Walks

variable {Ω G V Z : Type*} [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableSpace V] [MeasurableSpace Z]
  {area : Measure G} [SFinite area] [area.IsAddRightInvariant]
  {ν : Measure V} [IsProbabilityMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- At one admissible radius a closed walk is a finite signed sum of face
    boundaries. The decomposition concerns individual steps, before averaging.
    The area measure is scaled by the reciprocal of the area of U. -/
structure ClosedFaces (area : Measure G) (ν : Measure V) (μ : Measure Ω) (N : Ω → ℝ) where
  U : Set G
  domain : MeasurableSet U
  u : G → ℝ
  exit : Measurable u
  bounded : ∀ x, ‖u x‖ ≤ 1
  d : V → G
  step : Measurable d
  F : Ω → G × V
  startDir : Measurable F
  law : IdentDistrib F id μ ((area.restrict U).prod ν)
  pay : Ω → ℝ
  payoff : Integrable pay μ
  k : ℕ
  D : Fin k → Set G
  c : Fin k → ℝ
  face : ∀ i, MeasurableSet (D i)
  finite : ∀ i, area (D i) ≠ ⊤
  mean : ∀ i, ∀ x ∈ D i, ∫ v, u (x + d v) ∂ν = u x
  clear : ∀ i x v, x ∈ D i ∨ x + d v ∈ D i → x ∈ U
  keep : ∀ i, ∀ᵐ w ∂μ, (F w).1 ∈ D i ∨ (F w).1 + d (F w).2 ∈ D i →
    μ[pay | MeasurableSpace.comap F inferInstance] w = u ((F w).1 + d (F w).2)
  split : N =ᵐ[μ] fun w => ∑ i, c i * (flux (D i) d (F w) * pay w)

theorem ClosedFaces.mean_zero {N : Ω → ℝ} (t : ClosedFaces area ν μ N) :
    (∫ w, N w ∂μ) = 0 := by
  let g := fun i w => t.c i * (flux (t.D i) t.d (t.F w) * t.pay w)
  have hi (i) : Integrable (g i) μ := by
    have hb : Measurable ((t.D i).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator (t.face i)
    have hm : Measurable (flux (t.D i) t.d) := (hb.comp measurable_fst).sub
      (hb.comp (measurable_fst.add (t.step.comp measurable_snd)))
    have bound : ∀ p, ‖flux (t.D i) t.d p‖ ≤ 1 := by
      intro p
      by_cases hx : p.1 ∈ t.D i <;> by_cases hy : p.1 + t.d p.2 ∈ t.D i <;>
        simp [flux, hx, hy]
    exact (t.payoff.bdd_mul (hm.comp t.startDir).aestronglyMeasurable
      ⟨1, fun w => bound (t.F w)⟩).const_mul _
  calc
    _ = ∫ w, ∑ i, g i w ∂μ := integral_congr_ae t.split
    _ = ∑ i, ∫ w, g i w ∂μ := integral_finset_sum _ (fun i _ => hi i)
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold g
      rw [integral_const_mul, kept_flux_zero t.domain (t.face i) (t.finite i)
        t.exit t.bounded t.step (t.mean i) (t.clear i) t.startDir t.law t.payoff
        (t.keep i), mul_zero]

/-- The geometric change of variables on the open edges is an input. Z can
    be the disjoint union of their arclength intervals. The law of the path
    started at z may depend on z. -/
structure EdgeFormula (Ω Z : Type*) [MeasurableSpace Ω] [MeasurableSpace Z]
    (ν : Measure V) (C : ℝ → ℝ) where
  length : Measure Z
  R : ℝ
  positive : 0 < R
  n : Z → V → ℝ
  u : Z → ℝ → V → ℝ
  circles : ∀ᵐ z ∂length, ∃ (m : Measure Ω) (ξ : ℝ → Ω → V) (pay : Ω → ℝ),
    IsFiniteMeasure m ∧ CircleLaw m ν ξ (n z) (u z) pay R
  formula : ∀ᶠ r in 𝓝[>] (0 : ℝ), C r = ∫ z, chordDensity ν (n z) (u z) r ∂length

omit [IsProbabilityMeasure ν] in
theorem EdgeFormula.stable {C : ℝ → ℝ} (e : EdgeFormula Ω Z ν C) :
    ∃ c, ∀ᶠ r in 𝓝[>] (0 : ℝ), C r = c := by
  refine ⟨∫ z, chordDensity ν (e.n z) (e.u z) e.R ∂e.length, ?_⟩
  filter_upwards [e.formula, Ioc_mem_nhdsGT e.positive] with r hr hR
  rw [hr]
  refine integral_congr_ae (e.circles.mono fun z hz => ?_)
  obtain ⟨m, ξ, pay, hm, h⟩ := hz
  exact h.independent hR ⟨e.positive, le_rfl⟩

/-- Here A is ordinary unscaled area, whereas μ is the law of the trial. -/
noncomputable def normalizedCount (μ : Measure Ω) (A : ℝ) (N : ℝ → Ω → ℝ) (r : ℝ) :=
  4 * A / r ^ 2 * ∫ w, N r w ∂μ

/-- Glue the local and closed-walk calculations. The clearance bound can
    depend on the complete walk. No common radius for all paths is needed. -/
theorem chord_height {X : Type*} {P : X → X → Type*} (o : X) (path : ∀ x y, P x y)
    (join : ∀ {a b c}, P a b → P b c → P a c) (A : ℝ)
    (N : ∀ {a b}, P a b → ℝ → Ω → ℝ)
    (add : ∀ {a b c} (p : P a b) (q : P b c), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Integrable (N p r) μ ∧ Integrable (N q r) μ ∧
        N (join p q) r =ᵐ[μ] fun w => N p r w + N q r w)
    (faces : ∀ {a} (p : P a a), ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (ClosedFaces area ν μ (N p r)))
    (edges : ∀ {a b} (p : P a b), Nonempty (EdgeFormula Ω Z ν (normalizedCount μ A (N p)))) :
    ∃ v : X → ℝ, (∀ {a b} (p : P a b), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        normalizedCount μ A (N p) r = v b - v a) ∧
      ∀ v' : X → ℝ, (∀ {a b} (p : P a b), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        normalizedCount μ A (N p) r = v' b - v' a) → ∃ k, ∀ x, v' x = v x + k := by
  let C := fun {a b} (p : P a b) => normalizedCount μ A (N p)
  have cat {a b c} (p : P a b) (q : P b c) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), C (join p q) r = C p r + C q r := by
    filter_upwards [add p q] with r h
    simp only [C, normalizedCount, integral_congr_ae h.2.2, integral_add h.1 h.2.1, mul_add]
  have zero {a} (p : P a a) : ∀ᶠ r in 𝓝[>] (0 : ℝ), C p r = 0 := by
    filter_upwards [faces p] with r h
    obtain ⟨t⟩ := h
    simp only [C, normalizedCount, t.mean_zero, mul_zero]
  choose v hv using fun b => (edges (path o b)).some.stable
  have height {a b} (p : P a b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), C p r = v b - v a := by
    let q := path b o
    filter_upwards [zero (join (join (path o a) p) q), zero (join (path o b) q),
      cat (join (path o a) p) q, cat (path o a) p, cat (path o b) q, hv a, hv b]
      with r h₁ h₂ h₃ h₄ h₅ ha hb
    change C (path o a) r = v a at ha
    change C (path o b) r = v b at hb
    linarith
  refine ⟨v, @height, fun v' hv' => ⟨v' o - v o, fun x => ?_⟩⟩
  obtain ⟨r, hr, hr'⟩ := ((height (path o x)).and (hv' (path o x))).exists
  change C (path o x) r = v' x - v' o at hr'
  linarith

end Walks

section Mean

open scoped ComplexConjugate

variable [MeasurableSpace Circle] [BorelSpace Circle] (σ : Measure Circle)
  [σ.IsMulLeftInvariant]

/-- Reflection of the displacement changes the starting angle by a rotation. -/
private theorem circle_conj (u : ℂ → ℝ) (p z : ℂ) :
    (∫ t, u (p + (t : ℂ) * conj z) ∂σ) = ∫ t, u (p + (t : ℂ) * z) ∂σ := by
  by_cases hz : z = 0
  · simp [hz]
  let a := Circle.ofConjDivSelf z hz
  have ha : (a : ℂ) * z = conj z := div_mul_cancel₀ _ hz
  rw [← integral_mul_left_eq_self (μ := σ) (fun t : Circle => u (p + (t : ℂ) * z)) a]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Circle.coe_mul, mul_comm (a : ℂ), mul_assoc, ha]

/-- Dot product with the right normal to the tangent t. -/
noncomputable def normalComponent (t ξ : Circle) : ℝ := -((↑(t⁻¹ * ξ) : ℂ).im)

/-- For independent uniform directions t and ξ, the mean rise per unit
    length is zero. Set ξ = t b and pair the relative angles b and b⁻¹. -/
theorem mean_radial_rise [IsFiniteMeasure σ] [σ.IsInvInvariant]
    {u : ℂ → ℝ} (hu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ 1) (p : ℂ) (s r : ℝ) :
    (∫ t, ∫ ξ, normalComponent t ξ * u (p + s * (t : ℂ) + r * (ξ : ℂ)) ∂σ ∂σ) = 0 := by
  let z := fun b : Circle => (s : ℂ) + r * (b : ℂ)
  let g := fun t b : Circle => -(b : ℂ).im * u (p + (t : ℂ) * z b)
  have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
  have gi : Integrable (Function.uncurry g) (σ.prod σ) := by
    have hc₁ : Continuous (fun x : Circle × Circle => (x.1 : ℂ)) := hc.comp continuous_fst
    have hc₂ : Continuous (fun x : Circle × Circle => (x.2 : ℂ)) := hc.comp continuous_snd
    have hg : Measurable (Function.uncurry g) :=
      (Complex.continuous_im.comp hc₂).neg.measurable.mul
        (hu.comp (continuous_const.add
          (hc₁.mul (continuous_const.add (continuous_const.mul hc₂)))).measurable)
    refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun ⟨t, b⟩ => ?_)
    simp only [Function.uncurry, g, norm_mul, norm_neg, Real.norm_eq_abs]
    have hb : |(b : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq b.norm_coe
    exact mul_le_one₀ hb (abs_nonneg _) (bu _)
  have odd (b : Circle) : (∫ t, g t b⁻¹ ∂σ) = -(∫ t, g t b ∂σ) := by
    have hz : z b⁻¹ = conj (z b) := by
      unfold z
      rw [Circle.coe_inv_eq_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    unfold g
    rw [integral_const_mul, integral_const_mul, hz, circle_conj σ u p (z b),
      Circle.coe_inv_eq_conj, Complex.conj_im]
    ring
  calc
    _ = ∫ t, ∫ b, g t b ∂σ ∂σ := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_mul_left_eq_self (μ := σ)
        (fun ξ : Circle => normalComponent t ξ * u (p + s * (t : ℂ) + r * (ξ : ℂ))) t]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only [normalComponent, inv_mul_cancel_left, Circle.coe_mul, g, z]
      ring_nf
    _ = ∫ b, ∫ t, g t b ∂σ ∂σ := integral_integral_swap gi
    _ = 0 := by
      have h := integral_inv_eq_self (fun b => ∫ t, g t b ∂σ) σ
      simp_rw [odd, integral_neg] at h
      linarith

/-- Integrating the signed crossing densities along rays gives the circle
    mean property directly, even before identifying any derivatives. -/
theorem height_circle_mean [IsProbabilityMeasure σ] [σ.IsInvInvariant]
    {u v : ℂ → ℝ} (hu : Measurable u) (bu : ∀ x, ‖u x‖ ≤ 1) (p : ℂ)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (rays : ∀ t : Circle, v (p + R * (t : ℂ)) - v p =
      ∫ s in (0 : ℝ)..R, chordDensity σ (normalComponent t)
        (fun a ξ => u (p + s * (t : ℂ) + a * (ξ : ℂ))) r) :
    (∫ t, v (p + R * (t : ℂ)) ∂σ) = v p := by
  let L := (volume : Measure ℝ).restrict (Ioc 0 R)
  let M := (volume : Measure ℝ).restrict (Ioc 0 r)
  let f := fun (t : Circle) (s a : ℝ) (ξ : Circle) =>
    normalComponent t ξ * u (p + s * (t : ℂ) + a * (ξ : ℂ))
  let g := fun t s => ∫ a, ∫ ξ, f t s a ξ ∂σ ∂M
  have int {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsFiniteMeasure ρ]
      (t : W → Circle) (s a : W → ℝ) (ht : Measurable t) (hs : Measurable s)
      (ha : Measurable a) : Integrable (fun x => ∫ ξ, f (t x) (s x) (a x) ξ ∂σ) ρ := by
    let j := fun y : W × Circle => f (t y.1) (s y.1) (a y.1) y.2
    have hc : Continuous (fun t : Circle => (t : ℂ)) := continuous_subtype_val
    have hj : Measurable j :=
      (Complex.continuous_im.measurable.comp
        (hc.measurable.comp ((ht.comp measurable_fst).inv.mul measurable_snd))).neg.mul
        (hu.comp ((measurable_const.add
          ((Complex.continuous_ofReal.measurable.comp (hs.comp measurable_fst)).mul
            (hc.measurable.comp (ht.comp measurable_fst)))).add
              ((Complex.continuous_ofReal.measurable.comp (ha.comp measurable_fst)).mul
                (hc.measurable.comp measurable_snd))))
    have hi : Integrable j (ρ.prod σ) := by
      refine (integrable_const (1 : ℝ)).mono' hj.aestronglyMeasurable
        (Eventually.of_forall fun ⟨x, b⟩ => ?_)
      change ‖normalComponent (t x) b * u _‖ ≤ (1 : ℝ)
      rw [norm_mul, normalComponent, norm_neg, Real.norm_eq_abs]
      exact mul_le_one₀ ((Complex.abs_im_le_norm _).trans_eq ((t x)⁻¹ * b).norm_coe)
        (norm_nonneg _) (bu _)
    exact hi.integral_prod_left
  have hg : Integrable (Function.uncurry g) (σ.prod L) := by
    have hi := int (W := (Circle × ℝ) × ℝ) (ρ := (σ.prod L).prod M) (fun x => x.1.1)
      (fun x => x.1.2) (fun x => x.2) measurable_fst.fst measurable_fst.snd measurable_snd
    exact hi.integral_prod_left
  have zero (s : ℝ) : (∫ t, g t s ∂σ) = 0 := by
    have h : Integrable (Function.uncurry (fun t a => ∫ ξ, f t s a ξ ∂σ)) (σ.prod M) :=
      int (W := Circle × ℝ) (ρ := σ.prod M) (fun x => x.1) (fun _ => s) (fun x => x.2)
        measurable_fst measurable_const measurable_snd
    unfold g
    rw [integral_integral_swap h]
    simp_rw [f, mean_radial_rise σ hu bu p s, integral_zero]
  have line (t : Circle) :
      v (p + R * (t : ℂ)) = 4 / r ^ 2 * (∫ s, g t s ∂L) + v p := by
    apply sub_eq_iff_eq_add.mp
    rw [rays, intervalIntegral.integral_of_le hR]
    simp_rw [chordDensity, intervalIntegral.integral_of_le hr.le, integral_const_mul]
    rfl
  simp_rw [line]
  have hi : Integrable (fun t => ∫ s, g t s ∂L) σ := hg.integral_prod_left
  rw [integral_add (hi.const_mul _) (integrable_const (v p)),
    integral_const_mul, integral_integral_swap hg]
  simp [zero]

end Mean
end BrownianGeometry
