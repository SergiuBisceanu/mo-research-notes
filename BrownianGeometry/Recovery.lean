import BrownianGeometry.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-!
# Recovering the starting point from the exit law

The measure ν s on the plane is the law of the strip exit carried back
to the original boundary. The law at H y must agree with the domain exit
law μ y. A bounded stopped martingale recovers the start. We assume
boundary concentration and regularity of both moments. No prior inverse
of H is required.
-/

namespace BrownianGeometry

noncomputable section

/-- Exit points converge in probability to the approaching boundary point. -/
def Concentrates (μ : ℂ → Measure ℂ) (Ω : Set ℂ) (b : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun y ↦ (μ y).real {z | δ ≤ dist z b}) (𝓝[Ω] b) (𝓝 0)

/-- On the small ball use continuity. On its complement the error is bounded
by a constant times the probability of leaving the ball. Only continuity
on the support is needed for a boundary payoff. -/
theorem Concentrates.expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : ℂ → Measure ℂ} {Ω B : Set ℂ} {b : ℂ}
    (h : Concentrates μ Ω b) (prob : ∀ y ∈ Ω, IsProbabilityMeasure (μ y))
    {f : ℂ → E} (cont : ContinuousWithinAt f B b)
    (meas : ∀ y ∈ Ω, AEStronglyMeasurable f (μ y))
    {M : ℝ} (bd : ∀ y ∈ Ω, ∀ᵐ z ∂μ y, z ∈ B ∧ ‖f z‖ ≤ M) :
    Tendsto (fun y ↦ ∫ z, f z ∂μ y) (𝓝[Ω] b) (𝓝 (f b)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have half := half_pos hε
  obtain ⟨δ, pos, near⟩ := Metric.continuousWithinAt_iff.mp cont (ε / 2) half
  let far := {z : ℂ | δ ≤ dist z b}
  let C := M + ‖f b‖
  have small : Tendsto (fun y ↦ (μ y).real far * C) (𝓝[Ω] b) (𝓝 0) := by
    simpa only [zero_mul] using (h δ pos).mul_const C
  have mf : MeasurableSet far := measurableSet_le measurable_const (measurable_id.dist
    measurable_const)
  filter_upwards [self_mem_nhdsWithin, small.eventually (gt_mem_nhds half)] with y hy tail
  letI := prob y hy
  have int : Integrable f (μ y) :=
    (integrable_const M).mono' (meas y hy) ((bd y hy).mono fun _ hz ↦ hz.2)
  have bound : ∀ᵐ z ∂μ y, ‖f z - f b‖ ≤ ε / 2 + far.indicator (fun _ ↦ C) z := by
    filter_upwards [bd y hy] with z hz
    by_cases hz' : z ∈ far
    · rw [indicator_of_mem hz']
      exact (norm_sub_le _ _).trans ((add_le_add_right hz.2 _).trans
        (le_add_of_nonneg_left half.le))
    · rw [indicator_of_notMem hz', add_zero, ← dist_eq_norm]
      exact (near hz.1 (lt_of_not_ge hz')).le
  rw [dist_eq_norm]
  calc
    _ = ‖∫ z, f z - f b ∂μ y‖ := by rw [integral_sub int (integrable_const _)]; simp
    _ ≤ ∫ z, ‖f z - f b‖ ∂μ y := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ε / 2 + far.indicator (fun _ ↦ C) z ∂μ y :=
      integral_mono_ae (int.sub (integrable_const _)).norm
        ((integrable_const _).add ((integrable_const _).indicator mf)) bound
    _ = ε / 2 + (μ y).real far * C := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator mf),
        integral_indicator_const C mf]
      simp
    _ < ε := by linarith

/-- Mean, second moment and mean square distance from the mean. -/
def exitMean (ν : Measure ℂ) : ℂ := ∫ z, z ∂ν

def exitSecond (ν : Measure ℂ) : ℝ := ∫ z, ‖z‖ ^ 2 ∂ν

def exitSpread (ν : Measure ℂ) : ℝ := ∫ z, ‖exitMean ν - z‖ ^ 2 ∂ν

section Moments

variable {ν : Measure ℂ} [IsProbabilityMeasure ν] {M : ℝ}

private theorem first_integrable (bd : ∀ᵐ z ∂ν, ‖z‖ ≤ M) :
    Integrable (fun z ↦ z) ν :=
  (integrable_const M).mono' measurable_id.aestronglyMeasurable bd

omit [IsProbabilityMeasure ν] in
private theorem second_bound (bd : ∀ᵐ z ∂ν, ‖z‖ ≤ M) :
    ∀ᵐ z ∂ν, ‖‖z‖ ^ 2‖ ≤ M ^ 2 := by
  filter_upwards [bd] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hz _

theorem exitSpread_eq (bd : ∀ᵐ z ∂ν, ‖z‖ ≤ M) :
    exitSpread ν = exitSecond ν - ‖exitMean ν‖ ^ 2 := by
  have i₁ := first_integrable bd
  have i₂ : Integrable (fun z ↦ ‖z‖ ^ 2) ν := (integrable_const _).mono'
    (measurable_id.norm.pow_const _).aestronglyMeasurable (second_bound bd)
  have ip := (i₁.const_inner (𝕜 := ℝ) (exitMean ν)).const_mul 2
  have ic : Integrable (fun z ↦ ‖exitMean ν‖ ^ 2 - 2 * ⟪exitMean ν, z⟫) ν :=
    (integrable_const _).sub ip
  unfold exitSpread
  simp_rw [norm_sub_sq_real]
  rw [integral_add ic i₂, integral_sub (integrable_const _) ip,
    integral_const_mul, integral_inner i₁]
  change (∫ _ : ℂ, ‖exitMean ν‖ ^ 2 ∂ν) - 2 * ⟪exitMean ν, exitMean ν⟫ + exitSecond ν = _
  rw [real_inner_self_eq_norm_sq]
  simp
  ring

theorem exitSpread_pos [NoAtoms ν] (bd : ∀ᵐ z ∂ν, ‖z‖ ≤ M) : 0 < exitSpread ν := by
  have int : Integrable (fun z ↦ ‖exitMean ν - z‖ ^ 2) ν := by
    refine (integrable_const ((‖exitMean ν‖ + M) ^ 2)).mono'
      ((measurable_const.sub measurable_id).norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [bd] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by gcongr)) _
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦
    sq_nonneg ‖exitMean ν - z‖) int).mpr
  have eq : Function.support (fun z ↦ ‖exitMean ν - z‖ ^ 2) = {exitMean ν}ᶜ := by
    ext z
    simp [Function.support, sub_eq_zero, eq_comm]
  rw [eq, measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

end Moments

/-- For pathwise exit at finite time the samples can be taken at n ∧ τ.
Only the stopped martingale property, a common bound and convergence are
needed. The law of the limit is μ. -/
def BoundedStoppedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (y : E) : Prop :=
  ∃ (W : Type) (m : MeasurableSpace W) (P : Measure W) (ℱ : Filtration ℕ m)
    (Y : ℕ → W → E) (X : W → E) (R : ℝ),
    IsProbabilityMeasure P ∧ Martingale Y ℱ P ∧
    (∀ᵐ w ∂P, Y 0 w = y) ∧ (∀ n, ∀ᵐ w ∂P, ‖Y n w‖ ≤ R) ∧
    (∀ᵐ w ∂P, Tendsto (fun n ↦ Y n w) atTop (𝓝 (X w))) ∧
    Measurable X ∧ P.map X = μ

theorem BoundedStoppedLaw.mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} {y : E} (law : BoundedStoppedLaw μ y) : (∫ z, z ∂μ) = y := by
  obtain ⟨W, m, P, ℱ, Y, X, R, prob, mg, start, bound, lim, meas, rfl⟩ := law
  have fixed (n : ℕ) : (∫ w, Y n w ∂P) = y := by
    have eq := mg.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae (g := fun _ ↦ y) start] at eq
    simpa using eq.symm
  have conv := tendsto_integral_of_dominated_convergence (μ := P) (F := Y) (f := X)
    (fun _ ↦ R) (fun n ↦ (mg.integrable n).aestronglyMeasurable)
    (integrable_const R) bound lim
  simp_rw [fixed] at conv
  rw [integral_map (f := fun z ↦ z) meas.aemeasurable measurable_id.aestronglyMeasurable]
  exact tendsto_nhds_unique conv tendsto_const_nhds

/-- The stopped horizontal coordinate converges to the indicator of the
right wall. Its expectation is the initial horizontal coordinate. -/
theorem right_probability {μ : Measure ℂ} {C : Set ℂ} {u : ℝ} (hc : MeasurableSet C)
    (law : BoundedStoppedLaw (μ.map (C.indicator (fun _ ↦ (1 : ℝ)))) u) :
    μ.real C = u := by
  have eq := law.mean
  rw [integral_map (f := fun z ↦ z) (measurable_const.indicator hc).aemeasurable
    measurable_id.aestronglyMeasurable, integral_indicator_const _ hc] at eq
  simpa using eq

/-- One lifted strip motion suffices. Before exit the sample path almost surely
takes values in the image. Each open ball centred in the strip is reached
before exit with positive probability. -/
def StripSupport (Ω S : Set ℂ) (H : ℂ → ℂ) : Prop :=
  ∃ (W : Type) (_ : MeasurableSpace W) (P : Measure W) (Z : W → ℝ → ℂ) (τ : W → ℝ),
    IsProbabilityMeasure P ∧
    (∀ᵐ w ∂P, ∀ t ∈ Ico 0 (τ w), Z w t ∈ H '' Ω) ∧
    ∀ s ∈ S, ∀ ε > 0, 0 < P {w | ∃ t ∈ Ico 0 (τ w), dist s (Z w t) < ε}

theorem StripSupport.dense {Ω S : Set ℂ} {H : ℂ → ℂ} (h : StripSupport Ω S H) :
    S ⊆ closure (H '' Ω) := by
  obtain ⟨W, m, P, Z, τ, _, lift, hit⟩ := h
  intro s hs
  refine Metric.mem_closure_iff.mpr fun ε pos ↦ ?_
  by_contra miss
  apply (hit s hs ε pos).ne'
  apply measure_mono_null _ (ae_iff.mp lift)
  rintro w ⟨t, ht, near⟩ path
  exact miss ⟨Z w t, path t ht, near⟩

/-- Inputs from the construction and the stochastic part of the proof.
μ y is the exit law from y in Ω and ν s the returned strip law from s in S. -/
structure ExitChart (Ω S : Set ℂ) where
  H : ℂ → ℂ
  μ : ℂ → Measure ℂ
  ν : ℂ → Measure ℂ
  M : ℝ
  domain : IsOpen Ω
  strip : IsOpen S
  into : MapsTo H Ω S
  support : StripSupport Ω S H
  probability : ∀ s ∈ S, IsProbabilityMeasure (ν s)
  atomless : ∀ s ∈ S, NoAtoms (ν s)
  bounded : ∀ s ∈ S, ∀ᵐ z ∂ν s, ‖z‖ ≤ M
  identify : ∀ y ∈ Ω, ν (H y) = μ y
  stopped : ∀ y ∈ Ω, BoundedStoppedLaw (μ y) y
  concentration : ∀ b ∈ frontier Ω, Concentrates μ Ω b
  dH : ∀ y ∈ Ω, DifferentiableAt ℝ H y
  dMean : ∀ s ∈ S, DifferentiableAt ℝ (fun t ↦ exitMean (ν t)) s
  second : ContinuousOn (fun t ↦ exitSecond (ν t)) S

namespace ExitChart

variable {Ω S : Set ℂ} (A : ExitChart Ω S)

/-- The inverse candidate is defined throughout the strip. -/
def G (s : ℂ) := exitMean (A.ν s)

/-- Variance of the returned exit point. -/
def D (s : ℂ) := exitSpread (A.ν s)

theorem stopping (y : ℂ) (hy : y ∈ Ω) : exitMean (A.μ y) = y := (A.stopped y hy).mean

theorem left : LeftInvOn A.G A.H Ω := by
  intro y hy
  unfold G
  rw [A.identify y hy, A.stopping y hy]

theorem injective : InjOn A.H Ω := A.left.injOn

theorem prob (y : ℂ) (hy : y ∈ Ω) : IsProbabilityMeasure (A.μ y) := by
  rw [← A.identify y hy]
  exact A.probability _ (A.into hy)

theorem spread_at_start {y : ℂ} (hy : y ∈ Ω) :
    A.D (A.H y) = ∫ z, ‖z - y‖ ^ 2 ∂A.μ y := by
  unfold D exitSpread
  rw [A.identify y hy, A.stopping y hy]
  simp_rw [norm_sub_rev y]

theorem positive {s : ℂ} (hs : s ∈ S) : 0 < A.D s := by
  letI := A.probability s hs
  letI := A.atomless s hs
  exact exitSpread_pos (A.bounded _ hs)

theorem continuous_D : ContinuousOn A.D S := by
  have cg : ContinuousOn A.G S := fun s hs ↦
    (A.dMean s hs).continuousAt.continuousWithinAt
  refine (A.second.sub (cg.norm.pow 2)).congr ?_
  intro s hs
  letI := A.probability s hs
  exact exitSpread_eq (A.bounded s hs)

/-- Concentration and boundedness force the variance to vanish at the boundary. -/
theorem vanishing {b : ℂ} (hb : b ∈ frontier Ω) :
    Tendsto (A.D ∘ A.H) (𝓝[Ω] b) (𝓝 0) := by
  have raw : Tendsto (fun y ↦ exitSecond (A.μ y)) (𝓝[Ω] b) (𝓝 (‖b‖ ^ 2)) := by
    refine (A.concentration _ hb).expectation A.prob (f := fun z ↦ ‖z‖ ^ 2)
      (B := univ) (M := A.M ^ 2) (continuous_id.norm.pow 2).continuousWithinAt
      (fun _ _ ↦ (measurable_id.norm.pow_const _).aestronglyMeasurable) ?_
    intro y hy
    rw [← A.identify y hy]
    exact (second_bound (A.bounded _ (A.into hy))).mono fun z hz ↦ ⟨mem_univ _, hz⟩
  have approach : Tendsto id (𝓝[Ω] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  have vanish := raw.sub (approach.norm.pow 2)
  rw [sub_self] at vanish
  refine vanish.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  letI := A.probability _ (A.into hy)
  change exitSecond (A.μ y) - ‖y‖ ^ 2 = exitSpread (A.ν (A.H y))
  rw [exitSpread_eq (A.bounded _ (A.into hy)), A.identify y hy, A.stopping y hy]

/-- At a limit s of image points, the only possible limit of their starts is
G s. Its being on the boundary would force D s = 0. -/
theorem closed_image {s : ℂ} (hs : s ∈ S) (cl : s ∈ closure (A.H '' Ω)) :
    A.G s ∈ Ω ∧ A.H (A.G s) = s := by
  letI := mem_closure_iff_nhdsWithin_neBot.mp cl
  have back : Tendsto A.G (𝓝[A.H '' Ω] s) (𝓝[Ω] (A.G s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(A.dMean s hs).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rwa [A.left hy]
  have inverse : A.H ∘ A.G =ᶠ[𝓝[A.H '' Ω] s] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    simp only [Function.comp_apply, A.left hy, id_eq]
  have inside : A.G s ∈ Ω := by
    by_contra outside
    have boundary : A.G s ∈ frontier Ω := by
      rw [A.domain.frontier_eq]
      exact ⟨mem_closure_of_tendsto (tendsto_nhdsWithin_iff.mp back).1
        (tendsto_nhdsWithin_iff.mp back).2, outside⟩
    have zero : Tendsto A.D (𝓝[A.H '' Ω] s) (𝓝 0) :=
      ((A.vanishing boundary).comp back).congr' (inverse.mono fun _ eq ↦ congrArg A.D eq)
    have cont := (A.continuous_D s hs).mono A.into.image_subset
    exact (A.positive hs).ne' (tendsto_nhds_unique cont.tendsto zero)
  have lim : Tendsto id (𝓝[A.H '' Ω] s) (𝓝 (A.H (A.G s))) :=
    (((A.dH _ inside).continuousAt.continuousWithinAt).tendsto.comp back).congr' inverse
  exact ⟨inside, tendsto_nhds_unique lim (tendsto_id.mono_left nhdsWithin_le_nhds)⟩

theorem inverse {s : ℂ} (hs : s ∈ S) : A.G s ∈ Ω ∧ A.H (A.G s) = s :=
  A.closed_image hs (A.support.dense hs)

theorem bijective : BijOn A.H Ω S :=
  ⟨A.into, A.injective, fun s hs ↦ ⟨A.G s, (A.inverse hs).1, (A.inverse hs).2⟩⟩

theorem inverse_bijective : BijOn A.G S Ω :=
  (show InvOn A.H A.G S Ω from ⟨fun _ hs ↦ (A.inverse hs).2, A.left⟩).bijOn
    (fun _ hs ↦ (A.inverse hs).1) A.into

end ExitChart

/-- The measure is restricted to exits on the left wall. If d is vertical
displacement, the upper half has exit height d + v > 0 from initial height v. -/
theorem upper_probability_strict {W : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsFiniteMeasure μ] {d : W → ℝ} (full : FullCoordinate μ d) :
    StrictMono (fun v : ℝ ↦ μ.real {w | 0 < d w + v}) := by
  intro s t lt
  have eq (v : ℝ) : {w | 0 < d w + v} = (-d) ⁻¹' Iio v := by
    ext w
    change 0 < d w + v ↔ -d w < v
    exact neg_lt_iff_pos_add'.symm
  dsimp only
  rw [eq, eq]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
    (full.reflect.strict lt)

/-- The first probability determines the horizontal coordinate. With this fixed,
the second determines the height. -/
theorem stripProfile_injOn {S : Set ℂ} {π : ℂ → Fin 3 → ℝ}
    (right : ∀ s ∈ S, π s 0 = s.re)
    (upper : ∀ s ∈ S, ∀ t ∈ S, s.re = t.re → s.im < t.im → π s 1 < π t 1) :
    InjOn π S := by
  intro s hs t ht eq
  have re : s.re = t.re := by rw [← right s hs, ← right t ht, eq]
  apply Complex.ext re
  exact le_antisymm (le_of_not_gt fun lt ↦
    (upper t ht s hs re.symm lt).ne (congrFun eq.symm _))
    (le_of_not_gt fun lt ↦ (upper s hs t ht re lt).ne (congrFun eq _))

namespace ExitChart

variable {Ω U S : Set ℂ} (A : ExitChart Ω S) (B : ExitChart U S)

/-- Pass from Ω to U using the same strip. -/
def F := B.G ∘ A.H

theorem matching_bijective : BijOn (A.F B) Ω U :=
  B.inverse_bijective.comp A.bijective

theorem same_strip {y : ℂ} (hy : y ∈ Ω) : B.H (A.F B y) = A.H y :=
  (B.inverse (A.into hy)).2

/-- All three exit probabilities agree exactly at the matched pair. -/
theorem unique_match {p q π : ℂ → Fin 3 → ℝ} (sep : InjOn π S)
    (source : ∀ y ∈ Ω, q y = π (A.H y)) (target : ∀ x ∈ U, p x = π (B.H x))
    {y x : ℂ} (hy : y ∈ Ω) (hx : x ∈ U) :
    p x = q y ↔ x = A.F B y := by
  rw [target x hx, source y hy, ← A.same_strip B hy]
  have hF := (A.matching_bijective B).mapsTo hy
  exact ⟨fun h ↦ B.injective hx hF (sep (B.into hx) (B.into hF) h), fun h ↦ by rw [h]⟩

theorem exists_unique_match {p q π : ℂ → Fin 3 → ℝ} (sep : InjOn π S)
    (source : ∀ y ∈ Ω, q y = π (A.H y)) (target : ∀ x ∈ U, p x = π (B.H x))
    {y : ℂ} (hy : y ∈ Ω) : ∃! x, x ∈ U ∧ p x = q y := by
  have hF := (A.matching_bijective B).mapsTo hy
  exact ⟨A.F B y, ⟨hF, (A.unique_match B sep source target hy hF).mpr rfl⟩,
    fun _ hx ↦ (A.unique_match B sep source target hy hx.1).mp hx.2⟩

/-- Differentiating G ∘ H = id already gives an inverse on the tangent plane,
without any assumption that the coordinate gradients are nonzero. -/
theorem derivative_left {y : ℂ} (hy : y ∈ Ω) :
    Function.LeftInverse (fderiv ℝ A.G (A.H y)) (fderiv ℝ A.H y) := by
  have back : DifferentiableAt ℝ A.G (A.H y) := A.dMean _ (A.into hy)
  have eq : id =ᶠ[𝓝 y] A.G ∘ A.H :=
    Filter.Eventually.mono (A.domain.mem_nhds hy) fun _ hz ↦ (A.left hz).symm
  have chain := back.hasFDerivAt.comp y (A.dH _ hy).hasFDerivAt
  exact ContinuousLinearMap.ext_iff.mp
    ((chain.congr_of_eventuallyEq eq).unique (hasFDerivAt_id _))

theorem derivative_bijective {y : ℂ} (hy : y ∈ Ω) :
    Function.Bijective (fderiv ℝ A.H y) :=
  ⟨(A.derivative_left hy).injective,
   LinearMap.surjective_of_injective (f := (fderiv ℝ A.H y).toLinearMap)
     (A.derivative_left hy).injective⟩

theorem differentiable_F {y : ℂ} (hy : y ∈ Ω) : DifferentiableAt ℝ (A.F B) y :=
  (B.dMean _ (A.into hy)).comp y (A.dH _ hy)

/-- The differential of the matching map intertwines the strip differentials. -/
theorem derivative_eq {y : ℂ} (hy : y ∈ Ω) (v : ℂ) :
    fderiv ℝ B.H (A.F B y) (fderiv ℝ (A.F B) y v) = fderiv ℝ A.H y v := by
  have eq : A.H =ᶠ[𝓝 y] B.H ∘ A.F B :=
    Filter.Eventually.mono (A.domain.mem_nhds hy) fun _ hz ↦ (A.same_strip B hz).symm
  have chain := (B.dH _ ((A.matching_bijective B).mapsTo hy)).hasFDerivAt.comp y
    (A.differentiable_F B hy).hasFDerivAt
  exact ContinuousLinearMap.ext_iff.mp
    ((chain.congr_of_eventuallyEq eq).unique (A.dH y hy).hasFDerivAt) v

/-- Quarter turns in either sense allow the preliminary reflection of heights. -/
def QuarterTurn (L : ℂ →L[ℝ] ℂ) : Prop :=
  L Complex.I = Complex.I • L 1 ∨ L Complex.I = -Complex.I • L 1

theorem similarity_H {y : ℂ} (hy : y ∈ Ω) (turn : QuarterTurn (fderiv ℝ A.H y)) :
    IsConformalMap (fderiv ℝ A.H y) := by
  let L := fderiv ℝ A.H y
  apply isConformalMap_iff_is_complex_or_conj_linear.mpr
  refine ⟨?_, fun zero ↦ one_ne_zero ((A.derivative_bijective hy).1
    (show fderiv ℝ A.H y 1 = fderiv ℝ A.H y 0 by rw [zero]; rfl))⟩
  rcases turn with plus | minus
  · exact Or.inl ⟨L.complexOfReal plus, rfl⟩
  · let K := L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have hK : K Complex.I = Complex.I • K 1 := by
      simp [K, L, minus]
    exact Or.inr ⟨K.complexOfReal hK, rfl⟩

/-- If the two strip differentials multiply inner products by a and b,
the matching map multiplies them by a / b. This includes reflections. -/
theorem similarity_F {y : ℂ} (hy : y ∈ Ω)
    (a : QuarterTurn (fderiv ℝ A.H y))
    (b : QuarterTurn (fderiv ℝ B.H (A.F B y))) : ConformalAt (A.F B) y := by
  obtain ⟨r, hr, h₁⟩ := (isConformalMap_iff _).mp (A.similarity_H hy a)
  obtain ⟨t, ht, h₂⟩ := (isConformalMap_iff _).mp
    (B.similarity_H ((A.matching_bijective B).mapsTo hy) b)
  rw [conformalAt_iff_isConformalMap_fderiv, isConformalMap_iff]
  refine ⟨r / t, div_pos hr ht, fun u v ↦ ?_⟩
  have scale := h₂ (fderiv ℝ (A.F B) y u) (fderiv ℝ (A.F B) y v)
  rw [A.derivative_eq B hy, A.derivative_eq B hy, h₁] at scale
  rw [div_mul_eq_mul_div, eq_div_iff ht.ne', mul_comm]
  exact scale.symm


/-- The basis equation determines the effect of rotating any tangent vector. -/
theorem turn_vector {L : ℂ →L[ℝ] ℂ} {J : ℂ} (hJ : J * J = -1)
    (step : L Complex.I = J • L 1) (v : ℂ) : L (Complex.I • v) = J • L v := by
  have coord (z : ℂ) : L z = (z.re + z.im * J) * L 1 := by
    calc
      _ = L (z.re • (1 : ℂ) + z.im • Complex.I) := by
        simp [Complex.real_smul, Complex.re_add_im]
      _ = _ := by
        rw [map_add, map_smul, map_smul, step, Complex.real_smul, Complex.real_smul,
          smul_eq_mul]
        ring
  rw [smul_eq_mul, coord (Complex.I * v), coord v, smul_eq_mul, ← mul_assoc J, mul_add J,
    mul_left_comm J _ J, hJ]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- If both charts give the same sense to a quarter turn, F preserves
orientation. The common sense is an explicit input to this step. -/
theorem holomorphic_F {y : ℂ} (hy : y ∈ Ω) {J : ℂ}
    (hJ : J * J = -1) (a : fderiv ℝ A.H y Complex.I = J • fderiv ℝ A.H y 1)
    (b : fderiv ℝ B.H (A.F B y) Complex.I = J • fderiv ℝ B.H (A.F B y) 1) :
    DifferentiableAt ℂ (A.F B) y ∧ deriv (A.F B) y ≠ 0 := by
  have real := A.differentiable_F B hy
  have cr : fderiv ℝ (A.F B) y Complex.I = Complex.I • fderiv ℝ (A.F B) y 1 := by
    apply (B.derivative_bijective ((A.matching_bijective B).mapsTo hy)).1
    rw [turn_vector hJ b, A.derivative_eq B hy, A.derivative_eq B hy, a]
  refine ⟨differentiableAt_complex_iff_differentiableAt_real.mpr ⟨real, cr⟩, ?_⟩
  rw [complexOfReal_deriv real cr]
  intro zero
  have eq := A.derivative_eq B hy 1
  rw [zero, map_zero] at eq
  exact one_ne_zero ((A.derivative_bijective hy).1 (eq.symm.trans (map_zero _).symm))

end ExitChart

/-- Returning a coupled strip exit gives the measure equality used by
ExitChart.identify. The exceptional set can depend on the starting point. -/
theorem returned_exit_law {W : Type*} [MeasurableSpace W] {P : Measure W}
    {X Z : W → ℂ} {back : ℂ → ℂ} (hZ : Measurable Z) (hb : Measurable back)
    (pair : ∀ᵐ w ∂P, back (Z w) = X w) : (P.map Z).map back = P.map X := by
  rw [Measure.map_map hb hZ]
  exact Measure.map_congr pair

namespace ExitChart

variable {Ω U S : Set ℂ} (A : ExitChart Ω S) (B : ExitChart U S)

/-- The boundary match carries each returned strip law to the other.
This follows by applying the two inverse wall maps to one strip exit. -/
structure BoundaryMatch (φ : ℂ → ℂ) : Prop where
  bij : BijOn φ (frontier Ω) (frontier U)
  cont : ContinuousOn φ (frontier Ω)
  meas : Measurable φ
  exits : ∀ y ∈ Ω, ∀ᵐ z ∂A.μ y, z ∈ frontier Ω
  transfer : ∀ s ∈ S, (A.ν s).map φ = B.ν s

variable {A B} {φ : ℂ → ℂ}

theorem BoundaryMatch.exit_law (h : A.BoundaryMatch B φ) {y : ℂ} (hy : y ∈ Ω) :
    (A.μ y).map φ = B.μ (A.F B y) := by
  rw [← A.identify y hy, h.transfer _ (A.into hy),
    ← B.identify _ ((A.matching_bijective B).mapsTo hy), A.same_strip B hy]

theorem BoundaryMatch.expectation (h : A.BoundaryMatch B φ) {y : ℂ} (hy : y ∈ Ω) :
    (∫ z, φ z ∂A.μ y) = A.F B y := by
  rw [← B.stopping _ ((A.matching_bijective B).mapsTo hy), ← h.exit_law hy]
  exact (integral_map h.meas.aemeasurable measurable_id.aestronglyMeasurable).symm

theorem BoundaryMatch.limit (h : A.BoundaryMatch B φ) {b : ℂ} (hb : b ∈ frontier Ω) :
    Tendsto (A.F B) (𝓝[Ω] b) (𝓝 (φ b)) := by
  have bound (y : ℂ) (hy : y ∈ Ω) : ∀ᵐ z ∂A.μ y, z ∈ frontier Ω ∧ ‖φ z‖ ≤ B.M := by
    have bd : ∀ᵐ x ∂(A.μ y).map φ, ‖x‖ ≤ B.M := by
      rw [← A.identify _ hy, h.transfer _ (A.into hy)]
      exact B.bounded _ (A.into hy)
    exact (h.exits y hy).and (ae_of_ae_map h.meas.aemeasurable bd)
  refine ((A.concentration _ hb).expectation A.prob (h.cont b hb)
    (fun _ _ ↦ h.meas.aestronglyMeasurable) bound).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h.expectation hy

variable (A B)

open Classical
/-- Adjoin the prescribed boundary values to the interior matching map. -/
def extension (φ : ℂ → ℂ) : ℂ → ℂ := Ω.piecewise (A.F B) φ

theorem extension_inside {y : ℂ} (hy : y ∈ Ω) : A.extension B φ y = A.F B y :=
  piecewise_eq_of_mem _ _ _ hy

theorem extension_boundary {z : ℂ} (hz : z ∈ frontier Ω) : A.extension B φ z = φ z := by
  rw [A.domain.frontier_eq] at hz
  exact piecewise_eq_of_notMem _ _ _ hz.2

variable {A B}

theorem BoundaryMatch.continuous (h : A.BoundaryMatch B φ) :
    ContinuousOn (A.extension B φ) (closure Ω) := by
  rw [closure_eq_self_union_frontier]
  rintro z (hz | hz)
  · apply ContinuousAt.continuousWithinAt
    apply (A.differentiable_F B hz).continuousAt.congr
    filter_upwards [A.domain.mem_nhds hz] with y hy
    exact (A.extension_inside B hy).symm
  · apply ContinuousWithinAt.union
    · change Tendsto _ _ (𝓝 (A.extension B φ z))
      rw [A.extension_boundary B hz]
      refine (h.limit hz).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (A.extension_inside B hy).symm
    · exact (h.cont z hz).congr (fun _ hy ↦ A.extension_boundary B hy)
        (A.extension_boundary B hz)

theorem BoundaryMatch.bijective (h : A.BoundaryMatch B φ) :
    BijOn (A.extension B φ) (closure Ω) (closure U) := by
  rw [closure_eq_self_union_frontier, closure_eq_self_union_frontier]
  have inn : BijOn (A.extension B φ) Ω U :=
    (A.matching_bijective B).congr fun _ hy ↦ (A.extension_inside B hy).symm
  have out : BijOn (A.extension B φ) (frontier Ω) (frontier U) :=
    h.bij.congr fun _ hz ↦ (A.extension_boundary B hz).symm
  have apart {x z : ℂ} (hx : x ∈ Ω) (hz : z ∈ frontier Ω) :
      A.extension B φ x ≠ A.extension B φ z := by
    have edge := out.mapsTo hz
    rw [B.domain.frontier_eq] at edge
    exact fun eq ↦ edge.2 (eq ▸ inn.mapsTo hx)
  apply inn.union out
  rintro x (hx | hx) z (hz | hz) eq
  · exact inn.injOn hx hz eq
  · exact (apart hx hz eq).elim
  · exact (apart hz hx eq.symm).elim
  · exact out.injOn hx hz eq

/-- Compactness supplies the continuity of the inverse on the closures. -/
def BoundaryMatch.homeomorph (h : A.BoundaryMatch B φ) (hc : IsCompact (closure Ω)) :
    closure Ω ≃ₜ closure U := by
  letI := isCompact_iff_compactSpace.mp hc
  exact Continuous.homeoOfEquivCompactToT2 (f := h.bijective.equiv _)
    (h.continuous.mapsToRestrict h.bijective.mapsTo)

theorem BoundaryMatch.homeomorph_apply (h : A.BoundaryMatch B φ) (hc : IsCompact (closure Ω))
    (z : closure Ω) : (h.homeomorph hc z : ℂ) = A.extension B φ z := rfl

end ExitChart

/-- The probability triple of a law in a prescribed order of three arcs. -/
def arcProbabilities (μ : Measure ℂ) (arcs : Fin 3 → Set ℂ) (j : Fin 3) : ℝ :=
  μ.real (arcs j)

/-- With matching labels, the two strip probability comparisons suffice
for existence and uniqueness in the original domains. -/
theorem ExitChart.BoundaryMatch.three_exits {Ω U S : Set ℂ}
    {A : ExitChart Ω S} {B : ExitChart U S} {φ : ℂ → ℂ}
    (h : A.BoundaryMatch B φ) {C E : Fin 3 → Set ℂ} (meas : ∀ j, MeasurableSet (E j))
    (labels : ∀ s ∈ S, ∀ j, ∀ᵐ z ∂A.ν s, z ∈ C j ↔ φ z ∈ E j)
    (right : ∀ s ∈ S, (A.ν s).real (C 0) = s.re)
    (upper : ∀ s ∈ S, ∀ t ∈ S, s.re = t.re → s.im < t.im →
      (A.ν s).real (C 1) < (A.ν t).real (C 1))
    {y : ℂ} (hy : y ∈ Ω) :
    ∃! x, x ∈ U ∧ arcProbabilities (B.μ x) E = arcProbabilities (A.μ y) C := by
  let π := fun s ↦ arcProbabilities (A.ν s) C
  have sep : InjOn π S := stripProfile_injOn right upper
  have source (z : ℂ) (hz : z ∈ Ω) : arcProbabilities (A.μ z) C = π (A.H z) := by
    rw [← A.identify z hz]
  have target (z : ℂ) (hz : z ∈ U) : arcProbabilities (B.μ z) E = π (B.H z) := by
    rw [← B.identify z hz, ← h.transfer _ (B.into hz)]
    funext j
    unfold π arcProbabilities
    rw [measureReal_def, Measure.map_apply h.meas (meas j)]
    apply measureReal_congr
    filter_upwards [labels _ (B.into hz) j] with w hw
    exact propext hw.symm
  exact A.exists_unique_match B sep (q := fun z ↦ arcProbabilities (A.μ z) C)
    (p := fun z ↦ arcProbabilities (B.μ z) E) source target hy

/-- The comparison hypotheses above follow from stopped horizontal samples
and translation of the left-wall displacement law. The latter is a finite
measure with its original wall mass. -/
theorem ExitChart.BoundaryMatch.three_exits_of_wall_laws {Ω U S : Set ℂ}
    {A : ExitChart Ω S} {B : ExitChart U S} {φ : ℂ → ℂ}
    (h : A.BoundaryMatch B φ) {C E : Fin 3 → Set ℂ}
    (mC : MeasurableSet (C 0)) (mE : ∀ j, MeasurableSet (E j))
    (labels : ∀ s ∈ S, ∀ j, ∀ᵐ z ∂A.ν s, z ∈ C j ↔ φ z ∈ E j)
    (horizontal : ∀ s ∈ S, BoundedStoppedLaw
      ((A.ν s).map ((C 0).indicator (fun _ ↦ (1 : ℝ)))) s.re)
    (translate : ∀ s ∈ S, ∃ η : Measure ℝ, IsFiniteMeasure η ∧ FullCoordinate η id ∧
      ∀ t ∈ S, s.re = t.re → (A.ν t).real (C 1) = η.real {d | 0 < d + t.im})
    {y : ℂ} (hy : y ∈ Ω) :
    ∃! x, x ∈ U ∧ arcProbabilities (B.μ x) E = arcProbabilities (A.μ y) C := by
  refine h.three_exits mE labels (fun s hs ↦ right_probability mC (horizontal s hs)) ?_ hy
  intro s hs t ht re lt
  obtain ⟨η, finite, full, mass⟩ := translate s hs
  rw [mass s hs rfl, mass t ht re]
  exact upper_probability_strict full lt

end
end BrownianGeometry
