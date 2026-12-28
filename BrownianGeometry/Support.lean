import BrownianGeometry.Payoff

/-!
# Brownian passage through an open tube

At a stopping time one may ask for the next displacement to approximate a
given vector. Stop on the circle with that vector as radius. Every open arc
has positive probability and the path up to that stop stays in the disk.
The event remains observable at the new stopping time, so one can repeat
the construction. Local reachability then propagates by connectedness.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology TopologicalSpace
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {a z y : ℂ} {r : ℝ}

namespace PlanarMotion

/-- An open arc on a positive-radius circle has positive first-contact
probability. A countable dense family of rotations already covers the circle. -/
theorem hit_arc_pos (h : PlanarMotion F μ X) (ha : a ≠ 0) (hr : 0 < r) :
    0 < μ ((hit X ‖a‖) ⁻¹' ball a r) := by
  let R := ‖a‖
  have pos : 0 < R := norm_pos_iff.mpr ha
  have bd (z : ℂ) (hz : z ∈ ball 0 R) : |(z-0).re| ≤ R :=
    (Complex.abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)
  have he := h.gaussian.exit_ae isOpen_ball (mem_ball_self pos) h.paths bd
  have meas : Measurable (hit X R) :=
    h.gaussian.measurable_exitPoint h.complete isOpen_ball h.adapted
      (h.paths.mono fun _ hw => hw.1) bd
  by_contra! hzero
  have hz : μ ((hit X R) ⁻¹' ball a r) = 0 := le_zero_iff.mp hzero
  have miss (θ : ℝ) : ∀ᵐ w ∂μ, r ≤ dist ((Circle.exp θ : ℂ) * hit X R w) a := by
    obtain ⟨g, hg, rot⟩ := h.rotations θ
    have hg' := (hg.measure_preimage (meas isOpen_ball.measurableSet).nullMeasurableSet).trans hz
    have avoid : ∀ᵐ w ∂μ, hit X R (g w) ∉ ball a r := by
      rwa [ae_iff, show {w | ¬hit X R (g w) ∉ ball a r} = g ⁻¹' (hit X R ⁻¹' ball a r) by
        ext; simp]
    filter_upwards [avoid, rot, he] with w hw hw' hw''
    rwa [hit_rotates R hw' hw''.1.le, mem_ball, not_lt] at hw
  obtain ⟨d,hd⟩ := exists_dense_seq ℝ
  obtain ⟨w, hw, hw'⟩ := (he.and (ae_all_iff.mpr fun n => miss (d n))).exists
  let v := hit X R w
  have eq : ‖v‖ = ‖a‖ := by
    have hv : v ∈ frontier (ball 0 R) := hw.2.1
    rwa [frontier_ball _ pos.ne', mem_sphere, dist_zero_right] at hv
  have all : ∀ θ : ℝ, r ≤ dist ((Circle.exp θ : ℂ) * v) a := fun θ =>
    hd.induction_on (p := fun θ => r ≤ dist ((Circle.exp θ : ℂ) * v) a)
      θ (isClosed_le continuous_const (by fun_prop)) hw'
  have rot : (Circle.exp (a.arg - v.arg) : ℂ) * v = a := by
    rw [Circle.coe_exp, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    calc
      _ = Complex.exp (↑a.arg * Complex.I) / Complex.exp (↑v.arg * Complex.I) *
            (↑‖v‖ * Complex.exp (↑v.arg * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I v]
      _ = ↑‖a‖ * Complex.exp (↑a.arg * Complex.I) := by
        rw [eq]
        field_simp
      _ = a := Complex.norm_mul_exp_arg_mul_I _
  exact hr.not_ge (by simpa only [rot, dist_self] using all (a.arg - v.arg))

end PlanarMotion

/-- A positive event together with a time at which we know it occurred. -/
structure Passage (F : Filtration ℝ m) (μ : Measure W) where
  time : W → ℝ
  stop : IsStoppingTime F time
  nn : ∀ w, 0 ≤ time w
  event : Set W
  known : MeasurableSet[stop.measurableSpace] event
  pos : 0 < μ event

namespace Passage

def start (F : Filtration ℝ m) (μ : Measure W) [IsProbabilityMeasure μ] : Passage F μ :=
  ⟨fun _ => 0, isStoppingTime_const F 0, fun _ => le_rfl, univ, MeasurableSet.univ,
    by simp⟩

/-- Steering by a single first contact after any previously observed event.
In particular the new probability is an exact product. -/
theorem advance (P : Passage F μ) (h : PlanarMotion F μ X) (ha : a ≠ 0) (hr : 0 < r) :
    ∃ Q : Passage F μ,
      μ Q.event = μ P.event * μ ((hit X ‖a‖) ⁻¹' ball a r) ∧
      ∀ᵐ w ∂μ, w ∈ Q.event → w ∈ P.event ∧ P.time w ≤ Q.time w ∧
        dist (X (Q.time w) w - X (P.time w) w) a < r ∧
        ∀ s ∈ Icc (P.time w) (Q.time w), dist (X s w) (X (P.time w) w) ≤ ‖a‖ := by
  let ρ := fun _ : ℂ => ‖a‖
  let T := nextTime X ρ P.time
  have cont := h.paths.mono fun _ hw => hw.1
  have stop : IsStoppingTime F T :=
    h.gaussian.next_stopping h.complete h.adapted cont P.stop P.nn measurable_const
  have late : P.time ≤ T := fun w => le_circleNext _ _ _
  have nn (w : W) : 0 ≤ T w := (P.nn w).trans (late w)
  let A := {w | X (T w) w - X (P.time w) w ∈ ball a r}
  have known : MeasurableSet[stop.measurableSpace] A := by
    have endm := measurable_nonneg_stoppedValue_ae h.complete h.adapted cont stop nn
    have beg := (measurable_nonneg_stoppedValue_ae h.complete h.adapted cont P.stop P.nn).mono
      (P.stop.measurableSpace_mono stop late) le_rfl
    exact (endm.sub beg) isOpen_ball.measurableSet
  let B := {p : PlanarTrajectory | circleHit (‖a‖,p) ∈ ball a r}
  have mB : MeasurableSet B :=
    (measurable_circleHit.comp (measurable_const.prodMk measurable_id)) isOpen_ball.measurableSet
  have eq : A =ᵐ[μ] restart X P.time ⁻¹' B := by
    filter_upwards [cont] with w hw
    have hc : ContinuousOn (fun s => X (P.time w + s) w - X (P.time w) w) (Ici 0) :=
      (hw.comp (continuous_const.add continuous_id).continuousOn
        (fun _ hs => add_nonneg (P.nn w) hs)).sub continuousOn_const
    have key : circleHit (‖a‖, restart X P.time w) = X (T w) w - X (P.time w) w :=
      circleHit_eq hc
    exact propext (show X (T w) w - X (P.time w) w ∈ ball a r ↔
      circleHit (‖a‖,restart X P.time w) ∈ ball a r from by rw [key])
  have base : trajectory X ⁻¹' B =ᵐ[μ] hit X ‖a‖ ⁻¹' ball a r := by
    filter_upwards [cont] with w hw
    have key : circleHit (‖a‖,trajectory X w) = hit X ‖a‖ w := circleHit_eq hw
    exact propext (show circleHit (‖a‖,trajectory X w) ∈ ball a r ↔
      hit X ‖a‖ w ∈ ball a r from by rw [key])
  obtain ⟨law,ind⟩ := strong_markov_real P.stop P.nn
    (fun t _ => ((h.adapted t).mono (F.le t)).measurable) cont h.stationary h.independent
  have mass : μ (P.event ∩ A) = μ P.event * μ ((hit X ‖a‖) ⁻¹' ball a r) := by
    calc
      _ = μ (P.event ∩ restart X P.time ⁻¹' B) := measure_congr (EventuallyEq.inter .rfl eq)
      _ = μ P.event * μ (restart X P.time ⁻¹' B) := (Indep_iff _ _ μ).mp ind _ _ P.known
        (MeasurableSpace.measurableSet_comap.mpr ⟨B,mB,rfl⟩)
      _ = _ := by rw [law.measure_preimage_eq mB, measure_congr base]
  let Q : Passage F μ := ⟨T,stop,nn,P.event ∩ A,
    (P.stop.measurableSpace_mono stop late _ P.known).inter known,
    mass.symm ▸ pos_iff_ne_zero.mpr (mul_ne_zero P.pos.ne' (h.hit_arc_pos ha hr).ne')⟩
  refine ⟨Q, mass, ?_⟩
  filter_upwards [cont, h.gaussian.leavesCircles cont] with w hc he
  intro hw
  refine ⟨hw.1, late w, hw.2, ?_⟩
  obtain ⟨_, hit, prior⟩ := circleNext_spec (ρ := ρ) hc (P.nn w) he (norm_pos_iff.mpr ha)
  intro s hs
  rcases hs.2.eq_or_lt with rfl | lt
  · exact hit.le
  · exact (prior _ ⟨hs.1,lt⟩).le

end Passage

namespace PlanarMotion

variable {U D A : Set ℂ}

/-- All neighbourhoods of the target can be reached within U on some
positive event observed by the time of arrival. -/
def Approaches (F : Filtration ℝ m) (μ : Measure W) (X : ℝ → W → ℂ) (z : ℂ)
    (U : Set ℂ) (y : ℂ) : Prop :=
  ∀ r > (0 : ℝ), ∃ P : Passage F μ, ∀ᵐ w ∂μ, w ∈ P.event →
    dist (z + X (P.time w) w) y < r ∧
    MapsTo (fun s => z + X s w) (Icc 0 (P.time w)) U

private theorem advance_near (h : PlanarMotion F μ X) {x b : ℂ} {d : ℝ}
    (fit : ball b d ⊆ U) (near : dist y x + dist x b < d)
    (reached : Approaches F μ X z U x) : Approaches F μ X z U y := by
  rcases eq_or_ne y x with rfl | ne
  · exact reached
  intro ε he
  let δ := min (ε / 2) (d - (dist y x + dist x b))
  have pos : 0 < δ := lt_min (half_pos he) (sub_pos.mpr near)
  obtain ⟨P,hP⟩ := reached δ pos
  obtain ⟨Q,_,hQ⟩ := P.advance h (sub_ne_zero.mpr ne) (half_pos he)
  refine ⟨Q, ?_⟩
  filter_upwards [hP,hQ] with w hp hq
  intro hw
  obtain ⟨prev,_,step,stay⟩ := hq hw
  obtain ⟨close, inside⟩ := hp prev
  constructor
  · have key := dist_add_add_le (z + X (P.time w) w) (X (Q.time w) w - X (P.time w) w) x (y-x)
    rw [add_assoc,add_sub_cancel, add_sub_cancel] at key
    exact key.trans_lt ((add_lt_add (close.trans_le (min_le_left _ _)) step).trans_eq
      (add_halves ε))
  intro s hs
  rcases le_total s (P.time w) with before | after
  · exact inside ⟨hs.1,before⟩
  apply fit
  rw [mem_ball]
  have first := stay s ⟨after,hs.2⟩
  rw [← dist_eq_norm] at first
  have mid := close.trans_le (min_le_right _ _)
  have bd := dist_triangle (z + X s w) (z + X (P.time w) w) b
  rw [dist_add_left] at bd
  exact bd.trans_lt (by linarith only [first,mid,dist_triangle (z + X (P.time w) w) x b])

/-- Every point of the starting component of an open set can be approached
without leaving it. The stopping event remains available for a further step. -/
theorem approaches (h : PlanarMotion F μ X) (ho : IsOpen U) (pc : IsPreconnected U)
    (hz : z ∈ U) (hy : y ∈ U) : Approaches F μ X z U y := by
  let good := Approaches F μ X z U
  have init : good z := by
    intro ε he
    refine ⟨Passage.start F μ, ?_⟩
    filter_upwards [h.paths] with w hw
    intro _
    change dist (z + X 0 w) z < ε ∧ MapsTo (fun s => z + X s w) (Icc 0 0) U
    simp [hw.2,he,hz]
  have loc : ∀ x ∈ U, ∀ᶠ u in 𝓝[U] x, good x ↔ good u := by
    intro x hx
    obtain ⟨d,pos,sub⟩ := Metric.isOpen_iff.mp ho x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos pos))] with u hu
    have hu' := mem_ball.mp hu
    exact ⟨h.advance_near sub (by rw [dist_self]; linarith),
           h.advance_near sub (by rw [dist_comm x]; linarith)⟩
  exact (pc.induction₂ (fun x u => good x ↔ good u) loc
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ e => e.symm) hz hy).mp init

/-- Positive probability of following any connected open tube from z to a
specified neighbourhood of y. There is no prescribed time parametrization. -/
theorem support_tube (h : PlanarMotion F μ X) (ho : IsOpen U) (pc : IsPreconnected U)
    (hz : z ∈ U) (hy : y ∈ U) (hr : 0 < r) :
    0 < μ {w | ∃ t ≥ 0, dist (z + X t w) y < r ∧
      MapsTo (fun s => z + X s w) (Icc 0 t) U} := by
  obtain ⟨P,hP⟩ := h.approaches ho pc hz hy r hr
  refine P.pos.trans_le (measure_mono_ae ?_)
  filter_upwards [hP] with w hw
  exact fun hp => ⟨P.time w,P.nn w,hw hp⟩

/-- A corridor to the exterior crossing the boundary only in A gives A
positive exit probability. No boundedness of the domain is needed. -/
theorem support_arc (h : PlanarMotion F μ X) (ho : IsOpen U) (pc : IsPreconnected U)
    (hz : z ∈ U) (hy : y ∈ U) (hd : IsOpen D) (hin : z ∈ D)
    (hout : y ∉ closure D) (hfront : U ∩ frontier D ⊆ A) :
    0 < arcProbability μ X D A z := by
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hout
  refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
  refine (lt_of_lt_of_le (h.support_tube ho pc hz hy pos) (measure_mono_ae ?_)).ne'
  filter_upwards [h.paths] with w hw
  rintro ⟨t,ht,near,inside⟩
  let b := fun s => z + X s w
  have he : b t ∉ D := fun hmem => sub (mem_ball.mpr near) (subset_closure hmem)
  obtain ⟨hp,fr,st⟩ := first_exit hd (b := b) (continuousOn_const.add hw.1)
    (by simpa [b,hw.2] using hin) ⟨t,ht,he⟩
  have le : exitTime D b ≤ t := le_of_not_gt (fun hlt => he (st ⟨ht,hlt⟩))
  change domainHit D (z,fun t : ℝ≥0 => X t w) ∈ A
  rw [domainHit_eq hd hw.1]
  exact hfront ⟨inside ⟨hp.le,le⟩,fr⟩

end PlanarMotion

end BrownianGeometry
