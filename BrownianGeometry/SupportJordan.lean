import BrownianGeometry.SupportBoundary
import BrownianGeometry.WallStop

/-!
# Boundary behaviour on a Jordan domain given in Schoenflies coordinates

The exterior strand is the image of a radial ray, stopped on the desired
circle. Every relatively open boundary patch can be reached through an
open tube. No boundary extension of the strip chart enters these proofs.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology TopologicalSpace
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {a z y u b : ℂ} {r : ℝ}

open unitInterval

namespace Jordan

variable (e : ℂ ≃ₜ ℂ)

/-- The domain in a Schoenflies presentation. -/
def region : Set ℂ := e ⁻¹' ball 0 1

theorem isOpen_region : IsOpen (region e) := e.isOpen_preimage.mpr isOpen_ball

theorem bounded_region : Bornology.IsBounded (region e) := by
  apply ((isCompact_closedBall (0 : ℂ) 1).image e.symm.continuous).isBounded.subset
  exact fun z hz => ⟨e z,ball_subset_closedBall hz,e.symm_apply_apply _⟩

theorem connected_region : IsPreconnected (region e) :=
  e.isPreconnected_preimage.mpr (convex_ball _ _).isPreconnected

theorem frontier_iff : b ∈ frontier (region e) ↔ ‖e b‖ = 1 := by
  rw [region,← e.preimage_frontier,frontier_ball _ one_ne_zero,mem_preimage,mem_sphere,
      dist_zero_right]

noncomputable def ray (b : ℂ) (t : ℝ) : ℂ := e.symm (↑(1+t) * e b)

theorem ray_continuous : Continuous (ray e b) := by unfold ray; fun_prop

theorem ray_start : ray e b 0 = b := by simp [ray]

theorem ray_norm (hb : b ∈ frontier (region e)) {t : ℝ} (ht : 0 ≤ t) :
    ‖e (ray e b t)‖ = 1+t := by
  rw [ray,e.apply_symm_apply,norm_mul,(frontier_iff e).mp hb,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem exterior_strand (hb : b ∈ frontier (region e)) :
    ExteriorStrand (region e) b := by
  intro R pos
  obtain ⟨M,bd⟩ := (isBounded_iff_subset_closedBall 0).mp
    (((isCompact_closedBall b R).image e.continuous).isBounded)
  let t := max M 0
  have far : ray e b t ∉ ball b R := by
    intro ht
    have low := bd (mem_image_of_mem e (ball_subset_closedBall ht))
    rw [mem_closedBall,dist_zero_right,ray_norm e hb (le_max_right M 0)] at low
    linarith [le_max_left M (0:ℝ)]
  obtain ⟨hp,edge,inside⟩ := first_exit isOpen_ball
    (ray_continuous e (b := b)).continuousOn
    (show ray e b 0 ∈ ball b R by rw [ray_start];exact mem_ball_self pos)
    ⟨t,le_max_right M 0,far⟩
  let T := exitTime (ball b R) (ray e b)
  have he : dist (ray e b T) b = R := by
    rwa [frontier_ball _ pos.ne',mem_sphere] at edge
  refine ⟨fun s => ray e b (T*s), (ray_continuous e).comp
    (continuous_const.mul continuous_subtype_val),?_,?_,?_⟩
  · simp [ray_start]
  · simpa using he
  intro s
  change ray e b (T*s) ∉ region e ∧ dist (ray e b (T*s)) b ≤ R
  have st : 0 ≤ T*s := mul_nonneg hp.le s.property.1
  constructor
  · rw [region,mem_preimage,mem_ball,dist_zero_right,ray_norm e hb st]
    linarith
  rcases (mul_le_of_le_one_right hp.le s.property.2).eq_or_lt with eq | lt
  · exact (congrArg (fun q => dist (ray e b q) b) eq).trans he |>.le
  exact (mem_ball.mp (inside ⟨st,lt⟩)).le

/-- There are exterior points in every neighbourhood of a boundary point. -/
theorem exterior_near (hb : b ∈ frontier (region e)) (hr : 0 < r) :
    ∃ y ∈ ball b r, y ∉ closure (region e) := by
  have tend : Tendsto (ray e b) (𝓝[>] 0) (𝓝 b) := by
    simpa [ray_start] using ((ray_continuous e (b:=b)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t,ht,near⟩ := (eventually_mem_nhdsWithin.and
    (tend.eventually (ball_mem_nhds b hr))).exists
  have pos : 0 < t := ht
  refine ⟨ray e b t,near,?_⟩
  rw [region,← e.preimage_closure,closure_ball _ one_ne_zero,mem_preimage,
    mem_closedBall,dist_zero_right,ray_norm e hb pos.le]
  linarith

/-- An open corridor through one prescribed boundary patch. -/
theorem window {A : Set ℂ} (hb : b ∈ frontier (region e))
    (hr : 0 < r) (ha : ball b r ∩ frontier (region e) ⊆ A) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ region e ⊆ U ∧
      (∃ z ∈ U, z ∉ closure (region e)) ∧ U ∩ frontier (region e) ⊆ A := by
  obtain ⟨y,hy,ext⟩ := exterior_near e hb hr
  obtain ⟨x,hx,near⟩ := Metric.mem_closure_iff.mp hb.1 r hr
  have pc := (connected_region e).union x hx
    (show x ∈ ball b r by rw [mem_ball,dist_comm]; exact near) (convex_ball b r).isPreconnected
  refine ⟨_,(isOpen_region e).union isOpen_ball,pc,subset_union_left,⟨y,Or.inr hy,ext⟩,?_⟩
  rintro p ⟨hp,fr⟩
  exact ha ⟨hp.resolve_left (by rw [(isOpen_region e).frontier_eq] at fr;exact fr.2),fr⟩
def leftArc : Set ℂ := {z | z ∈ frontier (region e) ∧ (e z).re < 0}

def rightArc : Set ℂ := {z | z ∈ frontier (region e) ∧ 0 < (e z).re}

noncomputable def position (z : ℂ) : ℝ := (e z).im / |(e z).re|

noncomputable def point (a t : ℝ) : ℂ :=
  e.symm ((⟨a,t⟩ : ℂ) / ↑(Real.sqrt (1 + t^2)))

end Jordan

namespace PlanarMotion

omit [IsProbabilityMeasure μ] in
theorem domainLaw_arc (h : PlanarMotion F μ X) {D A : Set ℂ} (ho : IsOpen D)
    (ha : MeasurableSet A) (z : ℂ) :
    (domainLaw μ X D z).real A = arcProbability μ X D A z := by
  have hm : Measurable (fun w => domainHit D (z,trajectory X w)) :=
    (measurable_domainHit ho).comp (measurable_const.prodMk h.trajectory_measurable)
  rw [domainLaw,measureReal_def,Measure.map_apply hm ha]
  rfl

theorem concentrates (h : PlanarMotion F μ X) {D : Set ℂ} (ho : IsOpen D)
    (bound : Bornology.IsBounded D) (strand : ExteriorStrand D b) :
    Concentrates (domainLaw μ X D) D b := by
  intro δ pos
  have meas : MeasurableSet {v | δ ≤ dist v b} := measurableSet_le
    measurable_const (measurable_id.dist measurable_const)
  simp_rw [h.domainLaw_arc ho meas]
  exact h.exit_concentration ho bound strand pos

open Jordan

/-- Convergence of actual exit laws, in the form needed for inverse recovery. -/
theorem jordan_concentrates (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ)
    (b : ℂ) (hb : b ∈ frontier (region e)) :
    Concentrates (domainLaw μ X (region e)) (region e) b :=
  h.concentrates (isOpen_region e) (bounded_region e) (exterior_strand e hb)

theorem jordan_arc_pos (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ) {A : Set ℂ}
    (hz : z ∈ region e) (hb : b ∈ frontier (region e))
    (hr : 0 < r) (ha : ball b r ∩ frontier (region e) ⊆ A) :
    0 < arcProbability μ X (region e) A z := by
  obtain ⟨_,opn,pc,sub,⟨_,hy,ext⟩,bridge⟩ := window e hb hr ha
  exact h.support_arc opn pc (sub hz) hy (isOpen_region e) hz ext bridge

theorem jordan_arc_mem_Ioo (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ) {A : Set ℂ}
    (hz : z ∈ region e) (hm : MeasurableSet A)
    (nontrivial : ∃ b ∈ frontier (region e), ∃ r > 0, ball b r ∩ frontier (region e) ⊆ A)
    (other : ∃ b ∈ frontier (region e), ∃ r > 0, ball b r ∩ frontier (region e) ⊆ Aᶜ) :
    arcProbability μ X (region e) A z ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨b,hb,r,hr,ha⟩ := nontrivial
  obtain ⟨b',hb',r',hr',hc⟩ := other
  refine ⟨h.jordan_arc_pos e hz hb hr ha,?_⟩
  have neg := h.jordan_arc_pos e hz hb' hr' hc
  let Y := fun w => domainHit (region e) (z,trajectory X w)
  have hy : Measurable Y :=
    (measurable_domainHit (isOpen_region e)).comp
      (measurable_const.prodMk h.trajectory_measurable)
  change 0 < μ.real (Y ⁻¹' A)ᶜ at neg
  rw [measureReal_compl (hy hm),measureReal_univ_eq_one] at neg
  exact sub_pos.mp neg

end PlanarMotion

end BrownianGeometry
