import BrownianGeometry.RegressionFace
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory ProbabilityTheory Set Real Topology AddCircle ComplexConjugate Filter Metric
open scoped NNReal ENNReal

namespace BrownianGeometry
noncomputable section

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω A : Set ℂ} {x y z : ℂ}

/-- A polygonal walk, recording the tangent and length of each edge.
The indices enforce agreement of successive endpoints. -/
inductive Walk (Ω : Set ℂ) : ℂ → ℂ → Type
  | edge (z : ℂ) (t : Circle) (b : ℝ) (hb : 0 ≤ b)
      (inside : ∀ a ∈ Icc 0 b, z + a • (t : ℂ) ∈ Ω) :
      Walk Ω z (z + b • (t : ℂ))
  | join {x y z : ℂ} (p : Walk Ω x y) (q : Walk Ω y z) : Walk Ω x z

namespace Walk

/-- Recursion is directly on the two constructors of a finite walk. -/
def cross (w : Walk Ω x y) : ℝ → ℂ × Circle → ℝ :=
  Walk.rec (motive := fun _ _ _ => ℝ → ℂ × Circle → ℝ)
    (fun z t b _ _ r p => Edge.crossing z t b r p)
    (fun _ _ g k r p => g r p + k r p) w

def normalIntegral (u : ℂ → ℝ) (w : Walk Ω x y) : ℝ :=
  Walk.rec (motive := fun _ _ _ => ℝ)
    (fun z t b _ _ =>
      ∫ a in (0 : ℝ)..b, fderiv ℝ u (z + a • (t : ℂ)) (rightNormal t))
    (fun _ _ g k => g + k) w

lemma cross_join (g : Walk Ω x y) (k : Walk Ω y z) (r : ℝ) (p : ℂ × Circle) :
    (g.join k).cross r p = g.cross r p + k.cross r p := rfl

lemma normal_join (g : Walk Ω x y) (k : Walk Ω y z) (u : ℂ → ℝ) :
    (g.join k).normalIntegral u = g.normalIntegral u + k.normalIntegral u := rfl

lemma normal_edge (z : ℂ) (t : Circle) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ a ∈ Icc 0 b, z + a • (t : ℂ) ∈ Ω) (u : ℂ → ℝ) :
    (edge z t b hb hi).normalIntegral u =
      ∫ a in (0 : ℝ)..b, fderiv ℝ u (z + a • (t : ℂ)) (rightNormal t) := rfl

def score (p : Walk Ω x y) (A : Set ℂ) (X : ℝ → W → ℂ) (r : ℝ) (w : ℂ × W) :=
  p.cross r (w.1, direction X r w.2) * arcMark Ω A w.1 X w.2

lemma score_join (p : Walk Ω x y) (q : Walk Ω y z) (r : ℝ) :
    (p.join q).score A X r = p.score A X r + q.score A X r := by
  ext w
  simp [score, cross_join, add_mul]

end Walk

namespace PlanarMotion

lemma walk_integrable (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (p : Walk Ω x y) (r : ℝ) :
    Integrable (p.score A X r) ((volume.restrict Ω).prod μ) := by
  induction p with
  | edge z t b hb hi => exact h.count_integrable ho bound ha z t b r
  | join p q hp hq => rw [Walk.score_join]; exact hp.add hq

/-- For every polygonal walk the normalized retained count is independent
of the radius throughout a punctured right neighborhood of zero. -/
theorem crossing_stable (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (p : Walk Ω x y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      4 / r^2 * (∫ w, p.score A X r w ∂(volume.restrict Ω).prod μ) =
        p.normalIntegral (arcProbability μ X Ω A) := by
  induction p with
  | edge z t b hb hi =>
    let f := fun a : ℝ => z + a • (t : ℂ)
    have hc : IsCompact (f '' Icc 0 b) := isCompact_Icc.image (by unfold f; fun_prop)
    obtain ⟨δ,hd,hδ⟩ := hc.exists_cthickening_subset_open ho (image_subset_iff.mpr hi)
    filter_upwards [Ioc_mem_nhdsGT (half_pos hd)] with r hr
    apply h.crossing_derivative ho bound ha hr.1 hb
    intro a ha'
    refine (closedBall_subset_closedBall (by linarith [hr.2] : 2*r ≤ δ)).trans ?_
    exact (closedBall_subset_cthickening (mem_image_of_mem f ha') δ).trans hδ
  | join p q hp hq =>
    filter_upwards [hp, hq] with r hr hs
    rw [Walk.score_join, integral_add' (h.walk_integrable ho bound ha p r)
      (h.walk_integrable ho bound ha q r), mul_add, hr, hs, Walk.normal_join]

end PlanarMotion

/-- A purely geometric condition. Up to the zero-area sets of steps
through vertices and endpoints, a closed walk counts outward steps on
its bounded faces with the corresponding signed multiplicities. -/
def HasFaceDecompositions (Ω : Set ℂ) : Prop :=
  ∀ {x : ℂ} (p : Walk Ω x x), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ (k : ℕ) (D : Fin k → Set ℂ) (c : Fin k → ℤ),
      (∀ i, MeasurableSet (D i)) ∧ (∀ i, ∀ z ∈ D i, closedBall z (2*r) ⊆ Ω) ∧
      ∀ ξ : Circle, ∀ᵐ z ∂volume.restrict Ω,
        p.cross r (z,ξ) =
          ∑ i, (c i : ℝ) * flux (D i) (fun v : Circle => r • (v : ℂ)) (z,ξ)

namespace PlanarMotion

theorem loop_balance (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (geom : HasFaceDecompositions Ω) (p : Walk Ω x x) :
    p.normalIntegral (arcProbability μ X Ω A) = 0 := by
  obtain ⟨r, hr, stab, k, D, c, hd, fit, eq⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0).and
      ((h.crossing_stable ho bound ha p).and (geom p))).exists
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact bound.measure_lt_top⟩
  let f := fun (i : Fin k) (v : ℂ × W) => (c i : ℝ) * faceCount Ω A (D i) r X v
  have hf (i : Fin k) (_ : i ∈ Finset.univ) : Integrable (f i) ((volume.restrict Ω).prod μ) :=
    (h.face_integrable ho bound ha (hd i) _).const_mul _
  have he : (∫ w, p.score A X r w ∂(volume.restrict Ω).prod μ) =
      ∫ w, ∑ i, f i w ∂(volume.restrict Ω).prod μ := by
    rw [integral_prod_symm _ (h.walk_integrable ho bound ha p r),
      integral_prod_symm _ (integrable_finset_sum _ hf)]
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards [eq (direction X r w)] with z hz
    simp only [Walk.score, hz, Finset.sum_mul, f, faceCount, mul_assoc]
  rw [← stab, he, integral_finset_sum _ hf]
  have zero (i : Fin k) : ∫ w, f i w ∂(volume.restrict Ω).prod μ = 0 := by
    unfold f
    rw [integral_const_mul, h.face_balance ho bound ha (hd i) hr (fit i), mul_zero]
  simp [zero]

theorem walk_independent (h : PlanarMotion F μ X) (ho : IsOpen Ω)
    (bound : Bornology.IsBounded Ω) (ha : MeasurableSet A)
    (geom : HasFaceDecompositions Ω) (p q : Walk Ω x y) (back : Walk Ω y x) :
    p.normalIntegral (arcProbability μ X Ω A) = q.normalIntegral (arcProbability μ X Ω A) := by
  have he := (h.loop_balance ho bound ha geom (p.join back)).trans
    (h.loop_balance ho bound ha geom (q.join back)).symm
  exact add_right_cancel he

end PlanarMotion

end
end BrownianGeometry
