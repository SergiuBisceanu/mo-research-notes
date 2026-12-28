import BrownianGeometry.WallComparison
import BrownianGeometry.Cuts
import BrownianGeometry.RegressionJordan

/-!
# The strip coordinates of a Jordan region

Take the origin of the Schoenflies disk as the reference point. Subtract
the retained count on a path to the initial point of a walk from the count
on the concatenation. This gives the height difference for arbitrary
endpoints, with one and the same function for all the walks.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Topology

namespace BrownianGeometry
namespace Jordan

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ]

/-- The two Brownian formulas, the analytic map and its boundary data.
The integral uses area measure, so the area factor of the uniform
starting distribution has already cancelled. -/
structure CrossingMap (μ : Measure W) (X : ℝ → W → ℂ) (e : ℂ ≃ₜ ℂ) where
  H : ℂ → ℂ
  probability : ∀ z, (H z).re = arcProbability μ X (region e) (rightArc e) z
  base : (H (e.symm 0)).im = 0
  gain : ∀ {y z}, y ∈ region e → z ∈ region e → ∀ p : Walk (region e) y z,
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (H z).im - (H y).im =
        4 / r^2 * (∫ w, p.score (rightArc e) X r w ∂(volume.restrict (region e)).prod μ)
  strip : StripFunction (region e) H (e.symm (-Complex.I)) (e.symm Complex.I)
  left : WallArc (region e) (leftArc e) H (e.symm (-Complex.I)) (e.symm Complex.I) 0 (position e)
  right : WallArc (region e) (rightArc e) H (e.symm (-Complex.I)) (e.symm Complex.I) 1 (position e)
  continuous : ContinuousOn (Complex.re ∘ H) (region e ∪ (leftArc e ∪ rightArc e))
  concentration : ∀ b ∈ frontier (region e), Concentrates (domainLaw μ X (region e)) (region e) b

theorem origin_mem (e : ℂ ≃ₜ ℂ) : e.symm 0 ∈ region e := by
  simp [region]

/-- Build both coordinates with the same motion and exit arc. -/
theorem crossing_map (e : ℂ ≃ₜ ℂ) (h : PlanarMotion F μ X) : Nonempty (CrossingMap μ X e) := by
  have faces : HasFaceDecompositions (region e) := face_decompositions e
  have op := isOpen_region e
  have bd := bounded_region e
  have ha := measurable_right e
  have pc := connected_region e
  have hx := origin_mem e
  obtain ⟨H,hm,real,hd,count⟩ := h.crossing_map op bd ha pc faces hx
  have l (b : ℂ) (hb : b ∈ leftArc e) : (H b).re = 0 :=
    (real b).trans (left_value e h hb)
  have r (b : ℂ) (hb : b ∈ rightArc e) : (H b).re = 1 :=
    (real b).trans (right_value e h hb)
  refine ⟨⟨H,real,?_,?_,probability_strip e h hm hd real,leftWall e l r,rightWall e l r,
    continuous_horizontal e h (fun z _ => real z) l r,h.jordan_concentrates e⟩⟩
  · obtain ⟨p⟩ := Walk.between op pc hx hx
    obtain ⟨_,eq,st⟩ := ((count p hx).and (h.crossing_stable op bd ha p)).exists
    exact eq.trans (st.trans (h.loop_balance op bd ha faces p))
  · intro y z hy hz p
    obtain ⟨q⟩ := Walk.between op pc hx hy
    filter_upwards [count q hy,count (q.join p) hz] with t start finish
    rw [Walk.score_join,integral_add' (h.walk_integrable op bd ha q t)
      (h.walk_integrable op bd ha p t),mul_add] at finish
    rw [finish,start,add_sub_cancel_left]

variable {e : ℂ ≃ₜ ℂ}

/-- The two open semicircles have the same ordering of disjoint cuts. -/
theorem ordered_sides (e : ℂ ≃ₜ ℂ) : OrderedSides e :=
  ⟨separates e,aligned e⟩

/-- Input to the comparison theorem, derived from the retained counts. -/
theorem has_coordinate (e : ℂ ≃ₜ ℂ) (h : PlanarMotion F μ X) : HasCoordinate μ X e := by
  obtain ⟨g⟩ := crossing_map e h
  exact ⟨g.H,g.strip.measurable,g.strip.diff,g.probability⟩

/-- Recover the inverse for the very same height that counts crossings,
before any normalization of the walls by the third mark. -/
theorem CrossingMap.bijective (g : CrossingMap μ X e) (h : PlanarMotion F μ X) :
    BijOn g.H (region e) verticalStrip := by
  have bands := g.strip.bandGeometry h g.left g.right g.continuous (separates e) (aligned e)
  obtain ⟨_,d,_,_⟩ := g.strip.wall_data h (origin_mem e) g.left g.right bands g.concentration
  exact d.bijective h

theorem CrossingMap.marked (g : CrossingMap μ X e) (h : PlanarMotion F μ X) (cut : ℝ) :
    Nonempty (Walls μ X e cut) :=
  g.strip.marked h (origin_mem e) g.left g.right g.continuous
    (separates e) (aligned e) g.concentration cut

/-- The exit probability and the signed crossing count are the two
coordinates of a holomorphic bijection onto the open strip. -/
theorem crossing_bijection (e : ℂ ≃ₜ ℂ) (h : PlanarMotion F μ X) :
    ∃ H : ℂ → ℂ, BijOn H (region e) verticalStrip ∧
      (∀ z ∈ region e, DifferentiableAt ℂ H z) ∧
      (∀ z, (H z).re = arcProbability μ X (region e) (rightArc e) z) ∧
      (H (e.symm 0)).im = 0 ∧
      ∀ y ∈ region e, ∀ z ∈ region e, ∀ p : Walk (region e) y z,
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (H z).im - (H y).im =
            4 / r^2 * (∫ w, p.score (rightArc e) X r w ∂(volume.restrict (region e)).prod μ) := by
  obtain ⟨g⟩ := crossing_map e h
  exact ⟨g.H,g.bijective h,g.strip.diff,g.probability,g.base,fun _ hy _ hz => g.gain hy hz⟩

end Jordan

end BrownianGeometry
