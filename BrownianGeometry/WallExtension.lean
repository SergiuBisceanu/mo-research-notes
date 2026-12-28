import BrownianGeometry.WallBoundary
import BrownianGeometry.WallComparison
import BrownianGeometry.Cuts

/-! # The matching map on the two closures

An exit at either finite wall height is taken back to the corresponding
boundary point. The same two real order isomorphisms transport both
exit laws. Taking first moments gives the boundary limit of the interior
map by concentration.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

namespace Jordan

variable {e f : ℂ ≃ₜ ℂ} {a b : ℝ} [IsProbabilityMeasure μ]

/-- The extension before the last planar argument about orientation. -/
structure MarkedMap (μ : Measure W) (X : ℝ → W → ℂ) (e f : ℂ ≃ₜ ℂ) (a b : ℝ) where
  G : ℂ → ℂ
  inner : BijOn G (region e) (region f)
  closed : BijOn G (closure (region e)) (closure (region f))
  continuous : ContinuousOn G (closure (region e))
  south : G (e.symm (-Complex.I)) = f.symm (-Complex.I)
  north : G (e.symm Complex.I) = f.symm Complex.I
  third : G (point e (-1) a) = point f (-1) b
  right : MapsTo G (rightArc e) (rightArc f)
  left : MapsTo G (leftArc e) (leftArc f)
  conformal : ∀ z ∈ region e, ConformalAt G z
  matching : ∀ s ∈ region e, ∀ t ∈ region f,
    triple μ X f b t = triple μ X e a s ↔ t = G s

theorem rim_pair (h : PlanarMotion F μ X) (w : Walls μ X e a) (v : Walls μ X f b) :
    ∃ L R : ℝ ≃o ℝ, L a = b ∧
      (chart w h).BoundaryMatch (chart v h) (rimMap e f L R) := by
  obtain ⟨l,r,hw⟩ := w.scales
  obtain ⟨l',r',hv⟩ := v.scales
  let L := l.symm.trans l'
  let R := r.symm.trans r'
  have wl : l 0 = a := (hw 0).1.symm.trans w.third
  have vl : l' 0 = b := (hv 0).1.symm.trans v.third
  refine ⟨L,R,by simp [L,← wl,vl],w.data.boundaryMatch h v.data
    (rimMap_bij _ _ _ _) (rimMap_cont _ _ _ _) (rimMap_meas _ _ _ _) ?_⟩
  intro z hz
  obtain ⟨x,y⟩ := z
  rcases strip_wall hz with eq|eq
  · change x = 0 at eq
    subst x
    rw [rimMap_left e f _ _ (w.left y),(hw y).1]
    simp only [L,OrderIso.trans_apply,OrderIso.symm_apply_apply,← (hv y).1]
    exact point_position_left f (v.left y)
  · change x = 1 at eq
    subst x
    rw [rimMap_right e f _ _ (w.right y),(hw y).2]
    simp only [R,OrderIso.trans_apply,OrderIso.symm_apply_apply,← (hv y).2]
    exact point_position_right f (v.right y)

theorem closed_comparison (h : PlanarMotion F μ X) (data : HasCoordinate μ X e)
    (target : HasCoordinate μ X f) (a b : ℝ) : Nonempty (MarkedMap μ X e f a b) := by
  obtain ⟨w⟩ := data.walls h ⟨separates e,aligned e⟩ a
  obtain ⟨v⟩ := target.walls h ⟨separates f,aligned f⟩ b
  obtain ⟨L,R,mark,boundary⟩ := rim_pair h w v
  let A := chart w h
  let B := chart v h
  let φ := rimMap e f L R
  let G := A.extension B φ
  have inside {z : ℂ} (hz : z ∈ region e) : G z = A.F B z := A.extension_inside B hz
  have edge {z : ℂ} (hz : z ∈ frontier (region e)) : G z = rimMap e f L R z :=
    A.extension_boundary B hz
  refine ⟨⟨G,(A.matching_bijective B).congr (fun _ hz => (inside hz).symm),
    boundary.bijective,boundary.continuous,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [edge (by simp [frontier_iff]),rimMap_bot]
  · rw [edge (by simp [frontier_iff]),rimMap_top]
  · rw [edge (point_left e a).1,rimMap_left e f _ _ (point_left e a),
      position_point e (by norm_num : |(-1 : ℝ)| = 1),mark]
  · intro z hz
    rw [edge hz.1,rimMap_right e f _ _ hz]
    exact point_right f _
  · intro z hz
    rw [edge hz.1,rimMap_left e f _ _ hz]
    exact point_left f _
  · intro z hz
    have eq : G =ᶠ[𝓝 z] A.F B := Filter.Eventually.mono ((isOpen_region e).mem_nhds hz) fun _ hy => inside hy
    rw [conformalAt_iff_isConformalMap_fderiv,eq.fderiv_eq,
      ← conformalAt_iff_isConformalMap_fderiv]
    exact similarity h w v hz
  · intro z hz t ht
    rw [inside hz]
    exact agrees h w v hz ht

theorem HasCoordinate.triangle (data : HasCoordinate μ X e) (h : PlanarMotion F μ X) (a : ℝ) :
    BijOn (triple μ X e a) (region e)
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} := by
  obtain ⟨w⟩ := data.walls h ⟨separates e,aligned e⟩ a
  exact Jordan.triangle h w

end Jordan
end
end BrownianGeometry
