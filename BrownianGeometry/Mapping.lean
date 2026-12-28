import BrownianGeometry.Sense
import BrownianGeometry.SupportMap
import BrownianGeometry.SupportDisk
import BrownianGeometry.WallExtension

/-!
# Three exit probabilities

A Jordan domain is given in Schoenflies coordinates. The first and
second marks are the inverse images of the south and north poles.
A real number specifies the third mark on the left semicircle.
Positivity means that one circuit of the boundary has change of
argument 2π around the inverse image of the origin.

The theorem below takes the motion, the marked domains and their
orientations. In particular it takes no chart, hitting law, regularity
of an exit probability, or separation lemma as an input.
-/

open Filter MeasureTheory Set Metric Topology Real unitInterval
namespace BrownianGeometry
namespace Jordan
noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {e f : ℂ ≃ₜ ℂ} {a b : ℝ}

theorem MarkedMap.holomorphic (M : MarkedMap μ X e f a b)
    (oe : Positive e) (of' : Positive f) {x : ℂ} (hx : x ∈ region e) :
    DifferentiableAt ℂ M.G x ∧ deriv M.G x ≠ 0 := by
  let Y (t : I) := M.G (e.symm (lap t))
  have cy : Continuous Y :=
    M.continuous.comp_continuous (e.symm.continuous.comp lap_cont)
      (fun t => (lap_frontier e t).1)
  have sides (t : I) : Y t ∈ frontier (region f) ∧
      (f (Y t) = lap t ∨ 0 < (lap t).re * (f (Y t)).re) := by
    rcases lt_trichotomy (lap t).re 0 with l|eq|r
    · have h : Y t ∈ leftArc f := M.left
        ⟨lap_frontier e t,by rwa [e.apply_symm_apply]⟩
      exact ⟨h.1,.inr (mul_pos_of_neg_of_neg l h.2)⟩
    · have pole : f (Y t) = lap t := by
        unfold Y
        rcases Rim.poles (lap_norm t) eq with u|u
        · rw [u,M.north,f.apply_symm_apply]
        · rw [u,M.south,f.apply_symm_apply]
      exact ⟨(frontier_iff f).mpr (by rw [pole,lap_norm]),.inl pole⟩
    · have h : Y t ∈ rightArc f := M.right
        ⟨lap_frontier e t,by rwa [e.apply_symm_apply]⟩
      exact ⟨h.1,.inr (mul_pos r h.2)⟩
  exact positive_derivative oe hx M.continuous M.closed.injOn (M.conformal _ hx)
    (turns_of_sides of' cy (by simp [Y,lap_close]) (fun t => (sides t).2)
      (fun t => (sides t).1) (M.inner.mapsTo hx))

theorem MarkedMap.homeomorphism (M : MarkedMap μ X e f a b) :
    ∃ B : closure (region e) ≃ₜ closure (region f), ∀ z, (B z : ℂ) = M.G z := by
  haveI : CompactSpace (closure (region e)) := isCompact_iff_compactSpace.mp (bounded_region e).isCompact_closure
  have ct : Continuous (M.closed.equiv M.G) :=
    M.continuous.restrict.subtype_mk (fun z => M.closed.mapsTo z.property)
  exact ⟨ct.homeoOfEquivCompactToT2,fun _ => rfl⟩

variable [IsProbabilityMeasure μ]

/-- Every strictly positive triple of total mass one is realized once. -/
theorem probability_triangle (h : PlanarMotion F μ X) (e : ℂ ≃ₜ ℂ) (a : ℝ) :
    BijOn (triple μ X e a) (region e)
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} :=
  (has_coordinate e h).triangle h a

/-- Matching the three exit probabilities gives the direct conformal
bijection of the marked domains, including the homeomorphism of their
closures. The hypotheses on direction refer only to the given boundaries. -/
theorem three_exits (h : PlanarMotion F μ X) (oe : Positive e) (of' : Positive f)
    (a b : ℝ) :
    ∃ G : ℂ → ℂ, BijOn G (region e) (region f) ∧
      (∀ y ∈ region e, DifferentiableAt ℂ G y ∧ deriv G y ≠ 0) ∧
      (∃ B : closure (region e) ≃ₜ closure (region f), ∀ z, (B z : ℂ) = G z) ∧
      G (e.symm (-Complex.I)) = f.symm (-Complex.I) ∧
      G (e.symm Complex.I) = f.symm Complex.I ∧
      G (point e (-1) a) = point f (-1) b ∧
      ∀ y ∈ region e, ∀ x ∈ region f,
        (∀ j, arcProbability μ X (region f) (labels f b j) x =
            arcProbability μ X (region e) (labels e a j) y) ↔ x = G y := by
  obtain ⟨M⟩ := closed_comparison h (has_coordinate e h) (has_coordinate f h) a b
  refine ⟨M.G,M.inner,fun _ hy => M.holomorphic oe of' hy,M.homeomorphism,M.south,
    M.north,M.third,fun y hy x hx => ?_⟩
  rw [← M.matching y hy x hx,funext_iff]
  simp only [triple_eq h]


/-- Start at y, run the supplied motion until it first leaves U, and
test membership of the exit point in D. -/
def chance (μ : Measure W) (X : ℝ → W → ℂ) (U D : Set ℂ) (y : ℂ) : ℝ :=
  μ.real {w | y + X (sInf {t : ℝ | 0 ≤ t ∧ y + X t w ∉ U}) w ∈ D}

omit [IsProbabilityMeasure μ] in
theorem chance_eq (h : PlanarMotion F μ X) {U : Set ℂ} (op : IsOpen U) (D : Set ℂ) (y : ℂ) :
    chance μ X U D y = arcProbability μ X U D y := by
  apply measureReal_congr
  filter_upwards [h.paths] with w hw
  exact congrArg (· ∈ D) (domainHit_eq op (z := y) hw.1).symm

/-- The marked Riemann mapping theorem with the disk marks 1, ω, ω².
The final equivalence specifies the graph of the map entirely in terms
of first-exit events of the original motion. -/
theorem riemann_mapping (h : PlanarMotion F μ X) (oe : Positive e) (a : ℝ) :
    ∃ G : ℂ → ℂ, BijOn G (region e) (ball 0 1) ∧
      (∀ y ∈ region e, DifferentiableAt ℂ G y ∧ deriv G y ≠ 0) ∧
      (∃ B : closure (region e) ≃ₜ closedBall (0:ℂ) 1, ∀ z, (B z : ℂ) = G z) ∧
      G (e.symm (-Complex.I)) = 1 ∧ G (e.symm Complex.I) = omega ∧
      G (point e (-1) a) = omega ^ 2 ∧
      ∀ y ∈ region e, ∀ x ∈ ball (0:ℂ) 1,
        (∀ j, chance μ X (ball 0 1) (labels disk 0 j) x =
            chance μ X (region e) (labels e a j) y) ↔ x = G y := by
  have cmp := three_exits h oe disk_positive a 0
  rw [disk_region,closure_ball (0:ℂ) one_ne_zero,disk_first,disk_second,disk_cut] at cmp
  simpa only [chance_eq h isOpen_ball,chance_eq h (isOpen_region e)] using cmp

theorem unique_disk_match (h : PlanarMotion F μ X) (oe : Positive e) (a : ℝ)
    {y : ℂ} (hy : y ∈ region e) :
    ∃! x, x ∈ ball (0:ℂ) 1 ∧
      ∀ j, chance μ X (ball 0 1) (labels disk 0 j) x =
        chance μ X (region e) (labels e a j) y := by
  obtain ⟨G,bij,_,_,_,_,_,matchAt⟩ := riemann_mapping h oe a
  exact ⟨G y,⟨bij.mapsTo hy,(matchAt _ hy _ (bij.mapsTo hy)).mpr rfl⟩,
    fun _ hx => (matchAt _ hy _ hx.1).mp hx.2⟩


end
end Jordan
end BrownianGeometry
