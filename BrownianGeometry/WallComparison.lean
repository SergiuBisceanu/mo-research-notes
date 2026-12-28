import BrownianGeometry.WallMarked
import BrownianGeometry.SupportWall

/-!
The three measured arcs on a Schoenflies presentation. The natural
coordinate on the left arc runs from the bottom mark to the top mark.
Its cut gives the third mark. The two charts are normalized separately
at their cuts, so equality of the three probabilities identifies the map.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

namespace Jordan

variable {e f : ℂ ≃ₜ ℂ} {a b : ℝ}

def labels (e : ℂ ≃ₜ ℂ) (a : ℝ) :=
  markedLabels (leftArc e) (rightArc e) (position e) a

def triple (μ : Measure W) (X : ℝ → W → ℂ) (e : ℂ ≃ₜ ℂ) (a : ℝ) (s : ℂ) :=
  arcProbabilities (domainLaw μ X (region e) s) (labels e a)

theorem measurable_labels (e : ℂ ≃ₜ ℂ) (a : ℝ) (j : Fin 3) : MeasurableSet (labels e a j) :=
  measurable_marked (measurable_left e) (measurable_right e) (position_measurable e) j

theorem triple_eq (h : PlanarMotion F μ X) (s : ℂ) (j : Fin 3) :
    triple μ X e a s j = arcProbability μ X (region e) (labels e a j) s :=
  h.domainLaw_arc (isOpen_region e) (measurable_labels e a j) s

def HasCoordinate (μ : Measure W) (X : ℝ → W → ℂ) (e : ℂ ≃ₜ ℂ) : Prop :=
  ∃ H : ℂ → ℂ, Measurable H ∧ (∀ z ∈ region e, DifferentiableAt ℂ H z) ∧
    ∀ z, (H z).re = arcProbability μ X (region e) (rightArc e) z

def OrderedSides (e : ℂ ≃ₜ ℂ) : Prop :=
  Separates (region e) (leftArc e) (rightArc e) (position e) ∧
  Aligned (region e) (leftArc e) (rightArc e) (position e)

abbrev Walls (μ : Measure W) (X : ℝ → W → ℂ) (e : ℂ ≃ₜ ℂ) (a : ℝ) :=
  MarkedWalls μ X (region e) (leftArc e) (rightArc e) (position e) a

variable [IsProbabilityMeasure μ]

theorem HasCoordinate.walls (data : HasCoordinate μ X e) (h : PlanarMotion F μ X)
    (ord : OrderedSides e) (a : ℝ) : Nonempty (Walls μ X e a) := by
  obtain ⟨H,hm,hd,real⟩ := data
  have g := probability_strip e h hm hd real
  have l (b : ℂ) (hb : b ∈ leftArc e) : (H b).re = 0 := (real b).trans (left_value e h hb)
  have r (b : ℂ) (hb : b ∈ rightArc e) : (H b).re = 1 := (real b).trans (right_value e h hb)
  have hs : e.symm 0 ∈ region e := by simp [region]
  exact g.marked h hs (leftWall e l r) (rightWall e l r)
    (continuous_horizontal e h (u := Complex.re ∘ H) (fun z _ => real z) l r)
    ord.1 ord.2 (h.jordan_concentrates e) a

def chart (w : Walls μ X e a) (h : PlanarMotion F μ X) : ExitChart (region e) verticalStrip :=
  w.data.chart h

theorem triangle (h : PlanarMotion F μ X) (w : Walls μ X e a) :
    BijOn (triple μ X e a) (region e)
      {q | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ q 0 + q 1 + q 2 = 1} :=
  w.data.triangle h (measurable_labels e a) w.labels

theorem agrees (h : PlanarMotion F μ X) (w : Walls μ X e a) (v : Walls μ X f b)
    (hs : s ∈ region e) (ht : t ∈ region f) :
    triple μ X f b t = triple μ X e a s ↔ t = (chart w h).F (chart v h) s :=
  (chart w h).unique_match (chart v h) (q := triple μ X e a) (p := triple μ X f b)
    h.strip_bijective.injOn
    (fun _ hs => w.data.labeled_exit h (measurable_labels e a) w.labels hs)
    (fun _ ht => v.data.labeled_exit h (measurable_labels f b) v.labels ht) hs ht

theorem similarity (h : PlanarMotion F μ X) (w : Walls μ X e a) (v : Walls μ X f b)
    (hs : s ∈ region e) :
    ConformalAt ((chart w h).F (chart v h)) s :=
  (chart w h).similarity_F (chart v h) hs (w.turn _ hs)
    (v.turn _ (((chart w h).matching_bijective (chart v h)).mapsTo hs))

/-- The measured triples determine a bijection with a similarity as its
differential at every point. The sense of the similarity is a separate issue. -/
theorem comparison (h : PlanarMotion F μ X)
    (data : HasCoordinate μ X e) (target : HasCoordinate μ X f)
    (ord : OrderedSides e) (ord' : OrderedSides f) (a b : ℝ) :
    ∃ G : ℂ → ℂ, BijOn G (region e) (region f) ∧
      ∀ s ∈ region e, ConformalAt G s ∧
        ∀ t ∈ region f, triple μ X f b t = triple μ X e a s ↔ t = G s := by
  obtain ⟨w⟩ := data.walls h ord a
  obtain ⟨v⟩ := target.walls h ord' b
  exact ⟨_,(chart w h).matching_bijective (chart v h),
    fun _ hs => ⟨similarity h w v hs, fun _ ht => agrees h w v hs ht⟩⟩

end Jordan
end
end BrownianGeometry
