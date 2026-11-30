import MOResearchNotes.TurningCyclicPolygon

/-! # The angular boundary of the rotating hull

Put the first vertex at angle zero. List the *right* endpoints of the original
angular gaps, including the closing vertex at 2π, and the rotated *left*
endpoints. Every distinct vertex on the circle is exposed, so the boundary
order of their convex hull is angular order. We use its coordinate shoelace
sum as the definition of polygon area. Repeated vertices contribute zero. -/
namespace MOResearchNotes.TurningHull
open MOResearchNotes.TurningCyclicPolygon Filter Topology
open scoped BigOperators

def ends (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | u :: us => (a+u) :: ends (a+u) us

def turns (a t : ℝ) : List ℝ → List ℝ
  | [] => []
  | u :: us => (a+t) :: turns (a+u) t us

def interleaved (a t : ℝ) : List ℝ → List ℝ
  | [] => []
  | u :: us => (a+t) :: (a+u) :: interleaved (a+u) t us

/-- Either endpoint of the angular interval represents the cut vertex. -/
noncomputable def wrap (x : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 (2*Real.pi) then x else
    toIcoMod (show 0 < 2*Real.pi by positivity) 0 x

/-- Sum signed triangle areas along a polygonal boundary, starting at angle a. -/
noncomputable def shoelace (R a : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => edgeArea (vertex R a) (vertex R x) + shoelace R x xs

noncomputable def hullArea (R : ℝ) (us : List ℝ) (t : ℝ) : ℝ :=
  shoelace R 0 ((ends 0 us ++ (turns 0 t us).map wrap).mergeSort (· ≤ ·))

private lemma inter_perm (a t : ℝ) (us : List ℝ) :
    (interleaved a t us).Perm (ends a us ++ turns a t us) := by
  induction us generalizing a with
  | nil => simp [interleaved, ends, turns]
  | cons u us ih =>
    simp only [interleaved, ends, turns, List.cons_append]
    exact ((ih (a+u)).cons (a+u) |>.cons (a+t)).trans
      ((List.Perm.swap _ _ _).trans ((List.perm_middle).symm.cons _))

private lemma inter_bounds (a t : ℝ) (us : List ℝ) (ht : 0 ≤ t)
    (hu : ∀ u ∈ us, t ≤ u) : ∀ z ∈ interleaved a t us, a ≤ z ∧ z ≤ a+us.sum := by
  induction us generalizing a with
  | nil => simp [interleaved]
  | cons u us ih =>
    have htu := hu u (by simp)
    have htail : ∀ v ∈ us, t ≤ v := fun v h => hu v (by simp [h])
    have hn := List.sum_nonneg (fun v hv => ht.trans (htail v hv))
    simp only [interleaved, List.mem_cons, List.sum_cons]
    intro z hz
    rcases hz with rfl|rfl|hz
    · constructor <;> linarith
    · constructor <;> linarith
    · obtain ⟨h₁,h₂⟩ := ih (a+u) htail z hz
      constructor <;> linarith

private lemma inter_sorted (a t : ℝ) (us : List ℝ) (ht : 0 ≤ t)
    (hu : ∀ u ∈ us, t ≤ u) : (interleaved a t us).Pairwise (· ≤ ·) := by
  induction us generalizing a with
  | nil => simp [interleaved]
  | cons u us ih =>
    have htu := hu u (by simp)
    have htail : ∀ v ∈ us, t ≤ v := fun v h => hu v (by simp [h])
    have h := inter_bounds (a+u) t us ht htail
    simp only [interleaved, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by linarith, fun z hz => (by linarith [(h z hz).1])⟩,
      (fun z hz => (h z hz).1), ih _ htail⟩

private lemma sorted_hull (us : List ℝ) (t : ℝ) (hs : us.sum = 2*Real.pi)
    (ht : 0 ≤ t) (hu : ∀ u ∈ us, t ≤ u) :
    (ends 0 us ++ (turns 0 t us).map wrap).mergeSort (· ≤ ·) = interleaved 0 t us := by
  have hw : (turns 0 t us).map wrap = turns 0 t us := by
    conv_rhs => rw [← List.map_id (turns 0 t us)]
    apply List.map_congr_left
    intro x hx
    have him : x ∈ interleaved 0 t us :=
      (inter_perm 0 t us).mem_iff.mpr (List.mem_append_right _ hx)
    have hb := inter_bounds 0 t us ht hu x him
    have hh : x ∈ Set.Icc 0 (2*Real.pi) := ⟨hb.1, by simpa [hs] using hb.2⟩
    simp [wrap,hh]
  rw [hw]
  exact List.eq_of_perm_of_sorted ((List.mergeSort_perm _ _).trans (inter_perm 0 t us).symm)
    (List.sorted_mergeSort' (· ≤ ·) _) (inter_sorted _ _ _ ht hu)

private lemma split_sum (R a t : ℝ) (us : List ℝ) :
    shoelace R a (interleaved a t us) =
      R^2/2*(us.map (fun u => Real.sin t+Real.sin (u-t))).sum := by
  induction us generalizing a with
  | nil => simp [interleaved,shoelace]
  | cons u us ih =>
    simp only [interleaved,shoelace,circle_edge_area, ih, add_sub_cancel_left,
      List.map_cons,List.sum_cons]
    rw [show a+u-(a+t)=u-t by ring]
    ring

noncomputable def A₀ (R : ℝ) (us : List ℝ) :=
  R^2/2*(us.map Real.sin).sum
noncomputable def D (R : ℝ) (us : List ℝ) :=
  R^2/2*(us.map (fun u => 1-Real.cos u)).sum

/-- The area of the angularly sorted union of the two sets of vertices, up to
and including the first time a rotated vertex reaches the next original one. -/
theorem hull_area (R t : ℝ) (us : List ℝ) (hs : us.sum = 2*Real.pi)
    (ht : 0 ≤ t) (hu : ∀ u ∈ us, t ≤ u) :
    hullArea R us t = A₀ R us * Real.cos t + D R us * Real.sin t := by
  rw [hullArea,sorted_hull us t hs ht hu,split_sum]
  unfold A₀ D
  clear hu hs
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons] at *
    rw [Real.sin_sub]
    linear_combination ih

/-- Euclidean squared distance, written in the two Cartesian coordinates. -/
def sqDistance (v w : ℝ × ℝ) : ℝ := (w.1-v.1)^2+(w.2-v.2)^2

/-- Side lengths computed from the actual successive vertex coordinates. -/
noncomputable def squareSides (R a : ℝ) : List ℝ → List ℝ
  | [] => []
  | u :: us => sqDistance (vertex R a) (vertex R (a+u)) :: squareSides R (a+u) us

theorem chord_coordinates (R a u : ℝ) :
    sqDistance (vertex R a) (vertex R (a+u)) = 2*R^2*(1-Real.cos u) := by
  unfold sqDistance vertex
  simp only
  have hc := Real.cos_sub (a+u) a
  rw [add_sub_cancel_left] at hc
  linear_combination (R^2)*(Real.sin_sq_add_cos_sq (a+u)) +
    (R^2)*(Real.sin_sq_add_cos_sq a) + (2*R^2)*hc

theorem D_eq_squared_sides (R a : ℝ) (us : List ℝ) :
    D R us = (squareSides R a us).sum/4 := by
  induction us generalizing a with
  | nil => simp [D,squareSides]
  | cons u us ih =>
    have h := ih (a+u)
    unfold D at *
    simp only [squareSides, List.map_cons,List.sum_cons,chord_coordinates]
    linear_combination h

/-- The area gained per radian at time zero is a quarter of the sum of the
squared Cartesian side lengths of the original cyclic polygon. -/
theorem first_variation (R : ℝ) (us : List ℝ) (hs : us.sum = 2*Real.pi)
    (hu : ∀ u ∈ us, 0 < u) :
    HasDerivWithinAt (hullArea R us) ((squareSides R 0 us).sum/4) (Set.Ioi 0) 0 := by
  have hmin : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ us, ε ≤ u := by
    clear hs
    induction us with
    | nil => exact ⟨1,by norm_num,by simp⟩
    | cons u us ih =>
      obtain ⟨ε,he,huε⟩ := ih (fun v hv => hu v (by simp [hv]))
      refine ⟨min u ε, lt_min (hu u (by simp)) he, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (huε v hv)
  obtain ⟨ε,he,hgap⟩ := hmin
  have hd : HasDerivAt (fun t => A₀ R us * Real.cos t + D R us * Real.sin t) (D R us) 0 := by
    simpa using ((Real.hasDerivAt_cos 0).const_mul (A₀ R us)).add
      ((Real.hasDerivAt_sin 0).const_mul (D R us))
  rw [← D_eq_squared_sides]
  apply hd.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds] with t ht htε
    exact hull_area R t us hs (le_of_lt ht) (fun u h => htε.le.trans (hgap _ h))
  · exact hull_area R 0 us hs le_rfl (fun u h => (hu u h).le)

end MOResearchNotes.TurningHull
