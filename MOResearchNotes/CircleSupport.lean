import MOResearchNotes.TurningHull

/-! # Supporting chords in angular order

The affine determinant is nonnegative on the whole convex hull along a
consecutive chord. Its zero set contains the closed chord segment. -/
namespace MOResearchNotes.CircleSupport
open MOResearchNotes.TurningCyclicPolygon
open Set Real

def orient (p q x : ℝ × ℝ) : ℝ := (q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1)

theorem circle_orientation (R a b c : ℝ) :
    orient (vertex R a) (vertex R b) (vertex R c) =
      4*R^2*sin ((b-a)/2)*sin ((c-a)/2)*sin ((c-b)/2) := by
  let ab := (b+a)/2
  let ac := (c+a)/2
  have E : (c-b)/2=ac-ab := by dsimp [ac,ab];ring
  rw [E,Real.sin_sub]
  dsimp only [orient,vertex]
  simp only [← mul_sub]
  rw [Real.cos_sub_cos,Real.sin_sub_sin,Real.sin_sub_sin,Real.cos_sub_cos]
  dsimp [ab,ac]
  ring

theorem circle_orientation_nonneg (R : ℝ) {a b c : ℝ} (ab : a≤b) (bc : b≤c)
    (period : c≤a+2*π) : 0≤orient (vertex R a) (vertex R b) (vertex R c) := by
  rw [circle_orientation]
  have s (u : ℝ) (hu : 0≤u) (hp : u≤2*π) : 0≤sin (u/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (s _ (by linarith) (by linarith)))
    (s _ (by linarith) (by linarith))) (s _ (by linarith) (by linarith))

theorem circle_orientation_pos {R a b c : ℝ} (radius : R≠0) (ab : a<b) (bc : b<c)
    (period : c<a+2*π) : 0<orient (vertex R a) (vertex R b) (vertex R c) := by
  rw [circle_orientation]
  have s (u : ℝ) (hu : 0<u) (hp : u<2*π) : 0<sin (u/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact mul_pos (mul_pos (mul_pos (by positivity) (s _ (by linarith) (by linarith)))
    (s _ (by linarith) (by linarith))) (s _ (by linarith) (by linarith))

private lemma orient_cyclic (p q x : ℝ × ℝ) : orient p q x = orient x p q := by
  dsimp [orient];ring

private lemma orient_affine (p q x y : ℝ × ℝ) {u v : ℝ} (h : u+v=1) :
    orient p q (u • x + v • y)=u*orient p q x+v*orient p q y := by
  simp only [orient,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination ((q.1-p.1)*p.2-(q.2-p.2)*p.1)*h

theorem halfplane_convex (p q : ℝ × ℝ) : Convex ℝ {x | 0 ≤ orient p q x} := by
  intro x hx y hy u v hu hv h
  change 0 ≤ orient p q (u • x + v • y)
  rw [orient_affine _ _ _ _ h]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

private lemma segment_line (p q : ℝ × ℝ) :
    segment ℝ p q ⊆ {x | orient p q x=0} := by
  rintro x ⟨u,v,_,_,uv,rfl⟩
  change orient p q (u • p + v • q)=0
  rw [orient_affine _ _ _ _ uv]
  unfold orient;ring

/-- A consecutive chord, including both endpoints, lies in the convex hull.
The hull is contained in its closed left half-plane and the chord in its
zero line. The set may have infinitely many vertices. -/
theorem consecutive_support (R cut : ℝ) {angles : Set ℝ} {a b : ℝ}
    (span : angles ⊆ Icc cut (cut+2*π)) (ha : a∈angles) (hb : b∈angles)
    (ab : a≤b) (next : ∀ t∈angles, t≤a ∨ b≤t) :
    let p := vertex R a; let q := vertex R b; let S := vertex R '' angles
    convexHull ℝ S ⊆ {x | 0≤orient p q x} ∧
      segment ℝ p q ⊆ convexHull ℝ S ∩ {x | orient p q x=0} := by
  dsimp only
  constructor
  · apply convexHull_min _ (halfplane_convex _ _)
    rintro _ ⟨t,ht,rfl⟩
    change 0 ≤ orient _ _ _
    rcases next t ht with h|h
    · rw [orient_cyclic]
      exact circle_orientation_nonneg R h ab (by have := (span ht).1; have := (span hb).2;linarith)
    · exact circle_orientation_nonneg R ab h (by have := (span ha).1; have := (span ht).2;linarith)
  · exact subset_inter (segment_subset_convexHull ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩) (segment_line _ _)

/-- Adjacent entries in any angularly sorted vertex list satisfy the support
theorem, so it applies in particular to the boundary list used by shoelace. -/
theorem sorted_edge (R cut : ℝ) (before after : List ℝ) (a b : ℝ)
    (sorted : (before ++ a :: b :: after).Pairwise (· ≤ ·))
    (span : ∀ t ∈ before ++ a :: b :: after, t ∈ Icc cut (cut+2*π)) :
    let S := vertex R '' {t | t∈before ++ a :: b :: after}
    convexHull ℝ S ⊆ {x | 0≤orient (vertex R a) (vertex R b) x} ∧
      segment ℝ (vertex R a) (vertex R b) ⊆ convexHull ℝ S ∩
        {x | orient (vertex R a) (vertex R b) x=0} := by
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp sorted
  obtain ⟨ale,btail⟩ := List.pairwise_cons.mp tail
  have ble := (List.pairwise_cons.mp btail).1
  apply consecutive_support R cut (angles := {t | t∈before ++ a :: b :: after})
    (fun _ ht=>span _ ht) (by simp) (by simp) (ale b (by simp))
  intro t ht
  change t ∈ before ++ a :: b :: after at ht
  rcases List.mem_append.mp ht with h|h
  · exact Or.inl (cross t h a (by simp))
  · rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl le_rfl
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr le_rfl
      · exact Or.inr (ble t h)

open MOResearchNotes.TurningHull

/-- Prepending zero includes the initial edge in the recursive shoelace sum. -/
noncomputable def boundaryList (us : List ℝ) (t : ℝ) : List ℝ :=
  0 :: (ends 0 us ++ (turns 0 t us).map wrap).mergeSort (· ≤ ·)

noncomputable def vertexCloud (R : ℝ) (us : List ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  vertex R '' {x | x∈0 :: (ends 0 us ++ turns 0 t us)}

private lemma wrap_vertex (R x : ℝ) : vertex R (wrap x) = vertex R x := by
  unfold wrap
  split_ifs with h
  · rfl
  · rw [←self_sub_toIcoDiv_zsmul]
    simp [vertex,zsmul_eq_mul,Real.cos_sub_int_mul_two_pi,Real.sin_sub_int_mul_two_pi]

private lemma ends_bounded (us : List ℝ) (u : ℝ) (pos : ∀j∈us,0≤j) :
    ∀ x∈ends u us, x∈Icc u (u+us.sum) := by
  induction us generalizing u with
  | nil => simp [ends]
  | cons j js ih =>
    have hj := pos j (by simp)
    have rest : ∀ x∈js,0≤x := fun x hx => pos x (by simp [hx])
    have hn := List.sum_nonneg rest
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · simp only [mem_Icc,List.sum_cons];constructor <;> linarith
    · have h := ih (u+j) rest x hx
      simp only [mem_Icc,List.sum_cons] at *;constructor <;> linarith

private lemma cloud_rep (R : ℝ) (us : List ℝ) (t : ℝ) :
    vertex R '' {x | x∈boundaryList us t} = vertexCloud R us t := by
  ext p
  simp only [boundaryList,vertexCloud,mem_image,mem_setOf_eq,List.mem_cons,
    List.mem_mergeSort,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    rcases h with rfl|h|⟨y,hy,rfl⟩
    · exact ⟨0,.inl rfl,rfl⟩
    · exact ⟨x,.inr (.inl h),rfl⟩
    · exact ⟨y,.inr (.inr hy),(wrap_vertex R y).symm⟩
  · rintro ⟨x,h,rfl⟩
    rcases h with rfl|h|h
    · exact ⟨0,.inl rfl,rfl⟩
    · exact ⟨x,.inr (.inl h),rfl⟩
    · exact ⟨wrap x,.inr (.inr ⟨x,h,rfl⟩),wrap_vertex R x⟩

/-- Every edge actually traversed by `TurningHull.hullArea` supports the
convex hull of the original and rotated circle vertices, for every turn. -/
theorem shoelace_edge_support (R t : ℝ) (us : List ℝ)
    (period : us.sum=2*π) (pos : ∀ j∈us,0≤j)
    {before after : List ℝ} {a b : ℝ} (edge : boundaryList us t=before ++ a::b::after) :
    convexHull ℝ (vertexCloud R us t) ⊆ {x | 0≤orient (vertex R a) (vertex R b) x} ∧
      segment ℝ (vertex R a) (vertex R b) ⊆ convexHull ℝ (vertexCloud R us t) ∩
        {x | orient (vertex R a) (vertex R b) x=0} := by
  have bounded : ∀ x∈boundaryList us t, x∈Icc 0 (2*π) := by
    intro x hx
    simp only [boundaryList,List.mem_cons,List.mem_mergeSort,List.mem_append,List.mem_map] at hx
    rcases hx with rfl|h|⟨y,_,rfl⟩
    · exact ⟨le_rfl,by positivity⟩
    · simpa [period] using ends_bounded us 0 pos x h
    · dsimp [wrap];split_ifs with h
      · exact h
      · exact Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
  have sorted : (boundaryList us t).Pairwise (·≤·) := by
    apply List.pairwise_cons.mpr
    exact ⟨fun x hx => (bounded x (List.mem_cons_of_mem _ hx)).1,List.sorted_mergeSort' _ _⟩
  have h := sorted_edge R 0 before after a b (edge ▸ sorted)
    (fun x hx => by simpa using bounded x (edge ▸ hx))
  rw [←edge] at h
  simpa only [cloud_rep] using h

end MOResearchNotes.CircleSupport
