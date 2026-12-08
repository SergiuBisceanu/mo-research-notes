import Mathlib

/-!
# Integral reduction in the tetrahedral chamber

A negative coordinate may be reflected. Every sequence of such choices ends in
the same chamber point. The proof uses the braid relation and integer height.
-/

namespace MOResearchNotes.SixProducts

abbrev Point := Fin 4 → ℤ

def height (x : Point) := x 0 + x 1 + x 2 + x 3

def products (x : Point) :=
  x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3

/-- The diagonal entries and norm of the off-diagonal entry give the six products. -/
theorem hermitian_determinant (x : Point) :
    (x 0 + x 1 + x 2) * (x 0 + x 1 + x 3) -
      (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) = products x := by unfold products; ring

/-- An integral binary Hermitian form over the Eisenstein integers has two
integer diagonals and an off-diagonal entry u − vω. -/
structure HermitianCoefficients where
  left : ℤ
  right : ℤ
  u : ℤ
  v : ℤ

def hermitianCoordinates : Point ≃ HermitianCoefficients where
  toFun x := ⟨x 0 + x 1 + x 2, x 0 + x 1 + x 3, x 0, x 1⟩
  invFun F := ![F.u, F.v, F.left - F.u - F.v, F.right - F.u - F.v]
  left_inv x := by
    funext i
    fin_cases i <;> simp <;> ring
  right_inv F := by cases F; simp

def HermitianCoefficients.det (F : HermitianCoefficients) :=
  F.left * F.right - (F.u^2 + F.u*F.v + F.v^2)

theorem coordinates_det (x : Point) : (hermitianCoordinates x).det = products x :=
  hermitian_determinant x

def reflect (i : Fin 4) (x : Point) : Point :=
  fun j => if i = j then -x i else x j + x i

theorem reflect_twice (i : Fin 4) (x : Point) : reflect i (reflect i x) = x := by
  funext j
  by_cases h : i = j
  · subst j; simp [reflect]
  · simp [reflect, h]

private theorem cases_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i

theorem reflect_height (i : Fin 4) (x : Point) :
    height (reflect i x) = height x + x i := by
  rcases cases_four i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [height, reflect] <;> ring

theorem reflect_products (i : Fin 4) (x : Point) : products (reflect i x) = products x := by
  rcases cases_four i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [products, reflect] <;> ring

theorem reflect_braid {i j : Fin 4} (h : i ≠ j) (x : Point) :
    reflect i (reflect j (reflect i x)) = reflect j (reflect i (reflect j x)) := by
  funext k
  rcases eq_or_ne i k with rfl | hi
  · simp [reflect,h,Ne.symm h]
  rcases eq_or_ne j k with rfl | hj
  · simp [reflect,h,Ne.symm h]
  · simp [reflect,h,Ne.symm h,hi,hj]; ring

def Forward (x : Point) := 0 < height x ∧ 0 < products x

/-- Sylvester's inequalities in the Hermitian coordinates select exactly the
future cone, including integral points outside the chamber. -/
theorem forward_iff_hermitian (x : Point) :
    Forward x ↔ 0 < (hermitianCoordinates x).left ∧ 0 < (hermitianCoordinates x).det := by
  rw [coordinates_det]
  have hid : (height x)^2 = 2 * products x + x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
    unfold height products; ring
  change (0 < height x ∧ 0 < products x) ↔ (0 < x 0 + x 1 + x 2 ∧ 0 < products x)
  have he : x 0 + x 1 + x 2 = height x - x 3 := by unfold height; ring
  rw [he]
  constructor
  · rintro ⟨hh,hp⟩
    refine ⟨?_,hp⟩
    by_contra! h
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      mul_nonneg (by omega : 0 ≤ x 3 - height x) (by omega : 0 ≤ x 3 + height x)]
  · rintro ⟨hl,hp⟩
    refine ⟨?_,hp⟩
    by_contra! h
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
      mul_nonneg (by omega : 0 ≤ height x - x 3) (by omega : 0 ≤ -height x - x 3)]

def Chamber (x : Point) := ∀ i, 0 ≤ x i

def Step (x y : Point) : Prop := ∃ i, x i < 0 ∧ y = reflect i x

abbrev Path := Relation.ReflTransGen Step

theorem reflect_forward (i : Fin 4) {x : Point} (hx : Forward x) :
    Forward (reflect i x) := by
  obtain ⟨hh,hp⟩ := hx
  refine ⟨?_, by rwa [reflect_products]⟩
  rw [reflect_height]
  have hid : (height x)^2 = 2 * products x + x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
    unfold height products; ring
  have hsq : (x i)^2 < (height x)^2 := by
    rcases cases_four i with rfl | rfl | rfl | rfl <;> linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  by_contra! h
  nlinarith [mul_nonneg (by omega : 0 ≤ -x i - height x) (by omega : 0 ≤ -x i + height x)]

private theorem step_forward {x y : Point} (s : Step x y) (hx : Forward x) : Forward y := by
  rcases s with ⟨i,_,rfl⟩; exact reflect_forward i hx

private theorem path_forward {x y : Point} (p : Path x y) (hx : Forward x) : Forward y := by
  induction p with
  | refl => exact hx
  | tail _ s ih => exact step_forward s ih

private theorem step_decreases {x y : Point} (s : Step x y) (hx : Forward x) :
    (height y).toNat < (height x).toNat := by
  obtain ⟨i,hi,rfl⟩ := s
  have hr := (reflect_forward i hx).1
  rw [reflect_height] at *
  omega

/-- At competing negative coordinates, both three-reflection strings descend. -/
theorem local_diamond {x y z : Point} (hy : Step x y) (hz : Step x z) :
    ∃ w, Path y w ∧ Path z w := by
  obtain ⟨i,hi,rfl⟩ := hy
  obtain ⟨j,hj,rfl⟩ := hz
  by_cases h : i = j
  · subst j; exact ⟨_, .refl, .refl⟩
  have chain (k l : Fin 4) (hkl : k ≠ l) (hk : x k < 0) (hl : x l < 0) :
      Path (reflect k x) (reflect k (reflect l (reflect k x))) := by
    apply Relation.ReflTransGen.tail (Relation.ReflTransGen.single (r := Step) ⟨l, ?_, rfl⟩)
    · exact ⟨k, by simp [reflect,hkl,Ne.symm hkl]; omega, rfl⟩
    · simp [reflect,hkl]; omega
  exact ⟨_, chain i j h hi hj, reflect_braid h x ▸ chain j i (Ne.symm h) hj hi⟩

private theorem exists_endpoint (x : Point) (hx : Forward x) : ∃ y, Path x y ∧ Chamber y := by
  by_cases h : Chamber x
  · exact ⟨x,.refl,h⟩
  · obtain ⟨i,hi⟩ : ∃ i, x i < 0 := by simpa [Chamber] using h
    have hs : Step x (reflect i x) := ⟨i,hi,rfl⟩
    obtain ⟨z,hz,hc⟩ := exists_endpoint (reflect i x) (reflect_forward i hx)
    exact ⟨z,hz.head hs,hc⟩
termination_by (height x).toNat
decreasing_by exact step_decreases hs hx

/-- The choice of which negative entry to reflect never changes the answer. -/
theorem endpoint_unique (x : Point) (hx : Forward x) {u v : Point}
    (hu : Path x u) (hv : Path x v) (cu : Chamber u) (cv : Chamber v) : u = v := by
  rcases hu.cases_head with rfl | ⟨a,ha,pa⟩
  · rcases hv.cases_head with e | ⟨_,⟨i,hi,_⟩,_⟩
    · exact e
    · exact False.elim ((not_lt_of_ge (cu i)) hi)
  rcases hv.cases_head with rfl | ⟨b,hb,pb⟩
  · obtain ⟨i,hi,_⟩ := ha; exact False.elim ((not_lt_of_ge (cv i)) hi)
  obtain ⟨w,haw,hbw⟩ := local_diamond ha hb
  obtain ⟨z,hwz,cz⟩ := exists_endpoint w (path_forward haw (step_forward ha hx))
  exact (endpoint_unique a (step_forward ha hx) pa (haw.trans hwz) cu cz).trans
    (endpoint_unique b (step_forward hb hx) pb (hbw.trans hwz) cv cz).symm
termination_by (height x).toNat
decreasing_by all_goals first | exact step_decreases ha hx | exact step_decreases hb hx

theorem unique_reduction (x : Point) (hx : Forward x) : ∃! y, Path x y ∧ Chamber y := by
  obtain ⟨y,hy,cy⟩ := exists_endpoint x hx
  exact ⟨y,⟨hy,cy⟩,fun _ hz => endpoint_unique x hx hz.1 hy hz.2 cy⟩

/-- Orbit paths may use any of the four reflections in either direction. -/
abbrev OrbitPath := Relation.ReflTransGen (fun x y : Point => ∃ i, y = reflect i x)

private theorem reflect_endpoint (x : Point) (hx : Forward x) (i : Fin 4) {u v : Point}
    (hu : Path x u) (hv : Path (reflect i x) v) (cu : Chamber u) (cv : Chamber v) : u = v := by
  rcases lt_trichotomy (x i) 0 with hi | hi | hi
  · exact endpoint_unique x hx hu (hv.head ⟨i,hi,rfl⟩) cu cv
  · have eq : reflect i x = x := by funext j; by_cases e : i = j <;> simp_all [reflect]
    rw [eq] at hv; exact endpoint_unique x hx hu hv cu cv
  · have back : Step (reflect i x) x := ⟨i, by simpa [reflect] using hi, (reflect_twice i x).symm⟩
    exact endpoint_unique _ (reflect_forward i hx) (hu.head back) hv cu cv

/-- Exactly one point of the entire reflection orbit lies in the closed chamber. -/
theorem unique_orbit_representative (x : Point) (hx : Forward x) :
    ∃! y, OrbitPath x y ∧ Chamber y := by
  obtain ⟨u,hu,cu⟩ := exists_endpoint x hx
  have invariant {y : Point} (p : OrbitPath x y) :
      Forward y ∧ ∃ q, Path y q ∧ Chamber q ∧ q = u := by
    induction p with
    | refl => exact ⟨hx,u,hu,cu,rfl⟩
    | tail _ s ih =>
      obtain ⟨i,rfl⟩ := s
      obtain ⟨hy,_,hpu,hcu,rfl⟩ := ih
      have hy' := reflect_forward i hy
      obtain ⟨v,hv,cv⟩ := exists_endpoint _ hy'
      exact ⟨hy',v,hv,cv,(reflect_endpoint _ hy i hpu hv hcu cv).symm⟩
  refine ⟨u,⟨hu.mono (fun _ _ ⟨i,_,e⟩ => ⟨i,e⟩),cu⟩,?_⟩
  rintro y ⟨p,cy⟩
  obtain ⟨hy,v,hv,cv,rfl⟩ := invariant p
  exact endpoint_unique y hy .refl hv cy cv

end MOResearchNotes.SixProducts
