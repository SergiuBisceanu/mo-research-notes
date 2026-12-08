import MOResearchNotes.SixProductsWallOrders

/-! The stabilizer of a forward point in the tetrahedral chamber is generated
by the reflections in its zero coordinates. The proof uses small integral
perturbations of large multiples of the point. -/

namespace MOResearchNotes.SixProducts.Groups

def zeroFaces (x : Point) : Finset (Fin 4) := Finset.univ.filter fun i => x i = 0

def wallSubgroup (x : Point) : Subgroup Maps :=
  Subgroup.closure (R '' (zeroFaces x : Set (Fin 4)))

def chamberStabilizer (x : Point) : Subgroup Maps := W ⊓ MulAction.stabilizer Maps x

private theorem wall_mem {x : Point} {i : Fin 4} (hi : x i = 0) : R i ∈ wallSubgroup x :=
  Subgroup.subset_closure ⟨i,by simpa [zeroFaces] using hi,rfl⟩

private theorem walls_fix (x : Point) : wallSubgroup x ≤ chamberStabilizer x := by
  apply (Subgroup.closure_le (K := _)).mpr
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨Subgroup.subset_closure ⟨i,rfl⟩, ?_⟩
  change reflect i x = x
  have he : x i = 0 := by simpa [zeroFaces] using hi
  funext j
  by_cases h : i = j <;> simp_all [reflect]

private def perturb (m : ℤ) (x v : Point) : Point := fun i => m*x i + v i

private theorem linear {g : Maps} (hg : g ∈ W) :
    ∀ m x v, g (perturb m x v) = perturb m (g x) (g v) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    intro m x v
    funext j
    by_cases h : i = j <;> simp [R,reflect,perturb,h] <;> ring
  | one => exact fun _ _ _ => rfl
  | mul g h _ _ ig ih =>
    intro m x v
    change g (h _) = _
    rw [ih,ig]
    rfl
  | inv g _ ih =>
    intro m x v
    apply g.injective
    simp [ih]

private theorem common_dilate (x u v : Point) :
    ∃ m : ℤ, 0 < m ∧ ∀ i, 0 < x i →
      0 < perturb m x u i ∧ 0 < perturb m x v i := by
  let k := ∑ i : Fin 4, (|u i| + |v i|)
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨k+1,by omega,?_⟩
  intro i hi
  have h := Finset.single_le_sum (f := fun j : Fin 4 => |u j|+|v j|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  change |u i|+|v i| ≤ k at h
  have bound : k+1 ≤ (k+1)*x i := by
    simpa using mul_le_mul_of_nonneg_left (show 1 ≤ x i by omega) (show 0 ≤ k+1 by omega)
  dsimp [perturb]
  constructor <;> linarith [neg_abs_le (u i),neg_abs_le (v i),abs_nonneg (u i),abs_nonneg (v i)]

private theorem strict_forward {x : Point} (hx : ∀ i, 0 < x i) : Forward x := by
  have ha := hx 0
  have hb := hx 1
  have hc := hx 2
  have hd := hx 3
  constructor <;> dsimp only [height,products] <;> positivity

private theorem equal_in_chamber {x : Point} (hf : Forward x) (hc : Chamber x) {g : Maps}
    (hg : g ∈ W) (hc' : Chamber (g x)) : g x = x := by
  obtain ⟨_,_,hu⟩ := unique_orbit_representative x hf
  exact (hu _ ⟨orbit_of_mem hg _,hc'⟩).trans (hu _ ⟨.refl,hc⟩).symm

/-- A reflection-group element fixing an interior point acts trivially on every
integral quadruple, by perturbing a sufficiently large multiple of that point. -/
theorem interior_fix {x : Point} (hx : ∀ i, 0 < x i) {g : Maps}
    (hg : g ∈ W) (hfix : g x = x) : g = 1 := by
  apply Equiv.ext
  intro v
  obtain ⟨m,_,hm⟩ := common_dilate x v (g v)
  have he := linear hg m x v
  rw [hfix] at he
  have hy : ∀ i, 0 < perturb m x v i := fun i => (hm i (hx i)).1
  have hz : Chamber (g (perturb m x v)) := by
    rw [he]; exact fun i => (hm i (hx i)).2.le
  have eq := equal_in_chamber (strict_forward hy) (fun i => (hy i).le) hg hz
  rw [he] at eq
  funext i
  exact add_left_cancel (congrFun eq i)

private theorem third_coordinate {x : Point} (hf : Forward x) {i j k : Fin 4}
    (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) (hk : x k = 0) : k = i ∨ k = j := by
  have hpos := hf.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [products,Fin.isValue]

private theorem fold_two {x : Point} {i j : Fin 4} (hi : x i = 0) (hj : x j = 0)
    (hij : i ≠ j) (v : Point) :
    ∃ h ∈ wallSubgroup x, 0 ≤ h v i ∧ 0 ≤ h v j := by
  have ri := wall_mem hi
  have rj := wall_mem hj
  by_cases u : 0 ≤ v i
  · by_cases w : 0 ≤ v j
    · exact ⟨1, (wallSubgroup x).one_mem, u, w⟩
    · by_cases t : 0 ≤ v i + v j
      · exact ⟨R j,rj, by simp [R,reflect,hij.symm]; omega, by simp [R,reflect]; omega⟩
      · refine ⟨R i * R j, (wallSubgroup x).mul_mem ri rj, ?_, ?_⟩ <;>
          simp [R,reflect,Equiv.Perm.mul_apply,hij,hij.symm] <;> omega
  · by_cases w : 0 ≤ v j
    · by_cases t : 0 ≤ v i + v j
      · exact ⟨R i,ri, by simp [R,reflect]; omega, by simp [R,reflect,hij]; omega⟩
      · refine ⟨R j * R i, (wallSubgroup x).mul_mem rj ri, ?_, ?_⟩ <;>
          simp [R,reflect,Equiv.Perm.mul_apply,hij,hij.symm] <;> omega
    · refine ⟨R i * R j * R i, (wallSubgroup x).mul_mem ((wallSubgroup x).mul_mem ri rj) ri,
        ?_,?_⟩ <;> simp [R,reflect,Equiv.Perm.mul_apply,hij,hij.symm] <;> omega

private theorem fold_walls {x : Point} (hf : Forward x) (v : Point) :
    ∃ h ∈ wallSubgroup x, ∀ i, x i = 0 → 0 ≤ h v i := by
  by_cases h₁ : ∃ i, x i = 0
  · obtain ⟨i,hi⟩ := h₁
    by_cases h₂ : ∃ j, i ≠ j ∧ x j = 0
    · obtain ⟨j,hij,hj⟩ := h₂
      obtain ⟨h,hh,hu,hv⟩ := fold_two hi hj hij v
      refine ⟨h,hh,?_⟩
      intro k hk
      rcases third_coordinate hf hij hi hj hk with rfl | rfl <;> assumption
    · have onlyZero (k : Fin 4) (hk : x k = 0) : i = k := by
        by_contra hn; exact h₂ ⟨k,hn,hk⟩
      by_cases good : 0 ≤ v i
      · exact ⟨1, (wallSubgroup x).one_mem, fun k hk => onlyZero k hk ▸ good⟩
      · refine ⟨R i, wall_mem hi, ?_⟩
        intro k hk
        have := onlyZero k hk
        subst k
        simp [R,reflect]; omega
  · exact ⟨1, (wallSubgroup x).one_mem, fun i hi => False.elim (h₁ ⟨i,hi⟩)⟩

/-- Every symmetry fixing a point of the closed chamber is a product of the
reflections in the walls that contain it. -/
theorem stabilizer_eq_walls {x : Point} (hf : Forward x) (hc : Chamber x) :
    chamberStabilizer x = wallSubgroup x := by
  refine le_antisymm ?_ (walls_fix x)
  intro g hg
  obtain ⟨gw,gx⟩ := hg
  change g x = x at gx
  let v : Point := fun _ => 1
  obtain ⟨h,hh,hu⟩ := fold_walls hf (g v)
  obtain ⟨hw,hx⟩ := walls_fix x hh
  change h x = x at hx
  have fw := W.mul_mem hw gw
  obtain ⟨m,hm,hmx⟩ := common_dilate x v ((h*g) v)
  have eq := linear fw m x v
  rw [show (h*g) x = x by change h (g x) = x; rw [gx,hx]] at eq
  have hy : ∀ i, 0 < perturb m x v i := by
    intro i
    dsimp [perturb,v]
    linarith [mul_nonneg hm.le (hc i)]
  have hz : Chamber ((h*g) (perturb m x v)) := by
    rw [eq]
    intro i
    by_cases hi : x i = 0
    · simpa [perturb,hi] using hu i hi
    · exact (hmx i (lt_of_le_of_ne (hc i) (Ne.symm hi))).2.le
  have hfix := equal_in_chamber (strict_forward hy) (fun i => (hy i).le) fw hz
  have one := interior_fix hy fw hfix
  have hg' : g = h⁻¹ := eq_inv_of_mul_eq_one_right one
  rw [hg']; exact (wallSubgroup x).inv_mem hh

/-- The order is 1 in the interior, 2 on a face and 6 on an edge. -/
theorem chamber_stabilizer_order {x : Point} (hf : Forward x) (hc : Chamber x) :
    Nat.card (chamberStabilizer x) = ((zeroFaces x).card+1).factorial := by
  classical
  rw [stabilizer_eq_walls hf hc, wallSubgroup]
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i,hi⟩ := he
    by_cases h₂ : ∃ j, i ≠ j ∧ x j = 0
    · obtain ⟨j,hij,hj⟩ := h₂
      have hz : zeroFaces x = {i,j} := by
        ext k
        simp only [zeroFaces,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton]
        exact ⟨third_coordinate hf hij hi hj, fun h => h.elim (fun e => e ▸ hi) (fun e => e ▸ hj)⟩
      simp [hz,hij,Set.image_pair,two_wall_order i j hij]; decide
    · have hz : zeroFaces x = {i} := by
        ext k
        simp only [zeroFaces,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hk; by_contra hn; exact h₂ ⟨k,Ne.symm hn,hk⟩
        · rintro rfl; exact hi
      simp [hz,one_wall_order]
  · have hz : zeroFaces x = ∅ := by
      ext k
      simp [zeroFaces]
      exact fun hk => he ⟨k,hk⟩
    simp [hz]

end MOResearchNotes.SixProducts.Groups
