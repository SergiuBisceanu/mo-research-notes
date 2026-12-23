import ShortGroups.RankOne

/-!
The rank reduction argument uses alternating products of triangular subgroups.
Compare Vavilov, Smolensky and Sury, *Unitriangular factorisations of Chevalley
groups*, §7. Here the number of factors is arbitrary, and the argument uses only
the Steinberg relations and finiteness of the opposite pairs.
-/

namespace ShortGroups.Steinberg

open Subgroup
open scoped Pointwise

variable {n : ℕ} {R G : Type*} [Ring R] [Group G]

section Products

private theorem powers_finite {S : Set G} (h : S.Finite) (m : ℕ) : (S ^ m).Finite := by
  induction m with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ m ih => rw [pow_succ]; exact ih.mul h

private theorem one_pair (U L : Subgroup G) : (1 : G) ∈ (U : Set G) * (L : Set G) :=
  Set.subset_mul_left _ L.one_mem U.one_mem

private theorem pair_power (U L : Subgroup G) (m : ℕ) :
    ((U : Set G) * (L : Set G)) ^ m ⊆ (↑(U ⊔ L) : Set G) := by
  induction m with
  | zero =>
    rw [pow_zero]
    rintro g (rfl : g = 1)
    exact one_mem _
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨x,hx,_,⟨u,hu,l,hl,rfl⟩,rfl⟩
    exact (U ⊔ L).mul_mem (ih hx) ((U ⊔ L).mul_mem (mem_sup_left hu) (mem_sup_right hl))

private theorem exists_power (U L : Subgroup G) (x : ↥(U ⊔ L)) :
    ∃ m : ℕ, x.val ∈ ((U : Set G) * (L : Set G)) ^ m := by
  have hh : ∀ a ∈ (U : Set G) ∪ (L : Set G), a ∈ (U : Set G) * (L : Set G) := by
    rintro a (h|h)
    · exact Set.subset_mul_left _ L.one_mem h
    · exact Set.subset_mul_right _ U.one_mem h
  obtain ⟨x,h⟩ := x
  change ∃ m : ℕ, x ∈ ((U : Set G) * (L : Set G)) ^ m
  rw [← Subgroup.closure_eq U, ← Subgroup.closure_eq L, ← closure_union] at h
  induction h using Subgroup.closure_induction_left with
  | one => exact ⟨0,by rw [pow_zero]; exact Set.mem_one.mpr rfl⟩
  | mul_left a ha y _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+1,by rw [pow_succ']; exact Set.mul_mem_mul (hh a ha) hm⟩
  | inv_mul_cancel a ha y _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+1,?_⟩
    rw [pow_succ']
    apply Set.mul_mem_mul _ hm
    exact hh _ (ha.imp (fun h => U.inv_mem h) (fun h => L.inv_mem h))

private theorem pair_bound (U L : Subgroup G) (h : (↑(U ⊔ L) : Set G).Finite) :
    ∃ b : ℕ, ∀ m ≥ b, ((U : Set G) * (L : Set G)) ^ m = ↑(U ⊔ L) := by
  haveI : Finite ↥(U ⊔ L) := Set.finite_coe_iff.mpr h
  choose len hlen using exists_power U L
  obtain ⟨b,hb⟩ := (Set.finite_range len).bddAbove
  refine ⟨b,fun m hm => Set.Subset.antisymm (pair_power U L m) ?_⟩
  intro x hx
  let y : ↥(U ⊔ L) := ⟨x,hx⟩
  exact Set.pow_subset_pow Set.Subset.rfl (one_pair U L) ((hb (Set.mem_range_self y)).trans hm)
    (hlen y)

private theorem collect (V W U L : Subgroup G) (hu : U ≤ V.normalizer)
    (hv : U ≤ W.normalizer) (hl : L ≤ V.normalizer) (hw : L ≤ W.normalizer)
    (m : ℕ) (hm : ((U : Set G) * (L : Set G)) ^ m = ↑(U ⊔ L)) :
    let Z := ((↑(V ⊔ U) : Set G) * (↑(W ⊔ L) : Set G)) ^ m
    (↑(U ⊔ L) : Set G) * Z ⊆ Z := by
  have uW : Commute (U : Set G) (W : Set G) := set_mul_normalizer_comm _ _ hv
  have uV : Commute (U : Set G) (V : Set G) := set_mul_normalizer_comm _ _ hu
  have lW : Commute (L : Set G) (W : Set G) := set_mul_normalizer_comm _ _ hw
  have lV : Commute (L : Set G) (V : Set G) := set_mul_normalizer_comm _ _ hl
  have c := (uV.mul_right uW).mul_left (lV.mul_right lW)
  have rearrange : (↑(V ⊔ U) : Set G) * (↑(W ⊔ L) : Set G) =
      ((U : Set G) * (L : Set G)) * ((V : Set G) * (W : Set G)) := by
    rw [coe_mul_of_right_le_normalizer_left _ _ hu, coe_mul_of_right_le_normalizer_left _ _ hw,
      c.eq, mul_assoc, ← mul_assoc (U : Set G), uW.eq, mul_assoc, mul_assoc]
  dsimp only
  rw [rearrange, c.mul_pow, hm, ← mul_assoc]
  exact Set.mul_subset_mul_right (Set.mul_subset_iff.mpr
    (fun _ hx _ hy => (U ⊔ L).mul_mem hx hy))

end Products

section Adjacent

private def asc (i : Fin n) : ℕ := i.val
private def desc (i : Fin n) : ℕ := n - i.val

/-- Collapse the two adjacent coordinates into a single weight. -/
private def foldAt (p : Root n) (i : Fin n) : ℕ :=
  if i = p.col then p.row.val else i.val

private def foldRev (p : Root n) (i : Fin n) : ℕ := n - foldAt p i

private theorem split_up (p : Root n) (hp : p.row.val + 1 = p.col.val) :
    rising asc = rising (foldAt p) ∪ {p} := by
  ext q
  change q.row.val < q.col.val ↔ foldAt p q.row < foldAt p q.col ∨ q = p
  by_cases h : q = p
  · subst q; simp only [or_true, iff_true]; omega
  have h' : q.row ≠ p.row ∨ q.col ≠ p.col := by
    by_contra! h'
    exact h (by cases q; cases p; simp_all)
  rw [or_iff_left h]
  unfold foldAt
  split <;> split <;> omega

private theorem split_down (p : Root n) (hp : p.row.val + 1 = p.col.val) :
    rising desc = rising (foldRev p) ∪ {p.swap} := by
  ext q
  have eq : q = p.swap ↔ q.swap = p := by
    constructor
    · rintro rfl; rfl
    · intro h; exact congrArg Root.swap h
  have h := Set.ext_iff.mp (split_up p hp) q.swap
  change q.col.val < q.row.val ↔ foldAt p q.col < foldAt p q.row ∨ q.swap = p at h
  change n - q.row.val < n - q.col.val ↔ n - foldAt p q.row < n - foldAt p q.col ∨ q = p.swap
  rw [eq]
  have hs (i : Fin n) : foldAt p i < n := by unfold foldAt; split <;> omega
  have rev (a b : ℕ) (ha : a < n) (hb : b < n) : n - a < n - b ↔ b < a := by omega
  rw [rev _ _ q.row.isLt q.col.isLt, rev _ _ (hs q.row) (hs q.col)]
  exact h

variable (f : Family n R G)

private theorem pair_stable (p : Root n) (hp : p.row.val + 1 = p.col.val)
    (m : ℕ) (hm : ((f.groupOn {p} : Set G) * (f.groupOn {p.swap} : Set G)) ^ m =
      (f.groupOn (pair p) : Set G)) :
    let Z := ((f.groupOn (rising asc) : Set G) * (f.groupOn (rising desc) : Set G)) ^ m
    (f.groupOn (pair p) : Set G) * Z ⊆ Z := by
  have h : foldAt p p.row = foldAt p p.col := by simp [foldAt, p.ne]
  have h' : foldRev p p.row = foldRev p p.col := congrArg (n - ·) h
  dsimp only
  rw [split_up p hp, split_down p hp, f.on_union, f.on_union, pair, f.on_union]
  rw [pair, f.on_union] at hm
  exact collect _ _ _ _
    (f.normalizes_rising (Set.singleton_subset_iff.mpr h))
    (f.normalizes_rising (Set.singleton_subset_iff.mpr h'))
    (f.normalizes_rising (Set.singleton_subset_iff.mpr h.symm))
    (f.normalizes_rising (Set.singleton_subset_iff.mpr h'.symm)) m hm

theorem adjacent_generate {K : Subgroup G}
    (h : ∀ p : Root n, p.row.val + 1 = p.col.val → f.groupOn (pair p) ≤ K) :
    f.groupOn Set.univ ≤ K := by
  have aux : ∀ m : ℕ, ∀ i j : Fin n, ∀ ij : i ≠ j, i.val ≤ j.val + m →
      j.val ≤ i.val + m → ∀ a, f.x ⟨i,j,ij⟩ a ∈ K := by
    intro m
    induction m with
    | zero => intro i j ij hi hj a; omega
    | succ m ih =>
      intro i j ij hi hj a
      by_cases up : i.val + 1 = j.val
      · exact h ⟨i,j,ij⟩ up (f.root_mem (Or.inl rfl) a)
      by_cases down : j.val + 1 = i.val
      · exact h ⟨j,i,ij.symm⟩ down (f.root_mem (Or.inr rfl) a)
      obtain ⟨k,ik,kj,l₁,l₂,l₃,l₄⟩ : ∃ k : Fin n, i ≠ k ∧ k ≠ j ∧
          i.val ≤ k.val + m ∧ k.val ≤ i.val + m ∧ k.val ≤ j.val + m ∧ j.val ≤ k.val + m := by
        rcases lt_or_gt_of_ne ij with hi' | hi'
        · refine ⟨⟨i.val + 1,by omega⟩, ?_⟩; simp only [ne_eq, Fin.ext_iff]; omega
        · refine ⟨⟨j.val + 1,by omega⟩, ?_⟩; simp only [ne_eq, Fin.ext_iff]; omega
      exact f.join ij a (ih i k ik l₁ l₂ a) (ih k j kj l₃ l₄ 1)
  exact f.on_le fun ⟨i,j,ij⟩ _ => aux n i j ij (by omega) (by omega)

end Adjacent

private def fixLeft (Z : Set G) : Subgroup G where
  carrier := {g | (∀ z ∈ Z, g * z ∈ Z) ∧ (∀ z ∈ Z, g⁻¹ * z ∈ Z)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor
    · intro z hz; rw [mul_assoc]; exact hx _ (hy _ hz)
    · intro z hz; rw [mul_inv_rev, mul_assoc]; exact hy' _ (hx' _ hz)
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx', by rw [inv_inv]; exact hx⟩

private theorem stable_le {K : Subgroup G} {Z : Set G} (h : (K : Set G) * Z ⊆ Z) :
    K ≤ fixLeft Z := by
  intro g hg
  exact ⟨fun _ hz => h (Set.mul_mem_mul hg hz),
         fun _ hz => h (Set.mul_mem_mul (K.inv_mem hg) hz)⟩

/-- Finiteness of rank-one subgroups implies finiteness of the generated subgroup. -/
theorem finite_of_pairs (f : Family n R G) [Finite R]
    (h : ∀ p, (↑(f.groupOn (pair p)) : Set G).Finite) :
    (↑(f.groupOn Set.univ) : Set G).Finite := by
  choose bound hbound using fun p => pair_bound (f.groupOn {p}) (f.groupOn {p.swap})
    (by rw [← f.on_union]; exact h p)
  obtain ⟨m,hm⟩ := (Set.finite_range bound).bddAbove
  let Z := ((f.groupOn (rising asc) : Set G) * (f.groupOn (rising desc) : Set G)) ^ m
  have stable : f.groupOn Set.univ ≤ fixLeft Z := by
    apply adjacent_generate f
    intro p hp
    apply stable_le
    apply pair_stable f p hp
    rw [pair,f.on_union]
    exact hbound p m (hm (Set.mem_range_self p))
  have hz : (1 : G) ∈ Z := Set.one_mem_pow (one_pair _ _)
  have fz : Z.Finite := powers_finite ((f.rising_finite _).mul (f.rising_finite _)) m
  apply fz.subset
  intro x hx
  simpa only [mul_one] using (stable hx).1 1 hz

end ShortGroups.Steinberg
