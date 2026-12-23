import ShortGroups.Triangular

/-!
For any pair of coordinates split off those two coordinates from the remaining ones.
The opposite rectangular subgroups are finite and together generate the entire
Steinberg group. Their common normalizer acts through a finite group of automorphisms.
-/

namespace ShortGroups.Steinberg

open Subgroup

variable {n : ℕ} {R G H : Type*} [Ring R] [Group G] [Group H]

def Root.swap (p : Root n) : Root n := ⟨p.col,p.row,p.ne.symm⟩

def pair (p : Root n) : Set (Root n) := {p} ∪ {p.swap}

def Root.side (p : Root n) (i : Fin n) : ℕ := if i = p.row ∨ i = p.col then 0 else 1

def complement (w : Fin n → ℕ) (i : Fin n) : ℕ := 1 - w i

theorem Family.on_map_le (f : Family n R G) (φ : G →* H) (S : Set (Root n)) :
    (f.map φ).groupOn S ≤ (f.groupOn S).map φ :=
  (f.map φ).on_le (fun _ hp a => ⟨_, f.root_mem hp a, rfl⟩)

/-- The action on two finite generating subgroups determines the automorphism. -/
theorem finite_normalizer_image {U V D : Subgroup G} (fu : (U : Set G).Finite)
    (fv : (V : Set G).Finite) (gen : U ⊔ V = ⊤)
    (du : D ≤ U.normalizer) (dv : D ≤ V.normalizer) :
    ((D.map MulAut.conj : Subgroup (MulAut G)) : Set (MulAut G)).Finite := by
  let L := D.map (MulAut.conj (G := G))
  haveI : Finite U := Set.finite_coe_iff.mpr fu
  haveI : Finite V := Set.finite_coe_iff.mpr fv
  have preserves (M : Subgroup G) (h : D ≤ M.normalizer) (g : L) (x : M) : g.val x.val ∈ M := by
    obtain ⟨g, hg⟩ := g
    obtain ⟨a, ha, rfl⟩ := hg
    exact (mem_normalizer_iff.mp (h ha) x.val).mp x.property
  let res (g : L) : (U → U) × (V → V) :=
    (fun x => ⟨g.val x.val, preserves U du g x⟩, fun x => ⟨g.val x.val, preserves V dv g x⟩)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective res
  intro g h e
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  let E := MonoidHom.eqLocus (MulEquiv.toMonoidHom g.val) (MulEquiv.toMonoidHom h.val)
  have he : U ⊔ V ≤ E := by
    apply sup_le
    · intro u hu
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst e) ⟨u,hu⟩)
    · intro v hv
      exact congrArg Subtype.val (congrFun (congrArg Prod.snd e) ⟨v,hv⟩)
  rw [gen] at he
  exact he (mem_top x)

theorem side_generate (hn : 3 ≤ n) (p : Root n) :
    (roots n R).groupOn (rising p.side) ⊔
      (roots n R).groupOn (rising (complement p.side)) = ⊤ := by
  let f := roots n R
  let M := f.groupOn (rising p.side) ⊔ f.groupOn (rising (complement p.side))
  have cross (i j : Fin n) (ij : i ≠ j) (h : p.side i ≠ p.side j) (a : R) :
      f.x ⟨i,j,ij⟩ a ∈ M := by
    rcases lt_or_gt_of_ne h with h | h
    · exact mem_sup_left (f.root_mem h a)
    · have h₁ : p.side i ≤ 1 := by unfold Root.side; split <;> omega
      have h₂ : complement p.side i < complement p.side j := by unfold complement; omega
      exact mem_sup_right (f.root_mem h₂ a)
  have diff (i : Fin n) : ∃ k, p.side i ≠ p.side k := by
    by_cases h : p.side i = 0
    · obtain ⟨k,hk,hk'⟩ := Family.spare hn p.row p.col
      exact ⟨k,by rw [h]; simp [Root.side,hk.symm,hk']⟩
    · exact ⟨p.row,by simpa [Root.side] using h⟩
  apply top_le_iff.mp
  intro g _
  refine PresentedGroup.generated_by _ M ?_ g
  rintro ⟨⟨i,j,ij⟩,a⟩
  by_cases h : p.side i = p.side j
  · obtain ⟨k,hk⟩ := diff i
    have hkj : p.side k ≠ p.side j := h ▸ hk.symm
    exact f.join ij a (cross i k (fun e => hk (congrArg p.side e)) hk a)
      (cross k j (fun e => hkj (congrArg p.side e)) hkj 1)
  · exact cross i j ij h a

/-- Each rank-one subgroup of the inner automorphism group is finite. -/
theorem finite_pair [Finite R] (hn : 3 ≤ n) (p : Root n) :
    ((((roots n R).map MulAut.conj).groupOn (pair p)) : Set (MulAut (St n R))).Finite := by
  have h : ∀ q ∈ pair p, p.side q.row = p.side q.col := by
    rintro q (hq|hq)
    · rw [show q = p from hq]; simp [Root.side]
    · rw [show q = p.swap from hq]; simp [Root.swap,Root.side]
  exact (finite_normalizer_image ((roots n R).rising_finite _)
    ((roots n R).rising_finite _) (side_generate hn p)
    ((roots n R).normalizes_rising h)
    ((roots n R).normalizes_rising (fun q hq => by unfold complement; rw [h q hq]))).subset
      ((roots n R).on_map_le _ _)

end ShortGroups.Steinberg
