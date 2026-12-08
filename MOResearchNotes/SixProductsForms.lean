import MOResearchNotes.SixProductsChamberMass
import MOResearchNotes.SixProductsIndexMass

/-! Reflection orbits on the positive definite integral forms of a fixed
determinant and comparison with finite-index substitution groups. -/
namespace MOResearchNotes.SixProducts.Groups

open MulAction IndexMass
open scoped Classical

abbrev Forms (n : ℕ) := {x : Point // Forward x ∧ products x = n}

private theorem perm_invariants (s : Indices) (x : Point) :
    height (P s x) = height x ∧ products (P s x) = products x := by
  have hh (y : Point) : height y = ∑ i, y i := by simp [height,Fin.sum_univ_four]
  have h : height (P s x) = height x := by
    simp only [hh]; exact s.symm.sum_comp x
  have hs : ∑ i, (P s x i)^2 = ∑ i, (x i)^2 := s.symm.sum_comp (fun i => (x i)^2)
  have iden (y : Point) : 2*products y = (height y)^2 - ∑ i, (y i)^2 := by
    simp [height,products,Fin.sum_univ_four]; ring
  exact ⟨h,by linarith [iden (P s x), iden x, show (height (P s x))^2 = (height x)^2 by rw [h]]⟩

private def preserves (n : ℕ) : Subgroup Maps where
  carrier := {g | ∀ x, (Forward (g x) ∧ products (g x) = n) ↔ (Forward x ∧ products x = n)}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

theorem preserves_forms (n : ℕ) : Gamma ≤ preserves n := by
  rw [gamma_eq]; apply sup_le
  · rintro _ ⟨s,rfl⟩ x
    simp [Forward,(perm_invariants s x).1,(perm_invariants s x).2]
  · apply (Subgroup.closure_le (K := _)).mpr
    rintro _ ⟨i,rfl⟩ x
    change (Forward (reflect i x) ∧ products (reflect i x) = n) ↔ _
    rw [reflect_products]
    exact and_congr_left' ⟨fun h => reflect_twice i x ▸ reflect_forward i h, reflect_forward i⟩

instance (n : ℕ) : MulAction Gamma (Forms n) where
  smul g x := ⟨g.val x.val, ((preserves_forms n g.property) x.val).mpr x.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev walls := W.subgroupOf Gamma

instance : walls.FiniteIndex := ⟨by change W.relIndex Gamma ≠ 0; rw [reflection_index]; decide⟩

theorem w_le : W ≤ Gamma := gamma_eq ▸ le_sup_right

theorem group_of_path {x y : Point} (p : OrbitPath x y) : ∃ g : walls, g.val.val x = y := by
  induction p with
  | refl => exact ⟨1,rfl⟩
  | tail _ hy ih =>
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨g,rfl⟩ := ih
    have hr : R i ∈ W := Subgroup.subset_closure ⟨i,rfl⟩
    exact ⟨(⟨⟨_,w_le hr⟩,hr⟩ : walls)*g,rfl⟩

def reducedForm {n : ℕ} (hn : 0 < n) (a : Reduced n) : Forms n :=
  ⟨boxPoint a.val,reduced_forward hn a,a.property⟩

private theorem same_chamber {x y : Point} (hf : Forward x) (cx : Chamber x) (cy : Chamber y)
    (p : OrbitPath x y) : y = x := by
  obtain ⟨_,_,hu⟩ := unique_orbit_representative x hf
  exact (hu y ⟨p,cy⟩).trans (hu x ⟨.refl,cx⟩).symm

noncomputable def reducedEquiv (n : ℕ) (hn : 0 < n) : Reduced n ≃ Classes walls (Forms n) := by
  refine Equiv.ofBijective (fun a => cl walls (reducedForm hn a)) ⟨?_,?_⟩
  · intro a b eq
    obtain ⟨g,hg⟩ := cl_eq.mp eq
    have p := orbit_of_mem g.property (boxPoint b.val)
    change OrbitPath (boxPoint b.val) (g.val.val (boxPoint b.val)) at p
    rw [show g.val.val (boxPoint b.val) = boxPoint a.val from congrArg Subtype.val hg] at p
    have h := same_chamber (reduced_forward hn b) (fun i => by simp [boxPoint]) (fun i => by simp [boxPoint]) p
    apply Subtype.ext; funext i; apply Fin.ext
    have hh : ((a.val i).val : ℤ) = ((b.val i).val : ℤ) := congrFun h i
    exact_mod_cast hh
  · intro q
    induction q using Quotient.inductionOn' with | _ x =>
    obtain ⟨y,⟨p,hc⟩,_⟩ := unique_orbit_representative x.val x.property.1
    obtain ⟨g,hg⟩ := group_of_path p
    have hform := (g • x).property.2
    change products (g.val.val x.val) = n at hform
    rw [hg] at hform
    obtain ⟨b,hb,_⟩ := chamber_point_in_box hc hform hn
    refine ⟨⟨b,by rwa [hb]⟩, cl_eq.mpr ⟨g,Subtype.ext ?_⟩⟩
    exact hg.trans hb.symm

private def stabilizerEquiv {n : ℕ} (x : Forms n) :
    stabilizer walls x ≃ chamberStabilizer x.val where
  toFun g := ⟨g.val.val.val, g.val.property, congrArg Subtype.val g.property⟩
  invFun g := ⟨⟨⟨g.val,w_le g.property.1⟩,g.property.1⟩,Subtype.ext g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finite_wall_classes (n : ℕ) (hn : 0 < n) : Finite (Classes walls (Forms n)) :=
  Finite.of_equiv _ (reducedEquiv n hn)

theorem finite_classes (n : ℕ) (hn : 0 < n) : Finite (Classes Gamma (Forms n)) := by
  letI := finite_wall_classes n hn
  apply Finite.of_surjective (forget walls)
  exact fun q => ⟨cl walls q.out, q.out_eq'⟩

theorem finite_stabilizer (n : ℕ) (hn : 0 < n) (x : Forms n) : Finite (stabilizer Gamma x) := by
  let K := stabilizer Gamma x
  let L := walls.subgroupOf K
  have e : L ≃ stabilizer walls x := {
    toFun := fun g => ⟨⟨g.val.val,g.property⟩,g.val.property⟩
    invFun := fun g => ⟨⟨g.val.val,g.property⟩,g.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  obtain ⟨a,ha⟩ := (reducedEquiv n hn).surjective (cl walls x)
  have he : orbitRel walls (Forms n) (reducedForm hn a) x := Quotient.exact ha
  have he' := (stabilizerEquivStabilizerOfOrbitRel he).toEquiv
  have hcard : Nat.card (stabilizer walls x) ≠ 0 := by
    rw [← Nat.card_congr he',Nat.card_congr (stabilizerEquiv _)]
    change Nat.card (chamberStabilizer (boxPoint a.val)) ≠ 0
    rw [
      chamber_stabilizer_order (reduced_forward hn a) (fun i => by simp [boxPoint])]
    exact Nat.factorial_ne_zero _
  apply Nat.finite_of_card_ne_zero
  change Nat.card K ≠ 0
  rw [← L.index_mul_card, Nat.card_congr e]
  exact mul_ne_zero (fun h => walls.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero h)) hcard

/-- On the determinant-n forms the factor 24 relates the literal chamber sum
to the mass for the ambient group. -/
theorem chamberSix_eq_ambient (n : ℕ) (hn : 0 < n) :
    letI := finite_classes n hn
    (chamberSix n : ℚ) = 144 * mass Gamma (Forms n) := by
  classical
  letI := finite_classes n hn
  letI := finite_stabilizer n hn
  letI := Fintype.ofFinite (Classes walls (Forms n))
  have eq : (chamberSix n : ℚ) = 6 * mass walls (Forms n) := by
    rw [chamberSix_eq_stabilizer_sum n hn]
    congr 1
    unfold mass
    apply Fintype.sum_equiv (reducedEquiv n hn)
    intro a
    change 1 / (Nat.card (chamberStabilizer (boxPoint a.val)) : ℚ) =
      1 / (Nat.card (stabilizer walls (reducedForm hn a)) : ℚ)
    rw [Nat.card_congr (stabilizerEquiv _)]
    rfl
  rw [eq, mass_subgroup, show walls.index = 24 from reflection_index]
  norm_num; ring

/-- For any subgroup of index four the projective comparison factor is 36. -/
theorem chamberSix_eq_index_four (n : ℕ) (hn : 0 < n) (H : Subgroup Gamma) (hH : H.index = 4) :
    letI := finite_classes n hn
    letI : H.FiniteIndex := ⟨by omega⟩
    (chamberSix n : ℚ) = 36 * mass H (Forms n) := by
  letI := finite_classes n hn
  letI := finite_stabilizer n hn
  letI : H.FiniteIndex := ⟨by omega⟩
  rw [chamberSix_eq_ambient n hn, mass_subgroup, hH]
  norm_num; ring

end MOResearchNotes.SixProducts.Groups
