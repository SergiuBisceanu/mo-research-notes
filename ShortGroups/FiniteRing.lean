import Mathlib.GroupTheory.Schreier
import ShortGroups.Tavgen

/-!
Finiteness of the Steinberg group over a finite associative ring. For at least three
coordinates the inner automorphism group is finite by rank reduction. Schur’s theorem
then applies since each root generator is a commutator.
-/

namespace ShortGroups.Steinberg

variable {n : ℕ} {R G H : Type*} [Ring R] [Group G] [Group H]

theorem root_commutator (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : R) :
    ⁅(roots n R).x ⟨i,j,ij⟩ a, (roots n R).x ⟨j,k,jk⟩ b⁆ =
      (roots n R).x ⟨i,k,ik⟩ (a * b) := by
  rw [commutatorElement_def, (roots n R).prod i j k ij jk ik,
      mul_assoc _ (_ * _) _, mul_inv_cancel_right, mul_inv_cancel_right]

/-- Every generator is the commutator of two generators. -/
theorem perfect (hn : 3 ≤ n) : commutator (St n R) = ⊤ := by
  apply top_le_iff.mp
  intro g _
  refine PresentedGroup.generated_by _ _ ?_ g
  rintro ⟨⟨i,j,ij⟩,a⟩
  obtain ⟨k, ik, kj⟩ := Family.spare hn i j
  change (roots n R).x ⟨i,j,ij⟩ a ∈ _
  rw [← mul_one a, ← root_commutator i k j ik kj ij]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem same_conjugation (φ : G →* H) (h : φ.ker ≤ Subgroup.center G)
    {x y : G} (e : φ x = φ y) (a : G) : ⁅x,a⁆ = ⁅y,a⁆ := by
  have hk : x⁻¹ * y ∈ φ.ker := MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, e, inv_mul_cancel])
  have he := Subgroup.mem_center_iff.mp (h hk) a
  rw [commutatorElement_def, commutatorElement_def]
  apply congrArg (· * a⁻¹)
  have he' := congrArg (fun u => x * u * y⁻¹) he
  simpa only [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel, one_mul] using he'

/-- Commutators depend only on the two images under a central extension. -/
theorem schur_step [Finite H] (φ : G →* H) (h : φ.ker ≤ Subgroup.center G)
    (hp : commutator G = ⊤) : Finite G := by
  choose r hr using φ.rangeRestrict_surjective
  have er (x : G) : φ (r (φ.rangeRestrict x)) = φ x :=
    congrArg Subtype.val (hr _)
  haveI : Finite (commutatorSet G) := by
    refine Set.finite_coe_iff.mpr ((Set.finite_range
      (fun p : φ.range × φ.range => ⁅r p.1,r p.2⁆)).subset ?_)
    rintro g ⟨x,y,rfl⟩
    refine ⟨(φ.rangeRestrict x, φ.rangeRestrict y), ?_⟩
    dsimp only
    rw [same_conjugation φ h (er x), ← commutatorElement_inv,
      same_conjugation φ h (er y), commutatorElement_inv]
  have hc : Finite (commutator G) := inferInstance
  rw [hp] at hc
  exact Finite.of_surjective _ (Subgroup.topEquiv (G := G)).surjective

theorem finite_of_central [Finite R] (hn : 3 ≤ n)
    (h : (action n R).lift.ker ≤ Subgroup.center (St n R)) : Finite (St n R) :=
  schur_step _ h (perfect hn)

theorem finite_inner [Finite R] (hn : 3 ≤ n) : Finite ↥(MulAut.conj (G := St n R)).range := by
  let f := (roots n R).map MulAut.conj
  have h := finite_of_pairs f (finite_pair hn)
  have le : (MulAut.conj (G := St n R)).range ≤ f.groupOn Set.univ := by
    rintro _ ⟨g,rfl⟩
    change g ∈ (f.groupOn Set.univ).comap MulAut.conj
    refine PresentedGroup.generated_by _ _ ?_ g
    rintro ⟨p,a⟩
    exact f.root_mem (Set.mem_univ p) a
  exact Set.finite_coe_iff.mpr (h.subset le)

/-- The Steinberg group in at least three coordinates is finite over any finite ring. -/
theorem finite_ring [Finite R] (hn : 3 ≤ n) : Finite (St n R) := by
  let φ := MulAut.conj (G := St n R)
  haveI : Finite φ.range := finite_inner hn
  refine schur_step φ.rangeRestrict ?_ (perfect hn)
  intro x hx
  have he : φ x = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  rw [Subgroup.mem_center_iff]
  intro y
  have hh : x * y * x⁻¹ = y := congrArg (fun σ : MulAut (St n R) => σ y) he
  exact (mul_inv_eq_iff_eq_mul.mp hh).symm

end ShortGroups.Steinberg
