import Mathlib.GroupTheory.Schreier
import ShortGroups.Tavgen
import ShortGroups.FiniteConjugates

/-!
Finiteness over a finite associative ring. For a pair of opposite roots,
conjugation permutes two finite rectangles which generate the whole group.
The conjugates of the generators of the pair therefore form a finite set.
The shortest-word argument applies to each pair, then Tavgen's argument
applies to the full group. The earlier central extension lemmas are
independent of this proof.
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

/-- Take the conjugates of all the specified root elements inside the
subgroup they generate. Only finitely many automorphisms act on them. -/
theorem Family.finite_on_of_conj [Finite R]
    (f : Family n R G) (S : Set (Root n))
    (image : (((f.groupOn S).map MulAut.conj : Subgroup (MulAut G)) :
        Set (MulAut G)).Finite) :
    ((f.groupOn S) : Set G).Finite := by
  let K := f.groupOn S
  let L := K.map (MulAut.conj (G := G))
  haveI : Finite L := Set.finite_coe_iff.mpr image
  haveI : Finite (Multiplicative R) := inferInstanceAs (Finite R)
  let x (q : S) : Multiplicative R →* K :=
    { toFun := fun a => ⟨f.x q a.toAdd, f.root_mem q.property _⟩
      map_one' := Subtype.ext (f.at_zero q)
      map_mul' := fun a b => Subtype.ext (f.add q a.toAdd b.toAdd) }
  let X : Set K := {y | ∃ (g : K) (q : S) (a : Multiplicative R),
    MulAut.conj g (x q a) = y}
  apply Set.finite_coe_iff.mp
  apply finite_of_normal_torsion X
  · apply Set.Finite.of_finite_image (f := K.subtype) _ (Subtype.val_injective.injOn)
    apply (Set.finite_range (fun t : L × S × Multiplicative R =>
      t.1.val (x t.2.1 t.2.2).val)).subset
    rintro _ ⟨_,⟨g,q,a,rfl⟩,rfl⟩
    exact ⟨(⟨MulAut.conj g.val, g.val, g.property, rfl⟩,q,a),rfl⟩
  · rintro h _ ⟨g,q,a,rfl⟩
    exact ⟨h*g,q,a,by rw [map_mul]; rfl⟩
  · rintro _ ⟨g,q,a,rfl⟩
    exact (MulAut.conj g).toMonoidHom.isOfFinOrder
      ((x q).isOfFinOrder (isOfFinOrder_of_finite a))
  · have le : K ≤ (Subgroup.closure X).map K.subtype := by
      apply f.on_le
      intro q hq a
      refine ⟨x ⟨q,hq⟩ (Multiplicative.ofAdd a), Subgroup.subset_closure ?_, rfl⟩
      exact ⟨1,⟨q,hq⟩,Multiplicative.ofAdd a,by rw [map_one]; rfl⟩
    apply top_le_iff.mp
    intro y _
    obtain ⟨z,hz,e⟩ := le y.property
    exact (Subtype.ext e : z = y) ▸ hz

/-- The Steinberg group in at least three coordinates is finite over any finite ring. -/
theorem finite_ring [Finite R] (hn : 3 ≤ n) : Finite (St n R) := by
  let f := roots n R
  have pairs (p : Root n) : ((f.groupOn (pair p)) : Set (St n R)).Finite := by
    have h : ∀ q ∈ pair p, p.side q.row = p.side q.col := by
      rintro q (hq|hq)
      · rw [show q = p from hq]; simp [Root.side]
      · rw [show q = p.swap from hq]; simp [Root.swap,Root.side]
    apply Family.finite_on_of_conj
    exact finite_normalizer_image (f.rising_finite _)
      (f.rising_finite _) (side_generate hn p)
      (f.normalizes_rising h)
      (f.normalizes_rising (fun q hq => by unfold complement; rw [h q hq]))
  apply Set.finite_univ_iff.mp
  apply (finite_of_pairs f pairs).subset
  intro g _
  refine PresentedGroup.generated_by _ _ ?_ g
  rintro ⟨p,a⟩
  exact f.root_mem (Set.mem_univ p) a

end ShortGroups.Steinberg
