import MOResearchNotes.SixProductsIsometries
import MOResearchNotes.SixProductsHermitianAction
import MOResearchNotes.SixProductsEpstein

/-! The effective special linear action on the positive integral forms of
determinant n and its projective orbit mass. -/
namespace MOResearchNotes.SixProducts.Projective

open Groups IndexMass MulAction Filter Topology

theorem substitution_mem_gamma (A : GL₂) : substitution A ∈ Gamma :=
  mem_gamma_of_isometry ⟨substitution_add A,substitution_products A⟩ (substitution_forward_ones A)

theorem ordinary_le_gamma : ordinary ≤ Gamma := by
  rintro g ⟨A,hA⟩
  rw [hA.eq_substitution]; exact substitution_mem_gamma A

theorem special_le_gamma : special ≤ Gamma := special_le_ordinary.trans ordinary_le_gamma

abbrev effective := special.subgroupOf Gamma

instance : effective.FiniteIndex := ⟨by change special.relIndex Gamma ≠ 0; rw [projective_index]; decide⟩

private theorem action_mem_special (A : SL₂) : specialAction A ∈ special := by
  rw [← specialAction_range]; exact ⟨A,rfl⟩

noncomputable def toEffective : SL₂ →* effective where
  toFun A := ⟨⟨specialAction A, special_le_gamma (action_mem_special A)⟩,action_mem_special A⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' A B := Subtype.ext (Subtype.ext (map_mul _ A B))

theorem toEffective_surjective : Function.Surjective toEffective := by
  intro g
  have h : g.val.val ∈ special := g.property
  rw [← specialAction_range] at h
  obtain ⟨A,hA⟩ := h
  exact ⟨A,Subtype.ext (Subtype.ext hA)⟩

instance finiteAmbientClasses (n : ℕ) [NeZero n] : Finite (Classes Gamma (Forms n)) :=
  finite_classes n (Nat.pos_of_ne_zero (NeZero.ne n))

instance finiteAmbientStabilizer (n : ℕ) [NeZero n] (a : Forms n) : Finite (stabilizer Gamma a) :=
  finite_stabilizer n (Nat.pos_of_ne_zero (NeZero.ne n)) a

noncomputable instance slFormsAction (n : ℕ) : MulAction SL₂ (Forms n) := MulAction.compHom _ toEffective

instance finiteEffectiveStabilizer (n : ℕ) [NeZero n] (x : Forms n) : Finite (stabilizer effective x) := by
  let f (g : stabilizer effective x) : stabilizer Gamma x := ⟨g.val.val,g.property⟩
  apply Finite.of_injective f
  intro a b eq
  have h : a.val.val = b.val.val := congrArg (fun t : stabilizer Gamma x => t.val) eq
  exact Subtype.ext (Subtype.ext h)

private def negativeId : SL₂ := ⟨-1, by simp [Matrix.det_fin_two]⟩

private theorem toEffective_one_iff (A : SL₂) : toEffective A = 1 ↔ A = 1 ∨ A = negativeId := by
  have he : toEffective A = 1 ↔ specialAction A = 1 :=
    ⟨fun h => congrArg (fun g : effective => g.val.val) h, fun h => Subtype.ext (Subtype.ext h)⟩
  rw [he,specialAction_kernel]
  constructor
  · exact Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  · rintro (rfl|rfl) <;> simp [negativeId]

private theorem kernel_card : Nat.card toEffective.ker = 2 := by
  let a : toEffective.ker := 1
  let b : toEffective.ker := ⟨negativeId,(toEffective_one_iff _).mpr (Or.inr rfl)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a,b,?_,?_⟩
  · intro eq
    have h := congrArg (fun t : toEffective.ker => ((t.val : Mat) 0 0).re) eq
    change (1 : ℤ) = -1 at h
    omega
  · ext t; simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    exact ((toEffective_one_iff t.val).mp t.property).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

/-- The ineffective part of the special linear stabilizer is exactly ±I. -/
theorem sl_stabilizer_card {n : ℕ} (x : Forms n) :
    Nat.card (stabilizer SL₂ x) = 2 * Nat.card (stabilizer effective x) := by
  let f : stabilizer SL₂ x →* stabilizer effective x := {
    toFun := fun g => ⟨toEffective g.val,g.property⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun a b => Subtype.ext (map_mul _ a.val b.val) }
  have sur : Function.Surjective f := by
    intro g
    obtain ⟨A,hA⟩ := toEffective_surjective g.val
    have h : A ∈ stabilizer SL₂ x := by change toEffective A • x = x; rw [hA]; exact g.property
    exact ⟨⟨A,h⟩,Subtype.ext hA⟩
  let e : f.ker ≃ toEffective.ker := {
    toFun := fun k => ⟨k.val.val,congrArg Subtype.val k.property⟩
    invFun := fun k => ⟨⟨k.val, by change toEffective k.val • x = x; rw [show toEffective k.val = 1 from k.property,one_smul]⟩,
      Subtype.ext k.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← f.ker.card_mul_index, Nat.card_congr e,kernel_card,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr sur,Nat.card_congr (Subgroup.topEquiv.toEquiv)]

instance finiteSLStabilizer (n : ℕ) [NeZero n] (x : Forms n) : Finite (stabilizer SL₂ x) :=
  Nat.finite_of_card_ne_zero (sl_stabilizer_card x ▸ mul_ne_zero (by decide) Nat.card_pos.ne')

abbrev ProjectiveClasses (n : ℕ) := Classes effective (Forms n)

noncomputable def projectiveMass (n : ℕ) [NeZero n] : ℚ := mass effective (Forms n)

/-- The projective mass comparison in equation (3), including all boundary strata. -/
theorem projective_mass_comparison (n : ℕ) [NeZero n] : (chamberSix n : ℚ) = 36 * projectiveMass n :=
  chamberSix_eq_index_four n (Nat.pos_of_ne_zero (NeZero.ne n)) effective projective_index

theorem projective_mass_one : projectiveMass 1 = 1/6 := by
  have eq := projective_mass_comparison 1
  have one : chamberSix 1 = 6 := by
    simp [chamberSix,stratum,prefixPositive,accepts]
    decide +kernel
  rw [one] at eq
  norm_num at eq
  linarith

noncomputable def classWeight {n : ℕ} (a : ProjectiveClasses n) : ℚ := 1 / (2 * (order effective a : ℚ))

noncomputable def vectorSeries (n : ℕ) [NeZero n] (s : ℂ) : ℂ :=
  letI := Fintype.ofFinite (ProjectiveClasses n)
  ∑ a : ProjectiveClasses n, (classWeight a : ℂ) * LSeries (fun k => (Epstein.energyCoeff a.out.val k : ℂ)) s

noncomputable def vectorCoeffs (n : ℕ) [NeZero n] : ArithmeticFunction ℚ :=
  letI := Fintype.ofFinite (ProjectiveClasses n)
  toArithmeticFunction fun k => ∑ a : ProjectiveClasses n, classWeight a * (Epstein.energyCoeff a.out.val k : ℚ)

theorem vectorSeries_residue (n : ℕ) [NeZero n] :
    Tendsto (fun s : ℝ => (s-2 : ℂ) * vectorSeries n s) (𝓝[>] 2)
      (𝓝 (((projectiveMass n : ℂ) / 2) * ((4*Real.pi^2/(3*n) : ℝ) : ℂ))) := by
  classical
  letI := Fintype.ofFinite (ProjectiveClasses n)
  have he := Epstein.weighted_epstein_residue (ι := ProjectiveClasses n) Finset.univ
    (fun a => a.out.val) (fun a => (classWeight a : ℂ)) n (fun a _ => a.out.property.1) (fun a _ => a.out.property.2)
  have hw : (∑ a : ProjectiveClasses n, (classWeight a : ℂ)) = (projectiveMass n : ℂ)/2 := by
    change _ = (↑(∑ a : ProjectiveClasses n, 1 / (order effective a : ℚ)) : ℂ) / 2
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp [classWeight, div_mul_eq_div_div]
    ring
  simpa only [hw,vectorSeries,Int.cast_natCast,Complex.ofReal_sub,Complex.ofReal_ofNat] using he

end MOResearchNotes.SixProducts.Projective
