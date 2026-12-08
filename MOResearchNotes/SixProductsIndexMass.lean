import MOResearchNotes.SixProductsOrbitMass

/-! A finite-index subgroup acts on the same set of forms. The proof
partitions its orbit sum over the ambient orbits and identifies each fiber
with the point stabilizer acting on the cosets of the subgroup. -/

namespace MOResearchNotes.SixProducts.IndexMass

open MulAction
open scoped Classical

abbrev Classes (G X : Type*) [Group G] [MulAction G X] := Quotient (orbitRel G X)
abbrev cl (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) : Classes G X :=
  Quotient.mk'' x

theorem cl_eq {G X : Type*} [Group G] [MulAction G X] {x y : X} :
    cl G x = cl G y ↔ ∃ g : G, g • y = x := Quotient.eq''

variable {G X : Type*} [Group G] [MulAction G X]

noncomputable def order (G : Type*) {X : Type*} [Group G] [MulAction G X] :
    Classes G X → ℕ := Quotient.lift (fun x => Nat.card (stabilizer G x)) fun _ _ h =>
  Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel h).toEquiv

noncomputable def mass (G X : Type*) [Group G] [MulAction G X] [Finite (Classes G X)] : ℚ :=
  letI := Fintype.ofFinite (Classes G X)
  ∑ q : Classes G X, 1 / (order G q : ℚ)

def forget (H : Subgroup G) : Classes H X → Classes G X :=
  Quotient.map' id fun _ _ ⟨g,hg⟩ => ⟨g.val,hg⟩

private theorem class_iff_coset (H : Subgroup G) (x : X) (g h : G) :
    cl H (g⁻¹ • x) = cl H (h⁻¹ • x) ↔
      cl (stabilizer G x) (g : G ⧸ H) = cl (stabilizer G x) (h : G ⧸ H) := by
  rw [cl_eq, cl_eq]
  constructor
  · rintro ⟨r, hr⟩
    change (r : G) • (h⁻¹ • x) = g⁻¹ • x at hr
    have fix : g * r * h⁻¹ ∈ stabilizer G x := by
      change (g*r*h⁻¹) • x = x
      simp only [mul_smul, hr, smul_inv_smul]
    refine ⟨⟨_,fix⟩, ?_⟩
    change ((g*r*h⁻¹*h : G) : G ⧸ H) = g
    simp [QuotientGroup.mk_mul_of_mem _ r.property]
  · rintro ⟨k, hk⟩
    change (((k:G)*h : G) : G ⧸ H) = g at hk
    have hr := QuotientGroup.eq.mp hk.symm
    refine ⟨⟨_,hr⟩,?_⟩
    change (g⁻¹*(k*h)) • (h⁻¹ • x) = _
    have fix : (k : G) • x = x := k.property
    simp [mul_smul, fix]

private def cosetClass (H : Subgroup G) (x : X) : G ⧸ H → Classes H X :=
  Quotient.lift (fun g : G => cl H (g⁻¹ • x)) fun g h e =>
    (class_iff_coset H x g h).mpr (congrArg (cl (stabilizer G x)) (Quotient.sound e))

private def fiberMap (H : Subgroup G) (x : X) :
    Classes (stabilizer G x) (G ⧸ H) → {q : Classes H X // forget H q = cl G x} := by
  refine Quotient.lift (fun c => ⟨cosetClass H x c, ?_⟩) ?_
  · induction c using QuotientGroup.induction_on with
    | H g => exact cl_eq.mpr ⟨g⁻¹,rfl⟩
  · intro a b h
    apply Subtype.ext
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact (class_iff_coset H x a b).mpr (Quotient.sound h)

private theorem fiber_bijective (H : Subgroup G) (x : X) : Function.Bijective (fiberMap H x) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn' with | _ a =>
    induction b using Quotient.inductionOn' with | _ b =>
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    exact fun e => (class_iff_coset H x a b).mp (congrArg Subtype.val e)
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn' with | _ y =>
    obtain ⟨g,rfl⟩ := cl_eq.mp hq
    refine ⟨cl _ ((g⁻¹ : G) : G ⧸ H), Subtype.ext ?_⟩
    change cl H ((g⁻¹)⁻¹ • x) = cl H (g • x)
    rw [inv_inv]

private def isotropy (H : Subgroup G) (x : X) (g : G) :
    stabilizer (stabilizer G x) (g : G ⧸ H) ≃ stabilizer H (g⁻¹ • x) where
  toFun k := by
    have he : (((k.val : G)*g : G) : G ⧸ H) = g := k.property
    refine ⟨⟨_,QuotientGroup.eq.mp he.symm⟩, ?_⟩
    have fix : (k.val : G) • x = x := k.val.property
    change (g⁻¹ * (k.val*g)) • (g⁻¹ • x) = _
    simp [mul_smul, fix]
  invFun r := by
    have fix : (r.val : G) • (g⁻¹ • x) = g⁻¹ • x := r.property
    have h : g*r.val*g⁻¹ ∈ stabilizer G x := by
      change (g*r.val*g⁻¹) • x = x
      simp [mul_smul,fix]
    refine ⟨⟨_,h⟩, ?_⟩
    change ((g*r.val*g⁻¹*g : G) : G ⧸ H) = g
    simp [QuotientGroup.mk_mul_of_mem _ r.val.property]
  left_inv k := by
    apply Subtype.ext; apply Subtype.ext
    change g*(g⁻¹*(_*g))*g⁻¹ = _
    group
  right_inv r := by
    apply Subtype.ext; apply Subtype.ext
    change g⁻¹*(g*_ *g⁻¹*g) = _
    group

/-- Each ambient orbit contributes its index divided by its stabilizer order. -/
theorem mass_fiber (H : Subgroup G) (x : X) [Finite (G ⧸ H)]
    [Finite (stabilizer G x)] [Finite (Classes H X)] :
    letI := Fintype.ofFinite (Classes H X)
    ∑ q : {q : Classes H X // forget H q = cl G x}, 1 / (order H q.val : ℚ) =
      (H.index : ℚ) / Nat.card (stabilizer G x) := by
  classical
  letI := Fintype.ofFinite (Classes H X)
  letI := Fintype.ofFinite (G ⧸ H)
  letI := Fintype.ofFinite (stabilizer G x)
  let e := Equiv.ofBijective _ (fiber_bijective H x)
  rw [← coset_orbit_mass H (stabilizer G x)]
  symm
  apply Fintype.sum_equiv e
  intro q
  change 1 / (Nat.card (stabilizer (stabilizer G x) q.out) : ℚ) = _
  have ho : order (stabilizer G x) q = Nat.card (stabilizer (stabilizer G x) q.out) := by
    conv_lhs => rw [← q.out_eq']
    rfl
  rw [← ho]
  induction q using Quotient.inductionOn' with | _ c =>
  induction c using QuotientGroup.induction_on with | H g =>
  change 1 / (Nat.card (stabilizer (stabilizer G x) (g : G ⧸ H)) : ℚ) =
    1 / (Nat.card (stabilizer H (g⁻¹ • x)) : ℚ)
  rw [Nat.card_congr (isotropy H x g)]

/-- Multiplicativity of the mass for an arbitrary finite-index subgroup. -/
theorem mass_subgroup (H : Subgroup G) [Finite (G ⧸ H)] [Finite (Classes G X)]
    [∀ x : X, Finite (stabilizer G x)] :
    mass H X = H.index * mass G X := by
  classical
  letI := Fintype.ofFinite (Classes G X)
  letI := Fintype.ofFinite (Classes H X)
  unfold mass
  rw [← Fintype.sum_fiberwise (forget H), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with | _ x =>
  simpa only [mul_one_div] using mass_fiber H x

end MOResearchNotes.SixProducts.IndexMass
