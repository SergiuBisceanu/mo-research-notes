import MOResearchNotes.SixProductsProjectiveMass
import MOResearchNotes.SixProductsUnfolding
import MOResearchNotes.SixProductsEuclidean

/-! A nonzero Eisenstein vector is a primitive vector times a scalar, unique
when one representative of each nonzero associate class is fixed. -/
namespace MOResearchNotes.SixProducts.Unfolding
open Projective

abbrev Content := {d : Associates O // d ≠ 0}
abbrev Primitive := {w : Vec // primitive w}
abbrev PrimitiveFiber (a : Point) (k : ℕ) := {w : Vec // primitive w ∧ value a w = (k:ℤ)}

noncomputable def generator (d : Content) : O := Quot.out d.val

theorem generator_mk (d : Content) : Associates.mk (generator d) = d.val := Associates.quot_out _
theorem generator_ne (d : Content) : generator d ≠ 0 := by
  intro hd
  exact d.property (by rw [← generator_mk d,hd]; rfl)

private theorem bezout_content {c : O} (z : Primitive) {d : O} (h : ∀ i, d ∣ c*z.val i) : d ∣ c := by
  obtain ⟨r,s,e⟩ := z.property
  have H := dvd_add (dvd_mul_of_dvd_right (h 0) r) (dvd_mul_of_dvd_right (h 1) s)
  convert H using 1
  calc c = c*1 := by ring
       _ = _ := by rw [← e]; ring

private theorem scale_nonzero (d : Content) (w : Primitive) : (fun i => generator d*w.val i) ≠ 0 := by
  intro h
  have hh (i : Fin 2) : w.val i = 0 := by
    have := congrFun h i
    exact (mul_eq_zero.mp this).resolve_left (generator_ne d)
  obtain ⟨a,b,he⟩ := w.property
  simp [hh] at he

private theorem split_raw (v : Vec) (hv : v ≠ 0) :
    ∃ (g : O) (w : Primitive), g ≠ 0 ∧ v = fun i => g*w.val i := by
  let g := EuclideanDomain.gcd (v 0) (v 1)
  have hg : g ≠ 0 := by
    intro he
    obtain ⟨h0,h1⟩ := EuclideanDomain.gcd_eq_zero_iff.mp he
    apply hv; funext i; fin_cases i <;> simp [h0,h1,Fin.isValue]
  obtain ⟨x,hx⟩ := EuclideanDomain.gcd_dvd_left (v 0) (v 1)
  obtain ⟨y,hy⟩ := EuclideanDomain.gcd_dvd_right (v 0) (v 1)
  change v 0 = g*x at hx
  change v 1 = g*y at hy
  let r := EuclideanDomain.gcdA (v 0) (v 1)
  let s := EuclideanDomain.gcdB (v 0) (v 1)
  have he : g = v 0*r+v 1*s := EuclideanDomain.gcd_eq_gcd_ab _ _
  have hp : r*x+s*y = 1 := by
    apply mul_left_cancel₀ hg
    calc g*(r*x+s*y) = g*x*r+g*y*s := by ring
         _ = _ := by rw [← hx,← hy,← he,mul_one]
  refine ⟨g,⟨![x,y],r,s,hp⟩,hg,?_⟩
  funext i; fin_cases i <;> first | exact hx | exact hy

private noncomputable def scaleMap (v : Content × Primitive) : {w : Vec // w ≠ 0} :=
  ⟨fun i => generator v.1*v.2.val i,scale_nonzero _ _⟩

noncomputable def contentEquiv : (Content × Primitive) ≃ {w : Vec // w ≠ 0} := by
  apply Equiv.ofBijective scaleMap
  constructor
  · rintro ⟨c,u⟩ ⟨d,v⟩ h
    have eq (i : Fin 2) : generator c*u.val i = generator d*v.val i :=
      congrArg (fun z : {w : Vec // w ≠ 0} => z.val i) h
    have ha := dvd_dvd_iff_associated.mp (And.intro
      (bezout_content v (fun i => ⟨u.val i,(eq i).symm⟩))
      (bezout_content u (fun i => ⟨v.val i,eq i⟩)))
    have e : c = d := Subtype.ext (by rw [← generator_mk c,← generator_mk d]; exact Associates.mk_eq_mk_iff_associated.mpr ha)
    subst d
    congr 1; apply Subtype.ext; funext i
    exact mul_left_cancel₀ (generator_ne c) (eq i)
  · rintro ⟨v,hv⟩
    obtain ⟨g,w,hg,he⟩ := split_raw v hv
    let d : Content := ⟨Associates.mk g,Associates.mk_ne_zero.mpr hg⟩
    obtain ⟨t,ht⟩ : Associated (generator d) g := Associates.mk_quot_out g
    obtain ⟨r,s,hb⟩ := w.property
    have hp : primitive (fun i => (t:O)*w.val i) := by
      refine ⟨r*(↑t⁻¹:O),s*(↑t⁻¹:O),?_⟩
      calc _ = r*((↑t⁻¹:O)*(t:O))*w.val 0+s*((↑t⁻¹:O)*(t:O))*w.val 1 := by ring
           _ = _ := by simpa using hb
    refine ⟨⟨d,⟨_,hp⟩⟩,Subtype.ext ?_⟩
    funext i
    change generator d*((t:O)*w.val i)=v i
    rw [← mul_assoc,ht,he]

/-- The factor indexed by the content is independent of the Hermitian form. -/
theorem content_scales_value (a : Point) (d : Content) (w : Primitive) :
    value a (contentEquiv (d,w)).val = Projective.norm (generator d)*value a w.val :=
  form_scale _ _ _ _

/-- The order (real, imaginary) in each Eisenstein coordinate agrees with
the integral lattice coordinates of the Epstein series. -/
def vectorPoint : Vec ≃ Point where
  toFun w := ![(w 0).re,(w 0).im,(w 1).re,(w 1).im]
  invFun x := ![(⟨x 0,x 1⟩ : O),⟨x 2,x 3⟩]
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def vectorValue (a : Point) (w : Vec) : ℕ := Epstein.energy a (vectorPoint w)

theorem vectorValue_cast (a : Point) (hf : Forward a) (w : Vec) :
    (vectorValue a w : ℤ) = value a w := by
  rw [vectorValue,Epstein.energy_value _ _ hf]
  exact (form_pair _ _ _).symm

theorem finiteVectorFiber (a : Point) (hf : Forward a) (k : ℕ) :
    Finite {v : Vec // vectorValue a v = k} := by
  let S := {v : Point | (Epstein.energy a v)^2 ≤ k^2}
  letI : Finite S := (Epstein.finite_sublevel a hf (k^2)).to_subtype
  let f (z : {v : Vec // vectorValue a v=k}) : S :=
    ⟨vectorPoint z.val,by change (vectorValue a z.val)^2 ≤ k^2; rw [z.prop]⟩
  apply Finite.of_injective f
  intro u v h; exact Subtype.ext (vectorPoint.injective (congrArg Subtype.val h))

theorem finitePrimitiveFiber (a : Point) (hf : Forward a) (k : ℕ) : Finite (PrimitiveFiber a k) := by
  letI := finiteVectorFiber a hf k
  let f (w : PrimitiveFiber a k) : {v : Vec // vectorValue a v = k} :=
    ⟨w.val,by exact_mod_cast (vectorValue_cast a hf w.val).trans w.prop.2⟩
  apply Finite.of_injective f
  intro u v h; exact Subtype.ext (congrArg (fun w : {z : Vec // vectorValue a z=k} => w.val) h)

noncomputable def contentNorm (d : Content) : ℕ := (Projective.norm (generator d)).toNat

theorem contentNorm_cast (d : Content) : (contentNorm d : ℤ) = Projective.norm (generator d) :=
  Int.toNat_of_nonneg (norm_nonneg _)

private theorem finiteContentFiber (k : ℕ) : Finite {d : Content // contentNorm d = k} := by
  let a : Point := fun _ => 1
  have hf : Forward a := ⟨by decide,by decide⟩
  letI := finiteVectorFiber a hf (3*k)
  let f (d : {c : Content // contentNorm c=k}) : {v : Vec // vectorValue a v=3*k} :=
    ⟨![generator d.val,0],by
      have hh := contentNorm_cast d.val
      rw [d.prop] at hh
      have he := vectorValue_cast a hf ![generator d.val,0]
      have hv : value a ![generator d.val,0] = 3*Projective.norm (generator d.val) := by
        simp [value,form,a,show Projective.norm (0:O) = 0 by rfl]; ring
      rw [hv,← hh] at he
      exact_mod_cast he⟩
  apply Finite.of_injective f
  intro u v h
  have he : generator u.val = generator v.val := congrArg (fun w : {z : Vec // vectorValue a z=3*k} => w.val 0) h
  apply Subtype.ext; apply Subtype.ext; rw [← generator_mk,← generator_mk,he]

private theorem scale_vectorValue (a : Point) (hf : Forward a) (d : Content) (w : Primitive) :
    vectorValue a (contentEquiv (d,w)).val = contentNorm d * vectorValue a w.val := by
  zify
  rw [vectorValue_cast _ hf,contentNorm_cast,vectorValue_cast _ hf,content_scales_value]

private def productFibers {A B : Type*} (f : A → ℕ) (g : B → ℕ) (k : ℕ) (hk : k ≠ 0) :
    (Σ t : ↥k.divisorsAntidiagonal, {a : A // f a=t.val.1} × {b : B // g b=t.val.2}) ≃
      {z : A × B // f z.1 * g z.2 = k} where
  toFun := fun ⟨t,a,b⟩ => ⟨(a.val,b.val),by rw [a.prop,b.prop]; exact (Nat.mem_divisorsAntidiagonal.mp t.prop).1⟩
  invFun := fun z => ⟨⟨(f z.val.1,g z.val.2),Nat.mem_divisorsAntidiagonal.mpr ⟨z.prop,hk⟩⟩,
    ⟨z.val.1,rfl⟩,⟨z.val.2,rfl⟩⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,hij⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    cases ha; cases hb; rfl

private noncomputable def primitiveFiberEquiv (a : Point) (hf : Forward a) (k : ℕ) :
    {w : Primitive // vectorValue a w.val = k} ≃ PrimitiveFiber a k := by
  refine (Equiv.subtypeSubtypeEquivSubtypeInter primitive (fun w => vectorValue a w=k)).trans (Equiv.subtypeEquivRight ?_)
  intro w
  rw [← vectorValue_cast _ hf]
  simp

private noncomputable def allFiberEquiv (a : Point) (hf : Forward a) (k : ℕ) (hk : k ≠ 0) :
    (Σ t : ↥k.divisorsAntidiagonal,
      {d : Content // contentNorm d=t.val.1} × PrimitiveFiber a t.val.2) ≃
    {z : Point // Epstein.energy a z = k} := by
  apply (Equiv.sigmaCongrRight (fun t : ↥k.divisorsAntidiagonal => Equiv.prodCongr (Equiv.refl {d : Content // contentNorm d=t.val.1}) (primitiveFiberEquiv a hf t.val.2).symm)).trans
  apply (productFibers contentNorm (fun w : Primitive => vectorValue a w.val) k hk).trans
  apply (contentEquiv.subtypeEquiv (p := fun z => contentNorm z.1 * vectorValue a z.2.val = k)
    (q := fun w => vectorValue a w.val = k) (fun z => by obtain ⟨d,w⟩ := z; exact (congrArg (· = k) (scale_vectorValue a hf d w).symm).to_iff)).trans
  apply (Equiv.subtypeSubtypeEquivSubtype (p := fun w : Vec => w ≠ 0)
    (q := fun w => vectorValue a w=k) ?_).trans
  · exact vectorPoint.subtypeEquivOfSubtype (p := fun z => Epstein.energy a z=k)
  · intro w hw he
    subst w
    change (Groups.hermitian a (0,0) (0,0)).natAbs = k at hw
    simp [Groups.hermitian,Groups.normSq,Groups.omegaMul] at hw
    exact hk hw.symm

/-- The independent content coefficient counts principal ideals by the norm
of a generator. Each nonzero Eisenstein vector has exactly one such content. -/
noncomputable def contentCoeffs : ArithmeticFunction ℚ :=
  toArithmeticFunction fun k => (Nat.card {d : Content // contentNorm d=k} : ℚ)

theorem energyCoeff_convolution (a : Point) (hf : Forward a) (k : ℕ) (hk : k ≠ 0) :
    Epstein.energyCoeff a k = ∑ t ∈ k.divisorsAntidiagonal,
      Nat.card {d : Content // contentNorm d=t.1} * Nat.card (PrimitiveFiber a t.2) := by
  classical
  haveI (k : ℕ) := finiteContentFiber k
  haveI (k : ℕ) := finitePrimitiveFiber a hf k
  rw [Epstein.energyCoeff,← Nat.card_congr (allFiberEquiv a hf k hk),Nat.card_sigma]
  simp only [Nat.card_prod,Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun t : ℕ × ℕ => Nat.card {d : Content // contentNorm d=t.1} * Nat.card (PrimitiveFiber a t.2))

end MOResearchNotes.SixProducts.Unfolding


namespace MOResearchNotes.SixProducts.Projective

noncomputable def primitiveCoeffs (n : ℕ) [NeZero n] : ArithmeticFunction ℚ :=
  letI := Fintype.ofFinite (ProjectiveClasses n)
  toArithmeticFunction fun k => ∑ a : ProjectiveClasses n,
    classWeight a * (Nat.card (Unfolding.PrimitiveFiber a.out.val k):ℚ)

/-- The same content function convolves with the primitive coefficients of
every determinant. Stabilizer weights depend only on the form class. -/
theorem vectorCoeffs_convolution (n : ℕ) [NeZero n] :
    vectorCoeffs n = Unfolding.contentCoeffs * primitiveCoeffs n := by
  classical
  letI := Fintype.ofFinite (ProjectiveClasses n)
  ext k
  by_cases hk : k=0
  · subst k; simp
  rw [ArithmeticFunction.mul_apply]
  have hc (a : ProjectiveClasses n) := Unfolding.energyCoeff_convolution a.out.val a.out.prop.1 k hk
  simp only [vectorCoeffs,toArithmeticFunction,ArithmeticFunction.coe_mk,hk,if_false]
  simp_rw [hc,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
  have nz₁ : t.1≠0 := by intro h; simp [h] at he; omega
  have nz₂ : t.2≠0 := by intro h; simp [h] at he; omega
  simp only [Unfolding.contentCoeffs,primitiveCoeffs,toArithmeticFunction,ArithmeticFunction.coe_mk,
    nz₁,nz₂,if_false,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end MOResearchNotes.SixProducts.Projective
