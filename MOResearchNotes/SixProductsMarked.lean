import MOResearchNotes.SixProductsContent
import MOResearchNotes.SixProductsDirichlet

/-! Primitive marked forms under simultaneous determinant-one substitution.
Normalizing the marking to the first coordinate vector identifies orbits with
the solutions of a single norm congruence, and the marked action is free. -/
namespace MOResearchNotes.SixProducts.Unfolding
open Projective Groups IndexMass MulAction

def column (A : SL) (w : Vec) : Vec := (A:Mat).mulVec w
@[simp] theorem column_one (w : Vec) : column 1 w = w := by simp [column]
@[simp] theorem column_mul (A B : SL) (w : Vec) : column (A*B) w = column A (column B w) := by
  simp [column,Matrix.mulVec_mulVec]

theorem primitive_column (A : SL) {w : Vec} (hw : primitive w) : primitive (column A w) := by
  obtain ⟨B,hB⟩ := (first_column_iff w).mp hw
  exact (first_column_iff _).mpr ⟨A*B,by change column (A*B) first = _; rw [column_mul,show column B first = w from hB]⟩

private theorem slForm_pull {n : ℕ} (A : SL) (a : Forms n) :
    (toEffective A⁻¹ • a).val = substitution (A:GL₂) a.val := by
  change substitution ((Matrix.SpecialLinearGroup.toGL A⁻¹)⁻¹) _ = _
  rw [map_inv,inv_inv]

theorem preserves_value {n : ℕ} (A : SL) (a : Forms n) (w : Vec) :
    value (toEffective A • a).val (column A w) = value a.val w := by
  have H := slForm_pull A⁻¹ a
  rw [inv_inv] at H
  rw [H,represents_substitution]
  change value a.val (column A⁻¹ (column A w)) = _
  simp [← column_mul]

@[ext] structure Marked (n k : ℕ) where
  base : Forms n
  word : Vec
  prim : primitive word
  represented : value base.val word = k

noncomputable instance (n k : ℕ) : MulAction SL (Marked n k) where
  smul A p := ⟨toEffective A • p.base,column A p.word,primitive_column A p.prim,
    (preserves_value _ _ _).trans p.represented⟩
  one_smul p := Marked.ext (show toEffective 1 • p.base = _ by simp) (column_one p.word)
  mul_smul A B p := Marked.ext (show toEffective (A*B) • p.base = toEffective A • (toEffective B • p.base) by rw [map_mul,mul_smul])
    (column_mul A B p.word)

private theorem left_value (x : Point) : (hermitianCoordinates x).left = value x first := by
  change x 0+x 1+x 2 = x 0*1+x 1*1+x 2*1+x 3*0
  ring

private theorem pull_shear (H : HermitianCoefficients) (b : O) :
    substitution (unipotent b : GL₂) (hermitianCoordinates.symm H) =
      hermitianCoordinates.symm (shear H b) := by
  apply value_injective
  intro v
  rw [represents_substitution]
  apply Eq.trans _ (shear_value H b (v 0) (v 1)).symm
  simp [value,unipotent,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def mark {n k : ℕ} (hn : 0<n) (hk : 0<k) (F : Slice n k) : Marked n k where
  base := ⟨hermitianCoordinates.symm F.val,slice_positive hn hk F,by rw [← coordinates_det,Equiv.apply_symm_apply,F.prop.2]⟩
  word := first
  prim := (first_column_iff _).mpr ⟨1,column_one _⟩
  represented := by rw [← left_value,Equiv.apply_symm_apply,F.prop.1]

private theorem form_from_mark {n k : ℕ} (hn : 0<n) (hk : 0<k) (p : Marked n k) (h : p.word=first) :
    ∃ F : Slice n k, mark hn hk F = p := by
  let F : Slice n k := ⟨hermitianCoordinates p.base.val,by rw [left_value,← h,p.represented],
    (coordinates_det _).trans p.base.prop.2⟩
  exact ⟨F, Marked.ext (Subtype.ext (hermitianCoordinates.symm_apply_apply _)) h.symm⟩

private theorem normalize_mark {n k : ℕ} (hn : 0<n) (hk : 0<k) (p : Marked n k) :
    ∃ (F : Slice n k) (A : SL), p = A • mark hn hk F := by
  obtain ⟨A,hA⟩ := (first_column_iff _).mp p.prim
  have h : (A⁻¹ • p).word = first := by
    change column A⁻¹ p.word = first
    rw [← hA]
    change column A⁻¹ (column A first) = first
    simp [← column_mul]
  obtain ⟨F,hF⟩ := form_from_mark hn hk _ h
  exact ⟨F,A,by rw [hF,smul_inv_smul]⟩

private theorem normalized_eq {n k : ℕ} (hn : 0<n) (hk : 0<k) (F G : Slice n k) (A : SL)
    (h : A • mark hn hk G = mark hn hk F) : ∃ b, A = unipotent b ∧ shear F.val b = G.val := by
  have hv := congrArg Marked.word h
  obtain ⟨b,hb⟩ := (fixes_first A).mp hv
  have he := congrArg Marked.base (show A⁻¹ • mark hn hk F = mark hn hk G by rw [← h,inv_smul_smul])
  have hf := (slForm_pull A (mark hn hk F).base).symm.trans (congrArg Subtype.val he)
  rw [hb] at hf
  change substitution (unipotent b : GL₂) (hermitianCoordinates.symm F.val) = hermitianCoordinates.symm G.val at hf
  exact ⟨b,hb,hermitianCoordinates.symm.injective ((pull_shear _ _).symm.trans hf)⟩

private theorem marked_iff {n k : ℕ} (hn : 0<n) (hk : 0<k) (F G : Slice n k) :
    cl SL (mark hn hk F) = cl SL (mark hn hk G) ↔ ∃ b, shear F.val b = G.val := by
  rw [cl_eq]
  constructor
  · rintro ⟨A,h⟩; obtain ⟨b,_,hb⟩ := normalized_eq hn hk F G A h; exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    let A := unipotent b
    have H : A⁻¹ • mark hn hk F = mark hn hk G := by
      apply Marked.ext
      · apply Subtype.ext; rw [show (A⁻¹ • mark hn hk F).base = toEffective A⁻¹ • (mark hn hk F).base from rfl,slForm_pull]
        exact (pull_shear F.val b).trans (congrArg hermitianCoordinates.symm hb)
      · have hv : column A first = first := (fixes_first A).mpr ⟨b,rfl⟩
        change column A⁻¹ first = first
        conv_lhs => rw [← hv,← column_mul]
        simp
    exact ⟨A,by rw [← H,smul_inv_smul]⟩

/-- Orbit classes of determinant-n Hermitian forms with a primitive marked
representation of k are counted by the norm congruence modulo k. -/
noncomputable def markedClasses (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    Classes SL (Marked n k) ≃ Euler.Roots k (-(n : ZMod k)) := by
  let f : Quotient (shearOrbit n k hk) → Classes SL (Marked n k) :=
    Quotient.lift (fun F => cl SL (mark hn hk F)) (fun F G h => (marked_iff hn hk F G).mpr h)
  have bij : Function.Bijective f := by
    constructor
    · intro a b; induction a using Quotient.inductionOn with | _ F =>
      induction b using Quotient.inductionOn with | _ G =>
      exact fun he => Quotient.sound ((marked_iff hn hk F G).mp he)
    · intro q; induction q using Quotient.inductionOn' with | _ p =>
      obtain ⟨F,A,h⟩ := normalize_mark hn hk p
      exact ⟨Quotient.mk _ F,cl_eq.mpr ⟨A⁻¹,by rw [h,inv_smul_smul]⟩⟩
  exact (Equiv.ofBijective f bij).symm.trans (congruenceClasses n k hk)

theorem marked_free {n k : ℕ} (hn : 0<n) (hk : 0<k) (p : Marked n k) (A : SL) (h : A • p = p) : A=1 := by
  obtain ⟨F,B,rfl⟩ := normalize_mark hn hk p
  have e : (B⁻¹*A*B) • mark hn hk F = mark hn hk F := by simp [mul_smul,h]
  obtain ⟨b,he,hb⟩ := normalized_eq hn hk F F _ e
  have hz := shear_free hk F hb
  have hu : unipotent (0:O) = 1 := by
    apply Subtype.ext; ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  rw [hz,hu] at he
  calc A = B*(B⁻¹*A*B)*B⁻¹ := by group
       _ = 1 := by rw [he]; simp

/-- Forgetting the marked vector gives an effective projective form class. -/
def baseClass {n k : ℕ} : Classes SL (Marked n k) → ProjectiveClasses n :=
  Quotient.map' Marked.base (fun _ _ ⟨A,hA⟩ => ⟨toEffective A,congrArg Marked.base hA⟩)

private abbrev Above {n : ℕ} (k : ℕ) (x : Forms n) := {p : Marked n k // p.base=x}
private abbrev ClassAbove {n : ℕ} (k : ℕ) (x : Forms n) :=
  {q : Classes SL (Marked n k) // baseClass q=cl effective x}

private def markClass {n k : ℕ} (x : Forms n) (p : Above k x) : ClassAbove k x :=
  ⟨cl SL p.val,congrArg (cl effective) p.prop⟩

private theorem markClass_onto {n k : ℕ} (x : Forms n) : Function.Surjective (@markClass n k x) := by
  rintro ⟨q,hq⟩
  induction q using Quotient.inductionOn' with | _ p =>
  obtain ⟨g,hg⟩ := cl_eq.mp hq
  obtain ⟨A,rfl⟩ := toEffective_surjective g
  have hp : (A⁻¹ • p).base=x := by
    change toEffective A⁻¹ • p.base = x
    rw [← hg,map_inv,inv_smul_smul]
  exact ⟨⟨A⁻¹ • p,hp⟩,Subtype.ext (cl_eq.mpr ⟨A⁻¹,rfl⟩)⟩

private noncomputable def markingMultiplicity {n k : ℕ} (hn : 0<n) (hk : 0<k) (x : Forms n)
    (q : ClassAbove k x) : stabilizer SL x ≃ {p : Above k x // markClass x p=q} := by
  let z := (markClass_onto x q).choose
  have hz : markClass x z = q := (markClass_onto x q).choose_spec
  have make (g : stabilizer SL x) : (g.val • z.val).base=x := by
    change g.val • z.val.base=x
    rw [z.prop]; exact g.prop
  let f (g : stabilizer SL x) : {p : Above k x // markClass x p=q} :=
    ⟨⟨g.val • z.val, make g⟩,Subtype.ext ((cl_eq.mpr ⟨g.val,rfl⟩).trans (congrArg Subtype.val hz))⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    have hab : a.val • z.val = b.val • z.val := congrArg (fun p : {p : Above k x // markClass x p=q} => p.val.val) eq
    have h : (b.val⁻¹*a.val) • z.val=z.val := by rw [mul_smul,hab,inv_smul_smul]
    exact Subtype.ext (eq_of_inv_mul_eq_one (marked_free hn hk _ _ h)).symm
  · rintro ⟨p,hp⟩
    obtain ⟨A,hA⟩ := cl_eq.mp (congrArg Subtype.val (hp.trans hz.symm))
    have fix : A • x=x := by
      change toEffective A • x=x
      calc toEffective A • x = toEffective A • z.val.base := congrArg _ z.prop.symm
           _ = (A • z.val).base := rfl
           _ = x := (congrArg Marked.base hA).trans p.prop
    exact ⟨⟨A,fix⟩,Subtype.ext (Subtype.ext hA)⟩

private theorem above_card {n k : ℕ} (hn : 0<n) (hk : 0<k) (x : Forms n) :
    Nat.card (Above k x) = Nat.card (ClassAbove k x) * Nat.card (stabilizer SL x) := by
  let e := (Equiv.sigmaFiberEquiv (@markClass n k x)).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun q => (markingMultiplicity hn hk x q).symm))
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

private def abovePrimitive {n : ℕ} (k : ℕ) (x : Forms n) : Above k x ≃ PrimitiveFiber x.val k where
  toFun p := ⟨p.val.word,p.val.prim,(congrArg (fun y : Forms n => value y.val p.val.word) p.prop.symm).trans p.val.represented⟩
  invFun w := ⟨⟨x,w.val,w.prop.1,w.prop.2⟩,rfl⟩
  left_inv p := Subtype.ext (Marked.ext p.prop.symm rfl)
  right_inv _ := rfl

/-- The factor 2 in the weight is the size of the kernel of the projective
action. Dividing by the full SL stabilizer counts each primitive marked orbit
once, including at the boundary classes. -/
theorem primitive_mass (n k : ℕ) [NeZero n] (hk : 0<k) :
    primitiveCoeffs n k = (Euler.rho n k : ℚ) := by
  classical
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  letI : NeZero k := ⟨hk.ne'⟩
  letI := Fintype.ofFinite (ProjectiveClasses n)
  letI : Finite (Classes SL (Marked n k)) := Finite.of_equiv _ (markedClasses n k hn hk).symm
  let fiber (q : ProjectiveClasses n) := {m : Classes SL (Marked n k) // baseClass m=q}
  have total : (∑ q : ProjectiveClasses n, Nat.card (fiber q)) = Euler.rho n k :=
    (Nat.card_sigma (β := fiber)).symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv (@baseClass n k))).trans
      (Nat.card_congr (markedClasses n k hn hk)))
  rw [← total,Nat.cast_sum]
  change (if k=0 then 0 else ∑ a : ProjectiveClasses n, classWeight a * (Nat.card (PrimitiveFiber a.out.val k):ℚ)) = _
  rw [if_neg hk.ne']
  apply Finset.sum_congr rfl
  intro q _
  have eo : order effective q = Nat.card (stabilizer effective q.out) := by
    conv_lhs => rw [← q.out_eq']
    rfl
  have eq : cl effective q.out=q := q.out_eq'
  have ef : ClassAbove k q.out ≃ fiber q := Equiv.subtypeEquivRight (fun m => by rw [eq])
  have e := (Nat.card_congr (abovePrimitive k q.out)).symm.trans (above_card hn hk q.out)
  rw [Nat.card_congr ef,sl_stabilizer_card] at e
  have hpos : (Nat.card (stabilizer effective q.out) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [classWeight,eo,e]
  push_cast
  field_simp

theorem primitive_coefficients (n : ℕ) [NeZero n] :
    primitiveCoeffs n = (Dirichlet.roots n : ArithmeticFunction ℚ) := by
  ext k
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  · simp [primitive_mass n k hk, ArithmeticFunction.intCoe_apply, Dirichlet.roots_apply n hk.ne']

/-- The arithmetic unfolding of the full Epstein coefficient, before taking
residues. Its content factor is independent of the determinant. -/
theorem vector_coefficients (n : ℕ) [NeZero n] :
    vectorCoeffs n = contentCoeffs * (Dirichlet.roots n : ArithmeticFunction ℚ) := by
  rw [vectorCoeffs_convolution,primitive_coefficients]

end MOResearchNotes.SixProducts.Unfolding
