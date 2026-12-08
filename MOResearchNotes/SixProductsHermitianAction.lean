import MOResearchNotes.SixProductsProjective

/-! The action of every integral invertible substitution on Hermitian coefficients. -/
namespace MOResearchNotes.SixProducts.Projective

open Groups Matrix

def off (x : Point) : O := ⟨x 0,-x 1⟩

def hermitianMatrix (x : Point) : Mat :=
  !![((x 0+x 1+x 2 : ℤ):O),off x; bar (off x),((x 0+x 1+x 3 : ℤ):O)]

def adj (A : Mat) : Mat := (A.map bar.toRingHom).transpose

theorem adj_mul (A B : Mat) : adj (A*B) = adj B * adj A := by
  unfold adj
  rw [Matrix.map_mul,Matrix.transpose_mul]

@[simp] theorem adj_adj (A : Mat) : adj (adj A) = A := by
  ext i j : 1
  exact bar_bar _

@[simp] theorem adj_hermitianMatrix (x : Point) : adj (hermitianMatrix x) = hermitianMatrix x := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [adj,hermitianMatrix]

theorem hermitianMatrix_injective : Function.Injective hermitianMatrix := by
  intro x y he
  have a := congrArg (fun M : Mat => (M 0 1).re) he
  have b := congrArg (fun M : Mat => (M 0 1).im) he
  have c := congrArg (fun M : Mat => (M 0 0).re) he
  have d := congrArg (fun M : Mat => (M 1 1).re) he
  simp [hermitianMatrix,off] at a b c d
  funext i
  rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl <;> linarith

def fromMatrix (M : Mat) : Point :=
  hermitianCoordinates.symm ⟨(M 0 0).re,(M 1 1).re,(M 0 1).re,-(M 0 1).im⟩

theorem matrix_fromMatrix (M : Mat) (h : adj M = M) : hermitianMatrix (fromMatrix M) = M := by
  have h₀ : bar (M 0 0) = M 0 0 := congrFun (congrFun h 0) 0
  have h₁ : bar (M 1 1) = M 1 1 := congrFun (congrFun h 1) 1
  have h₂ : bar (M 0 1) = M 1 0 := congrFun (congrFun h 1) 0
  have Hz (z : O) (hz : bar z = z) : z.im = 0 := by
    have := congrArg QuadraticAlgebra.im hz
    change -z.im = z.im at this
    omega
  have hd0 := Hz _ h₀
  have hd1 := Hz _ h₁
  ext i j : 1
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [hermitianMatrix,fromMatrix,hermitianCoordinates,off,←h₂,bar,hd0,hd1] <;> ring

def pull (A : Mat) (x : Point) : Point := fromMatrix (adj A * hermitianMatrix x * A)

@[simp] theorem matrix_pull (A : Mat) (x : Point) :
    hermitianMatrix (pull A x) = adj A * hermitianMatrix x * A := by
  apply matrix_fromMatrix
  simp [adj_mul,mul_assoc]

theorem matrix_value (x : Point) (v : Vec) :
    (value x v : O) = (barVec v) ⬝ᵥ ((hermitianMatrix x) *ᵥ v) := by
  ext <;> simp only [QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,Int.cast_id] <;> simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,barVec,hermitianMatrix,value,form,
    norm,off,ω,bar,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

theorem value_pull (A : Mat) (x : Point) (v : Vec) :
    value (pull A x) v = value x (A *ᵥ v) := by
  have hv : barVec (A *ᵥ v) = (A.map bar.toRingHom) *ᵥ (barVec v) :=
    funext (RingHom.map_mulVec bar.toRingHom A v)
  suffices hh : (value (pull A x) v : O) = (value x (A *ᵥ v) : O) from
    congrArg QuadraticAlgebra.re hh
  rw [matrix_value,matrix_value,matrix_pull,hv]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]
  simp [adj,Matrix.vecMul_transpose]

theorem pull_one (x : Point) : pull 1 x = x := by
  apply hermitianMatrix_injective
  simp [adj]

theorem pull_mul (A B : Mat) (x : Point) : pull (A*B) x = pull B (pull A x) := by
  apply hermitianMatrix_injective
  simp [adj_mul,mul_assoc]

noncomputable def substitution (A : GL₂) : Maps where
  toFun := pull A
  invFun := pull (A⁻¹ : GL₂)
  left_inv x := by
    rw [← pull_mul,← Matrix.GeneralLinearGroup.coe_mul,mul_inv_cancel]; exact pull_one _
  right_inv x := by
    rw [← pull_mul,← Matrix.GeneralLinearGroup.coe_mul,inv_mul_cancel]; exact pull_one _

theorem represents_substitution (A : GL₂) : Represents (substitution A) A := value_pull A

theorem value_injective {x y : Point} (h : ∀ v, value x v = value y v) : x = y := by
  have a := h ![1,0]
  have b := h ![0,1]
  have c := h ![1,1]
  have d := h ![ω,1]
  change x 0*1 + x 1*1 + x 2*1 + x 3*0 = y 0*1 + y 1*1 + y 2*1 + y 3*0 at a
  change x 0*1 + x 1*1 + x 2*0 + x 3*1 = y 0*1 + y 1*1 + y 2*0 + y 3*1 at b
  change x 0*4 + x 1*3 + x 2*1 + x 3*1 = y 0*4 + y 1*3 + y 2*1 + y 3*1 at c
  change x 0*1 + x 1*0 + x 2*1 + x 3*1 = y 0*1 + y 1*0 + y 2*1 + y 3*1 at d
  funext i
  rcases (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i with rfl|rfl|rfl|rfl <;> linarith

theorem Represents.eq_substitution {g : Maps} {A : GL₂} (h : Represents g A) :
    g = substitution A := by
  apply Equiv.ext
  intro x
  apply value_injective
  intro v
  exact (h x v).trans ((represents_substitution A x v).symm)

theorem hermitianMatrix_det (x : Point) : (hermitianMatrix x).det = (products x:O) := by
  ext <;> simp [hermitianMatrix,Matrix.det_fin_two,off,bar,products,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

theorem products_pull (A : Mat) (x : Point) : products (pull A x) = norm A.det * products x := by
  have he := hermitianMatrix_det (pull A x)
  rw [matrix_pull,Matrix.det_mul,Matrix.det_mul,hermitianMatrix_det,adj,Matrix.det_transpose] at he
  have hb : (A.map bar.toRingHom).det = bar A.det := (bar.map_det A).symm
  rw [hb] at he
  have hh : bar A.det * (products x:O) * A.det = (norm A.det : ℤ) * (products x:O) := by
    rw [← product_bar]; ring
  have hf : (products (pull A x):O) = ((norm A.det * products x : ℤ):O) := by
    simpa [hh] using he.symm
  exact congrArg QuadraticAlgebra.re hf

theorem substitution_products (A : GL₂) (x : Point) : products (substitution A x) = products x := by
  change products (pull A x) = _
  rw [products_pull,show norm (A:Mat).det = 1 from norm_unit A.det,one_mul]

theorem hermitianMatrix_add (x y : Point) :
    hermitianMatrix (x+y) = hermitianMatrix x + hermitianMatrix y := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> ext <;> simp [hermitianMatrix,off,bar] <;> ring

theorem substitution_add (A : GL₂) (x y : Point) :
    substitution A (x+y) = substitution A x + substitution A y := by
  apply hermitianMatrix_injective
  change hermitianMatrix (pull A (x+y)) = hermitianMatrix (pull A x + pull A y)
  simp [hermitianMatrix_add,mul_add,add_mul]

theorem substitution_forward_ones (A : GL₂) : Forward (substitution A (fun _ => 1)) := by
  let e : Vec := ![1,0]
  have hL (x : Point) : (hermitianCoordinates x).left = value x e := by
    change x 0+x 1+x 2 = x 0*1+x 1*1+x 2*1+x 3*0
    ring
  rw [forward_iff_hermitian,hL,represents_substitution,coordinates_det,substitution_products]
  refine ⟨?_,by decide⟩
  let v : Vec := (A:Mat) *ᵥ e
  have hn : v ≠ 0 := by
    intro hv
    have hh := congrArg (fun z : Vec => (↑(A⁻¹) : Mat) *ᵥ z) hv
    change (↑(A⁻¹) : Mat) *ᵥ ((A:Mat) *ᵥ e) = _ at hh
    rw [Matrix.mulVec_mulVec,← Matrix.GeneralLinearGroup.coe_mul,inv_mul_cancel] at hh
    have he : e = 0 := by simpa using hh
    exact (by decide : (1:O) ≠ 0) (congrFun he 0)
  change 0 < 1 * norm (v 0+v 1) + 1 * norm (v 0-ω*v 1) + 1 * norm (v 0) + 1 * norm (v 1)
  have nonzero : norm (v 0) ≠ 0 ∨ norm (v 1) ≠ 0 := by
    by_contra! h
    apply hn
    obtain ⟨a,b⟩ := h
    have ha := (norm_zero_iff _).1 a
    have hb := (norm_zero_iff _).1 b
    funext i; rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;> assumption
  rcases nonzero with H|H <;> have := norm_nonneg (v 0+v 1) <;>
    have := norm_nonneg (v 0-ω*v 1) <;> have := norm_nonneg (v 0) <;> have := norm_nonneg (v 1) <;> omega

/-- Inverse substitution turns the contravariant pullback into a group homomorphism. -/
noncomputable def linearAction : GL₂ →* Maps where
  toFun A := substitution A⁻¹
  map_one' := Equiv.ext (fun x => by change pull (↑((1 : GL₂)⁻¹)) x = x; simp [pull_one])
  map_mul' A B := Equiv.ext fun x => by
    change pull (↑((A*B)⁻¹) : Mat) x = pull (↑(A⁻¹):Mat) (pull (↑(B⁻¹):Mat) x)
    simp [pull_mul]

abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) O

noncomputable def specialAction : SL₂ →* Maps := linearAction.comp Matrix.SpecialLinearGroup.toGL

theorem specialAction_range : specialAction.range = special := by
  ext g
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨(A : GL₂)⁻¹,by simp,represents_substitution _⟩
  · rintro ⟨A,hA,hg⟩
    let B : SL₂ := ⟨(A:Mat),congrArg Units.val hA⟩
    have he : (B : GL₂) = A := Units.ext rfl
    refine ⟨B⁻¹,?_⟩
    change substitution ((Matrix.SpecialLinearGroup.toGL B⁻¹)⁻¹) = g
    rw [map_inv,inv_inv]
    exact he ▸ hg.eq_substitution.symm

private theorem roots_one (t : O) (ht : t^2 = 1) : t = 1 ∨ t = -1 := by
  have hp : (t-1)*(t+1) = 0 := by linear_combination ht
  have hn := norm_mul (t-1) (t+1)
  rw [hp,show norm (0:O) = 0 from rfl] at hn
  rcases mul_eq_zero.mp hn.symm with h|h
  · exact Or.inl (sub_eq_zero.mp ((norm_zero_iff _).1 h))
  · exact Or.inr (eq_neg_of_add_eq_zero_left ((norm_zero_iff _).1 h))

/-- The kernel of the determinant-one action consists precisely of the two
scalar matrices, so projective stabilizers have half the order of SL stabilizers. -/
theorem specialAction_kernel (A : SL₂) :
    specialAction A = 1 ↔ (A : Mat) = 1 ∨ (A : Mat) = -1 := by
  have reverse_apply (g : Maps) : specialAction A = g ↔ substitution (A : GL₂) = g⁻¹ := by
    have hi : specialAction A⁻¹ = substitution (A : GL₂) := by
      change substitution (Matrix.SpecialLinearGroup.toGL A⁻¹)⁻¹ = _
      rw [map_inv,inv_inv]
    rw [← hi,map_inv,_root_.inv_inj]
  rw [reverse_apply,inv_one]
  constructor
  · intro h
    have hr := represents_substitution (A : GL₂)
    rw [h] at hr
    obtain ⟨t,_,hs⟩ := scalar_of_identity hr
    have hd := A.prop
    change (A:Mat) = _ at hs
    rw [hs] at hd
    have ht : t^2=1 := by simpa [Matrix.scalar_apply] using hd
    rcases roots_one t ht with rfl|rfl
    · exact Or.inl (hs.trans (map_one _))
    · exact Or.inr (hs.trans (by rw [map_neg,map_one]))
  · intro h
    rcases h with hp|hm
    · have he : (A:GL₂) = 1 := Units.ext hp
      rw [he]
      exact Equiv.ext pull_one
    · have he : (A:GL₂) = scalarUnit (-1) := by
        apply Units.ext
        change (A:Mat) = Matrix.scalar (Fin 2) (-1)
        rw [map_neg,map_one]; exact hm
      rw [he]
      exact (represents_scalarUnit (-1)).eq_substitution.symm

end MOResearchNotes.SixProducts.Projective
