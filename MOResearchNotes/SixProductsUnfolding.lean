import MOResearchNotes.SixProductsProjective
import MOResearchNotes.SixProductsEuler
import MOResearchNotes.SixProductsForms

/-! Primitive marked vectors and the congruence slice in the unfolding of the
Epstein sum. The integral determinant-one substitutions fixing (1,0) are
exactly the upper unipotent shears. -/

namespace MOResearchNotes.SixProducts.Unfolding
open Projective Groups Matrix

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) O
def first : Vec := ![1,0]

def primitive (v : Vec) : Prop := IsCoprime (v 0) (v 1)

/-- Bézout's identity completes a primitive column to determinant one. -/
theorem first_column_iff (v : Vec) :
    primitive v ↔ ∃ A : SL, (A : Mat) *ᵥ first = v := by
  constructor
  · rintro ⟨r,s,he⟩
    refine ⟨⟨!![v 0,-s;v 1,r],?_⟩,?_⟩
    · simp [Matrix.det_fin_two,← he]; ring
    · funext i; fin_cases i <;> simp [first, Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rintro ⟨A,rfl⟩
    refine ⟨A 1 1,-A 0 1,?_⟩
    have H := A.property
    rw [Matrix.det_fin_two] at H
    simpa [first, Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm,sub_eq_add_neg] using H

def unipotent (b : O) : SL := ⟨!![1,b;0,1], by simp [Matrix.det_fin_two]⟩

theorem fixes_first (A : SL) :
    (A : Mat) *ᵥ first = first ↔ ∃ b, A = unipotent b := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [first,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h₀ h₁
    have h₂ := A.property
    rw [Matrix.det_fin_two] at h₂
    simp only [h₀,h₁,one_mul,mul_zero,sub_zero] at h₂
    exact ⟨A 0 1,Subtype.ext (by ext i j : 1; fin_cases i <;> fin_cases j <;> simp [unipotent,h₀,h₁,h₂,Fin.isValue])⟩
  · rintro ⟨b,rfl⟩; funext i; fin_cases i <;> simp [unipotent,first,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

def shear (H : HermitianCoefficients) (b : O) : HermitianCoefficients where
  left := H.left
  right := H.right + (2*H.u+H.v)*b.re + (-2*H.v-H.u)*b.im + H.left*Projective.norm b
  u := H.u+H.left*b.re
  v := H.v-H.left*b.im

theorem shear_det (H : HermitianCoefficients) (b : O) : (shear H b).det = H.det := by
  unfold shear HermitianCoefficients.det Projective.norm; ring

/-- The formula on coefficients really is the integral change of variables
(u,v) ↦ (u+bv,v). -/
theorem shear_value (H : HermitianCoefficients) (b u v : O) :
    form (hermitianCoordinates.symm (shear H b)) u v =
      form (hermitianCoordinates.symm H) (u+b*v) v := by
  dsimp [hermitianCoordinates,shear,form,Projective.norm,ω,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

abbrev Slice (n k : ℕ) := {H : HermitianCoefficients // H.left = k ∧ H.det = n}

def offDiagonal (H : HermitianCoefficients) : O := ⟨H.u,-H.v⟩

theorem det_norm (H : HermitianCoefficients) : H.det = H.left*H.right - Projective.norm (offDiagonal H) := by
  dsimp [HermitianCoefficients.det,Projective.norm,offDiagonal]; ring

/-- The slice consists entirely of positive definite forms at positive n,k. -/
theorem slice_positive {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (H : Slice n k) :
    Forward (hermitianCoordinates.symm H.val) := by
  rw [forward_iff_hermitian,Equiv.apply_symm_apply,H.property.1,H.property.2]
  exact ⟨by exact_mod_cast hk,by exact_mod_cast hn⟩

def label {n k : ℕ} (H : Slice n k) : Euler.Roots k (-(n : ZMod k)) := by
  refine ⟨((H.val.u : ZMod k),(-H.val.v : ZMod k)),?_⟩
  have he := congrArg (Int.cast : ℤ → ZMod k) (det_norm H.val)
  rw [H.property.2,H.property.1] at he
  simp [Projective.norm,offDiagonal] at he
  dsimp [Euler.norm]
  linear_combination he

theorem label_eq_iff {n k : ℕ} (hk : 0 < k) (F G : Slice n k) :
    label F = label G ↔ ∃ b, shear F.val b = G.val := by
  constructor
  · intro h
    have hr := congrArg (fun z : Euler.Roots k (-(n : ZMod k)) => z.val.1) h
    have hi := congrArg (fun z : Euler.Roots k (-(n : ZMod k)) => z.val.2) h
    change (F.val.u : ZMod k) = G.val.u at hr
    change -(F.val.v : ZMod k) = -G.val.v at hi
    obtain ⟨r,er⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hr
    obtain ⟨s,es⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (neg_inj.mp hi)
    let b : O := ⟨r,-s⟩
    have e₀ : (shear F.val b).left=G.val.left := F.property.1.trans G.property.1.symm
    have e₁ : (shear F.val b).u=G.val.u := by change F.val.u+F.val.left*r = _; rw [F.property.1]; omega
    have e₂ : (shear F.val b).v=G.val.v := by change F.val.v-F.val.left*(-s) = _; rw [F.property.1]; linarith
    have ed := (shear_det F.val b).trans (F.property.2.trans G.property.2.symm)
    change (shear F.val b).left*(shear F.val b).right - _ = G.val.left*G.val.right-_ at ed
    unfold HermitianCoefficients.det at ed
    rw [e₀,e₁,e₂] at ed
    have e₃ : (shear F.val b).right=G.val.right := by
      apply mul_left_cancel₀ (a := G.val.left) (by rw [G.property.1]; exact_mod_cast hk.ne')
      linarith
    have extc (X Y : HermitianCoefficients) (l : X.left=Y.left) (r : X.right=Y.right)
        (u : X.u=Y.u) (v : X.v=Y.v) : X=Y := by cases X; cases Y; simp_all
    exact ⟨b,extc _ _ e₀ e₃ e₁ e₂⟩
  · rintro ⟨b,hb⟩
    apply Subtype.ext; apply Prod.ext
    · change (F.val.u : ZMod k) = G.val.u
      rw [← hb]; simp [shear,F.property.1]
    · change -(F.val.v : ZMod k) = -G.val.v
      rw [← hb]; simp [shear,F.property.1]

theorem shear_free {n k : ℕ} (hk : 0 < k) (F : Slice n k) {b : O}
    (h : shear F.val b = F.val) : b = 0 := by
  have hr := congrArg HermitianCoefficients.u h
  have hi := congrArg HermitianCoefficients.v h
  have hn : F.val.left ≠ 0 := by rw [F.property.1]; exact_mod_cast hk.ne'
  change F.val.u+F.val.left*b.re = F.val.u at hr
  change F.val.v-F.val.left*b.im = F.val.v at hi
  have hr' : F.val.left*b.re = 0 := by omega
  have hi' : F.val.left*b.im = 0 := by omega
  ext <;> simp_all

theorem label_surjective {n k : ℕ} (hk : 0 < k) : Function.Surjective (@label n k) := by
  letI : NeZero k := ⟨hk.ne'⟩
  rintro ⟨⟨x,y⟩,h⟩
  let z : O := ⟨x.val,y.val⟩
  have hd : (k : ℤ) ∣ (n : ℤ) + Projective.norm z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
    simp [Projective.norm,z]
    change x^2-x*y+y^2 = -(n : ZMod k) at h
    linear_combination h
  obtain ⟨C,hC⟩ := hd
  refine ⟨⟨⟨k,C,z.re,-z.im⟩,rfl,?_⟩,?_⟩
  · change (k : ℤ)*C-(z.re^2+z.re*(-z.im)+(-z.im)^2)=n
    unfold Projective.norm at hC; linarith
  · apply Subtype.ext; apply Prod.ext <;> simp [label,z]

def shearOrbit (n k : ℕ) (hk : 0 < k) : Setoid (Slice n k) where
  r F G := ∃ b, shear F.val b = G.val
  iseqv := by
    refine ⟨fun F => (label_eq_iff hk F F).mp rfl, ?_, ?_⟩
    · intro F G h; exact (label_eq_iff hk G F).mp ((label_eq_iff hk F G).mpr h).symm
    · intro F G H h₁ h₂
      exact (label_eq_iff hk F H).mp (((label_eq_iff hk F G).mpr h₁).trans ((label_eq_iff hk G H).mpr h₂))

/-- At fixed first vector, two marked forms determine the same congruence
class precisely when an integral determinant-one shear carries one to the
other. Every residue occurs, with trivial stabilizer. -/
noncomputable def congruenceClasses (n k : ℕ) (hk : 0 < k) :
    Quotient (shearOrbit n k hk) ≃ Euler.Roots k (-(n : ZMod k)) :=
  (Quotient.congrRight (fun F G => (label_eq_iff hk F G).symm)).trans
    (Setoid.quotientKerEquivOfSurjective _ (label_surjective hk))

theorem slice_count (n k : ℕ) (hk : 0 < k) :
    Nat.card (Quotient (shearOrbit n k hk)) = Euler.rho n k :=
  Nat.card_congr (congruenceClasses n k hk)

end MOResearchNotes.SixProducts.Unfolding
