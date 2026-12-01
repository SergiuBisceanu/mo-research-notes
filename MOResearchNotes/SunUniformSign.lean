import MOResearchNotes.SunDeterminantSign

/-! The sign for every nonresidue follows by comparing the two binomial
Vandermonde factorizations in the prime field. -/
namespace MOResearchNotes.SunUniformSign
open Matrix Finset MOResearchNotes.BorderedLegendreDeterminant MOResearchNotes.LegendreCoefficients

private theorem factor_in_parameter {F : Type*} [Field F] (n : ℕ) (a : Fin (n+1) → F)
    (ha : Function.Injective a) (hc : ∀ i : Fin (n+1), (n.choose i.val:F) ≠ 0) :
    ∃ C : F, C ≠ 0 ∧ ∀ d : F,
      (Matrix.of (fun i j => (a i + d*a j)^n)).det =
        C * d^(∑ i : Fin (n+1), i.val) := by
  let V := vandermonde a
  let W := V.transpose.submatrix (@Fin.revPerm (n+1)) id
  let c := fun i : Fin (n+1) => (n.choose i.val:F)
  have he (d : F) : (Matrix.of (fun i j => (a i + d*a j)^n)).transpose =
      V * diagonal (fun i => c i * d^i.val) * W := by
    ext i j
    rw [Matrix.transpose_apply,Matrix.of_apply,add_comm,Matrix.mul_apply,add_pow,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal]
    dsimp only [W,Matrix.submatrix_apply,Matrix.transpose_apply]
    simp only [V,vandermonde_apply,c,id_eq]
    have rev : (Fin.revPerm l).val=n-l.val := by change l.rev.val = _;rw [Fin.val_rev];omega
    rw [rev,mul_pow]
    ring
  have Vnz : V.det≠0 := det_vandermonde_ne_zero_iff.mpr ha
  have Wnz : W.det≠0 := by
    dsimp [W];rw [det_permute,det_transpose]
    apply mul_ne_zero _ Vnz
    rcases Int.units_eq_one_or (Equiv.Perm.sign (@Fin.revPerm (n+1))) with h|h <;> simp [h]
  refine ⟨V.det*(∏ i,c i)*W.det,mul_ne_zero (mul_ne_zero Vnz (prod_ne_zero_iff.mpr fun i _ => hc i)) Wnz,fun d => ?_⟩
  have H := congrArg Matrix.det (he d)
  rw [det_transpose,det_mul,det_mul,det_diagonal,prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at H
  rw [H];ring

/-- All the dependence on the parameter is a monomial after reduction. -/
theorem reduced_monomial {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1) :
    ∃ C : ZMod p, C≠0 ∧ ∀ d : ℤ,
      (borderedDet p d:ZMod p) = C*(d:ZMod p)^((k+1)*(2*(k+1)+1)) := by
  let N := (p-1)/2
  have hN : N=2*(k+1) := by dsimp [N];omega
  let a := fun i : Half p => (i.val:ZMod p)^2
  have hi : Function.Injective a := by
    intro i j h
    have ri := representative_index hp i
    have rj := representative_index hp j
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · exact ri.symm.trans ((congrArg (representative hp) e).trans rj)
    · apply ri.symm.trans (_ : _ = j)
      rw [e];apply Eq.trans _ rj;apply Fin.ext;simp [MOResearchNotes.LegendreCoefficients.representative,ZMod.natAbs_valMinAbs_neg]
  have hc (i : Fin (N+1)) : (N.choose i.val : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have dv : N.choose i.val ∣ N.factorial :=
      ⟨i.val.factorial*(N-i.val).factorial, by
        rw [←mul_assoc,Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)]⟩
    have := ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp (hd.trans dv))
    omega
  obtain ⟨C,hC,H⟩ := factor_in_parameter N a hi hc
  refine ⟨C,hC,fun d => ?_⟩
  have ht : (∑ i : Fin (N+1), i.val) = (k+1)*(2*(k+1)+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (N+1)]
    have B := Finset.sum_range_id_mul_two (N+1)
    rw [Nat.add_sub_cancel] at B
    nlinarith
  rw [←ht,←H]
  change ((matrix p d).det : ZMod p) = _
  rw [Int.cast_det]
  congr 1
  ext i j
  change (legendreSym p _ : ZMod p) = _
  rw [legendreSym,quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n];omega)]
  simp [a,N,show p/2=(p-1)/2 by omega]

/-- Every nonresidue has an intrinsic signed formula, with no discrete
logarithm and no choice of primitive root in its statement. -/
theorem all_signs {p m : ℕ} [Fact p.Prime] (hp : p=4*m+1) (d : ℤ)
    (hd : legendreSym p d = -1) :
    Int.sign (borderedDet p d) =
      Int.sign (((2*m:ℕ)*(Nat.choose (2*m) m:ZMod p)*(d:ZMod p)^m).valMinAbs) := by
  obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := by cases m with
    | zero => have := (Fact.out : p.Prime).two_le;omega
    | succ k => exact ⟨k,rfl⟩
  obtain ⟨g,hg⟩ := exists_generator hp
  have hχ := primitive_character hp hg
  have hgv : legendreSym p (g.val:ℤ) = -1 := by simpa [legendreSym] using hχ
  have hpow (z : ℤ) (hz : legendreSym p z= -1) : (z:ZMod p)^(2*(k+1))=(-1) := by
    have H := congrArg (Int.castRingHom (ZMod p)) hz
    change (quadraticChar (ZMod p) (z:ZMod p):ZMod p)=((-1:ℤ):ZMod p) at H
    rw [quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n];omega)] at H
    simpa [ZMod.card,show p/2=2*(k+1) by omega] using H
  have D := hpow d hd
  have G : g^(2*(k+1))= -1 := by simpa using hpow (g.val:ℤ) hgv
  obtain ⟨C,Cnz,F⟩ := reduced_monomial hp
  let L : ZMod p := C*(-1)^(k+1)
  have Lnz : L ≠ 0 := mul_ne_zero Cnz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have red (z : ℤ) (hz : legendreSym p z= -1) : (borderedDet p z:ZMod p)=L*(z:ZMod p)^(k+1) := by
    rw [F,show (k+1)*(2*(k+1)+1)=(2*(k+1))*(k+1)+(k+1) by ring,pow_add,pow_mul,hpow z hz]
    dsimp [L];ring
  have gred : (borderedDet p (g.val:ℤ):ZMod p)=L*g^(k+1) := by simpa using red _ hgv
  have dabs := absolute_independence hp (g.val:ℤ) d hgv hd
  change |borderedDet p d| = |borderedDet p (g.val:ℤ)| at dabs
  have sign_g := MOResearchNotes.SunDeterminantSign.determinant_sign hp hg
  rcases abs_eq_abs.mp dabs with h|h
  · have e := congrArg (Int.castRingHom (ZMod p)) h
    change (borderedDet p d:ZMod p)=(borderedDet p (g.val:ℤ):ZMod p) at e
    rw [red d hd,gred] at e
    rw [h,mul_left_cancel₀ Lnz e,sign_g]
  · have e := congrArg (Int.castRingHom (ZMod p)) h
    change (borderedDet p d:ZMod p)=((-borderedDet p (g.val:ℤ):ℤ):ZMod p) at e
    rw [Int.cast_neg,red d hd,gred,←mul_neg] at e
    rw [h,mul_left_cancel₀ Lnz e,mul_neg,ZMod.valMinAbs_neg_of_ne_half (by omega),Int.sign_neg,
      Int.sign_neg,sign_g]

end MOResearchNotes.SunUniformSign
