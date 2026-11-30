import MOResearchNotes.LegendreCoefficients

/-! # Reduction of the bordered determinant modulo p

Euler's criterion turns the Legendre matrix into a matrix of powers of sums.
Two Vandermonde matrices and a diagonal of binomial coefficients then show
that its determinant remains nonzero in the prime field. -/
namespace MOResearchNotes.SunNonvanishing
open MOResearchNotes.LegendreCoefficients Matrix Finset

private theorem powers_of_sums {F : Type*} [Field F] {n : ℕ} (a b : Fin (n+1) → F)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : ∀ i : Fin (n+1), (n.choose i.val : F) ≠ 0) :
    (Matrix.of (fun i j => (a i + b j)^n)).det ≠ 0 := by
  classical
  let diag : Fin (n+1) → F := fun i => n.choose i.val
  let flip := @Fin.revPerm (n+1)
  have he : Matrix.of (fun i j => (a i + b j)^n) =
      (vandermonde a * diagonal diag) * (vandermonde b).transpose.submatrix flip id := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply, add_pow,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_diagonal,Matrix.submatrix_apply,Matrix.transpose_apply]
    simp only [Matrix.vandermonde_apply,diag,id_eq]
    have rev : (flip l).val = n-l.val := by
      change l.rev.val = _
      rw [Fin.val_rev]
      omega
    rw [rev]
    ring
  rw [he,Matrix.det_mul, Matrix.det_mul,Matrix.det_diagonal,Matrix.det_permute,
    Matrix.det_transpose]
  apply mul_ne_zero
  · exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hc i)
  · apply mul_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
    rcases Int.units_eq_one_or (Equiv.Perm.sign flip) with h|h <;> simp [h]

private lemma squares_injective {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1) :
    Function.Injective (fun i : Half p => (i.val : ZMod p)^2) := by
  intro i j h
  have ri := representative_index hp i
  have rj := representative_index hp j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ri.symm.trans ((congrArg (representative hp) h).trans rj)
  · have eq : representative hp (i.val : ZMod p) = representative hp (j.val : ZMod p) := by
      rw [h];apply Fin.ext; simp [representative,ZMod.natAbs_valMinAbs_neg]
    exact ri.symm.trans (eq.trans rj)

theorem determinant_nonzero {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1)
    (d : ℤ) (hd : (d : ZMod p) ≠ 0) : (matrix p d).det ≠ 0 := by
  let n := (p-1)/2
  have hn : n < p := by dsimp [n]; omega
  have hc : ∀ i : Fin (n+1), (n.choose i.val : ZMod p) ≠ 0 := by
    intro i h
    have div := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hfac : n.choose i.val ∣ n.factorial :=
      ⟨i.val.factorial*(n-i.val).factorial, by
        rw [←mul_assoc,Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)]⟩
    exact hn.not_ge ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp (div.trans hfac))
  let a (i : Half p) := (i.val : ZMod p)^2
  have hdet := powers_of_sums (n := n) a (fun j => (d : ZMod p)*a j) (squares_injective hp)
    ((mul_right_injective₀ hd).comp (squares_injective hp)) hc
  have he : (Int.castRingHom (ZMod p)).mapMatrix (matrix p d) =
      Matrix.of (fun i j => (a i+(d:ZMod p)*a j)^n) := by
    ext i j
    change (legendreSym p _ : ZMod p) = _
    rw [legendreSym,quadraticChar_eq_pow_of_char_ne_two' (by rw [ZMod.ringChar_zmod_n];omega)]
    simp [a,n,show p/2=(p-1)/2 by omega]
  intro hz
  have h := congrArg (Int.castRingHom (ZMod p)) hz
  rw [RingHom.map_det,he] at h
  exact hdet (by simpa using h)

end MOResearchNotes.SunNonvanishing
