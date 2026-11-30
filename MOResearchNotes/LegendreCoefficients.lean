import Mathlib
/-! # The finite-field entries in Sun's determinant

The sign reversal on the Fourier coefficients comes from multiplying by the
primitive root. Multiplication by a square changes the ordering of the
columns of the original integer matrix. -/
namespace MOResearchNotes.LegendreCoefficients
open Finset
variable {p k : ℕ} [Fact p.Prime]

def squareAt (g : ZMod p) (i : ZMod (2*(k+1))) : ZMod p := (g^2)^i.val

noncomputable def coefficient (g : ZMod p) (i : ZMod (2*(k+1))) : ℤ :=
  quadraticChar (ZMod p) (squareAt g i + g)

lemma generator_nonzero {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1))) : g ≠ 0 := by
  intro h; have := hg.pow_eq_one
  simp [h,zero_pow (by omega : 4*(k+1)≠0)] at this

theorem primitive_character (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (4*(k+1))) : quadraticChar (ZMod p) g = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rw [ZMod.euler_criterion p (generator_nonzero hg)]
  apply hg.pow_ne_one_of_pos_of_lt <;> omega

private lemma minus_one (hp : p=4*(k+1)+1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
  rw [ZMod.euler_criterion p (neg_ne_zero.mpr one_ne_zero),show p/2=2*(k+1) by omega,pow_mul]
  simp

private lemma square_char (g : ZMod p) (hg : g≠0) (i : ZMod (2*(k+1))) :
    quadraticChar (ZMod p) (squareAt g i) = 1 := by
  unfold squareAt
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact quadraticChar_sq_one' (pow_ne_zero _ hg)

theorem coefficient_unit (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (4*(k+1))) (i : ZMod (2*(k+1))) :
    coefficient g i = 1 ∨ coefficient g i = -1 := by
  apply quadraticChar_dichotomy
  intro h
  have eq : squareAt g i = (-1)*g := by linear_combination h
  have hc := congrArg (quadraticChar (ZMod p)) eq
  rw [square_char g (generator_nonzero hg),map_mul,minus_one hp,primitive_character hp hg] at hc
  norm_num at hc

private lemma pow_add_index {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {z : F} (hz : z^n=1) (a b : ZMod n) : z^(a+b).val=z^a.val*z^b.val := by
  rw [ZMod.val_add,← pow_add]
  set v := a.val+b.val
  conv_rhs => rw [← Nat.mod_add_div v n,pow_add,pow_mul,hz,one_pow,mul_one]

theorem coefficient_reflection (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (4*(k+1))) (i : ZMod (2*(k+1))) :
    coefficient g (1-i) = -coefficient g i := by
  have hpow : (g^2)^(2*(k+1))=1 := by rw [←pow_mul,show 2*(2*(k+1))=4*(k+1) by omega];exact hg.pow_eq_one
  have hpairs : squareAt g (1-i) * squareAt g i = g^2 := by
    unfold squareAt
    rw [←pow_add_index hpow,sub_add_cancel,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega),pow_one]
  have eq : (squareAt g (1-i)+g)*squareAt g i = g*(squareAt g i+g) := by
    linear_combination hpairs
  have hc := congrArg (quadraticChar (ZMod p)) eq
  simp only [map_mul,square_char g (generator_nonzero hg),mul_one,primitive_character hp hg,neg_one_mul] at hc
  exact hc

/-- A primitive root exists for the actual prime field. -/
theorem exists_generator (hp : p=4*(k+1)+1) : ∃ g : ZMod p, IsPrimitiveRoot g (4*(k+1)) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  have h := IsPrimitiveRoot.orderOf (g : ZMod p)
  rwa [orderOf_units,hg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    Nat.totient_prime (Fact.out : p.Prime),show p-1=4*(k+1) by omega] at h

abbrev Half (p : ℕ) := Fin ((p-1)/2+1)

/-- The index of the pair {z,-z}, with the zero pair included. -/
def representative (hp : p=4*(k+1)+1) (z : ZMod p) : Half p :=
  ⟨z.valMinAbs.natAbs, by have := z.natAbs_valMinAbs_le; omega⟩

lemma representative_index (hp : p=4*(k+1)+1) (i : Half p) :
    representative hp (i.val : ZMod p) = i := by
  apply Fin.ext
  change ((i.val : ZMod p).valMinAbs).natAbs = i.val
  rw [ZMod.valMinAbs_natCast_of_le_half (by have := i.isLt; unfold Half at i; omega)]
  simp

private lemma representative_mul (hp : p=4*(k+1)+1) (s z : ZMod p) :
    representative hp (s*((representative hp z).val : ZMod p)) = representative hp (s*z) := by
  change representative hp (s*(z.valMinAbs.natAbs : ZMod p)) = _
  rw [ZMod.natCast_natAbs_valMinAbs]
  split_ifs
  · rfl
  · apply Fin.ext
    simp [representative,mul_neg,ZMod.natAbs_valMinAbs_neg]

private def columnPerm (hp : p=4*(k+1)+1) (s : ZMod p) (hs : s≠0) : Half p ≃ Half p where
  toFun i := representative hp (s*(i.val : ZMod p))
  invFun i := representative hp (s⁻¹*(i.val : ZMod p))
  left_inv i := by
    dsimp only
    rw [representative_mul,←mul_assoc,inv_mul_cancel₀ hs,one_mul,representative_index]
  right_inv i := by
    dsimp only
    rw [representative_mul,←mul_assoc,mul_inv_cancel₀ hs,one_mul,representative_index]

noncomputable def matrix (p : ℕ) [Fact p.Prime] (d : ℤ) : Matrix (Half p) (Half p) ℤ :=
  fun i j => legendreSym p ((i.val : ℤ)^2 + d*(j.val:ℤ)^2)

private lemma column_square (hp : p=4*(k+1)+1) (s : ZMod p) (hs : s≠0) (i : Half p) :
    (((columnPerm hp s hs i).val : ZMod p)^2) = (s*(i.val : ZMod p))^2 := by
  change (((s*(i.val : ZMod p)).valMinAbs.natAbs : ZMod p)^2) = _
  rw [ZMod.natCast_natAbs_valMinAbs]
  split_ifs <;> simp

/-- All quadratic nonresidues give the same absolute determinant, including
the border row and column of Sun's matrix. -/
theorem absolute_independence (hp : p=4*(k+1)+1) (g d : ℤ)
    (hg : legendreSym p g = -1) (hd : legendreSym p d = -1) :
    |(matrix p d).det| = |(matrix p g).det| := by
  change quadraticChar (ZMod p) (g : ZMod p) = -1 at hg
  change quadraticChar (ZMod p) (d : ZMod p) = -1 at hd
  have gne : (g : ZMod p) ≠ 0 := by intro h; rw [h,quadraticChar_zero] at hg; norm_num at hg
  have dne : (d : ZMod p) ≠ 0 := by intro h; rw [h,quadraticChar_zero] at hd; norm_num at hd
  have hc := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ (d : ZMod p) gne)
  rw [map_mul,hg,hd] at hc
  obtain ⟨s,hs⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero dne gne)).mp
    (by linarith : quadraticChar (ZMod p) ((d:ZMod p)/g)=1)
  have sne : s≠0 := by intro hz; rw [hz,mul_zero] at hs; exact div_ne_zero dne gne hs
  have hrel : (d : ZMod p) = (g : ZMod p)*s^2 := by
    have := (div_eq_iff gne).mp hs
    linear_combination this
  have hmat : matrix p d = (matrix p g).submatrix (Equiv.refl _) (columnPerm hp s sne) := by
    ext i j
    simp only [matrix,Matrix.submatrix_apply,Equiv.refl_apply,legendreSym,Int.cast_add,Int.cast_pow,
      Int.cast_mul,Int.cast_natCast]
    rw [column_square,hrel]
    congr 1
    ring
  rw [hmat,Matrix.abs_det_submatrix_equiv_equiv]

end MOResearchNotes.LegendreCoefficients
