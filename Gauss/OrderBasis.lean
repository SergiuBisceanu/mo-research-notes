import Gauss.Descent

/-!
# Power-basis coordinates of the cubic order

Evaluation identifies triples with ℤ[ν] for a real root ν of X³ − n
when n is not an integer cube. The integer norm polynomial used throughout
is the determinant of multiplication in this order.
-/

namespace Gauss.PaperOpening

open Descent

noncomputable section

variable {n : ℤ} {ν : ℝ}

theorem irrational_root (hν : ν ^ 3 = n) (hn : ¬ ∃ m : ℤ, m ^ 3 = n) : Irrational ν := by
  refine irrational_nrt_of_notint_nrt 3 n hν ?_ (by decide)
  rintro ⟨m, hm⟩
  apply hn
  rw [hm] at hν
  exact ⟨m, by exact_mod_cast hν⟩

theorem cube_root (hn : 0 < n) :
    ((n : ℝ) ^ (1/3 : ℝ)) ^ 3 = n := by
  simpa using Real.rpow_inv_natCast_pow (x := (n : ℝ)) (n := 3) (by positivity) (by decide)

theorem eval_injective (hν : ν ^ 3 = n) (hi : Irrational ν) :
    Function.Injective (eval ν) := by
  intro x y he
  have hh : eval ν (plus x (scale (-1) y)) = 0 := by
    rw [eval_plus, eval_scale, he]
    simp
  have h := eval_kernel hν hi _ hh
  ext
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.a h
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.b h
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.c h

/-- All the displayed congruence representatives are irrational. -/
theorem irrational_monic (hν : ν ^ 3 = n) (hi : Irrational ν) {v : Triple} (hv : v.c = 1) :
    Irrational (eval ν v) := by
  rintro ⟨q,h⟩
  rw [Rat.cast_def] at h
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have he : eval ν (scale q.den v) = eval ν (const q.num) := by
    rw [eval_scale, Int.cast_natCast, ← h]
    simp [eval, const]
    field_simp
  have hc := congrArg Triple.c (eval_injective hν hi he)
  simp [scale, const, hv, q.den_pos.ne'] at hc

abbrev Order (ν : ℝ) := Algebra.adjoin ℤ ({ν} : Set ℝ)

theorem eval_mem (ν : ℝ) (x : Triple) : eval ν x ∈ Order ν := by
  have hv := Algebra.self_mem_adjoin_singleton ℤ ν
  exact (Order ν).add_mem ((Order ν).add_mem ((Order ν).intCast_mem _)
    ((Order ν).mul_mem ((Order ν).intCast_mem _) hv))
    ((Order ν).mul_mem ((Order ν).intCast_mem _) ((Order ν).pow_mem hv _))

theorem mem_order_iff (hν : ν ^ 3 = n) {x : ℝ} :
    x ∈ Order ν ↔ ∃ t, eval ν t = x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = ν := Set.mem_singleton_iff.mp hy
      exact ⟨⟨0,1,0⟩, by simp [eval]⟩
    | algebraMap r => exact ⟨const r, by simp [eval, const]⟩
    | add x y _ _ hx hy =>
      obtain ⟨s,rfl⟩ := hx
      obtain ⟨t,rfl⟩ := hy
      exact ⟨plus s t, eval_plus ν s t⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s,rfl⟩ := hx
      obtain ⟨t,rfl⟩ := hy
      exact ⟨mul n s t, eval_mul hν s t⟩
  · rintro ⟨t,rfl⟩
    exact eval_mem ν t

def element (ν : ℝ) (x : Triple) : Order ν := ⟨eval ν x, eval_mem ν x⟩

section Polynomial
open Polynomial

private theorem integral (hν : ν ^ 3 = n) : IsIntegral ℤ ν :=
  ⟨X ^ 3 - C n, monic_X_pow_sub_C n (by decide), by
    change aeval ν (X ^ 3 - C n) = 0
    rw [map_sub, aeval_X_pow, aeval_C, hν]; exact sub_self _⟩

theorem minimal (hν : ν ^ 3 = n) (hi : Irrational ν) :
    minpoly ℤ ν = X ^ 3 - C n := by
  have hm : (X ^ 3 - C (n : ℚ)).Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval ν (X ^ 3 - C (n : ℚ)) = 0 := by simp [hν]
  have hirr : Irreducible (X ^ 3 - C (n : ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]; decide
    · intro x hx
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
      apply hi.ne_rat x
      apply (show Odd 3 by decide).pow_inj.mp
      rw [hν]
      exact_mod_cast hx.symm
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral hν), Polynomial.map_sub,
    Polynomial.map_pow, map_X, map_C]
  exact (minpoly.eq_of_irreducible_of_monic hirr he hm).symm

end Polynomial

theorem order_basis (hν : ν ^ 3 = n) (hi : Irrational ν) :
    ∃ b : Module.Basis (Fin 3) ℤ (Order ν), ∀ i, (b i : ℝ) = ν ^ (i : ℕ) := by
  let B := Algebra.adjoin.powerBasis' (integral hν)
  have hd : B.dim = 3 := by
    rw [show B.dim = _ from Algebra.adjoin.powerBasis'_dim (integral hν),
      minimal hν hi, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨B.basis.reindex (finCongr hd), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, show B.gen = _ from
    Algebra.adjoin.powerBasis'_gen (integral hν)]
  rfl


private theorem determinant {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (n : ℤ) (t : Triple) (b : Module.Basis (Fin 3) R S) (f : Triple → S)
    (hc : ∀ x : Triple, f x = x.a • b 0 + x.b • b 1 + x.c • b 2)
    (hmul : ∀ x : Triple, f t * f x = f (mul n t x)) :
    Algebra.norm R (f t) = (norm n t : R) := by
  have h0 : b 0 = f ⟨1,0,0⟩ := by simp [hc]
  have h1 : b 1 = f ⟨0,1,0⟩ := by simp [hc]
  have h2 : b 2 = f ⟨0,0,1⟩ := by simp [hc]
  have he (x : Triple) : b.repr (f x) = x.a • Finsupp.single 0 1 +
      x.b • Finsupp.single 1 1 + x.c • Finsupp.single 2 1 := by
    rw [hc, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      b.repr_self, b.repr_self, b.repr_self]
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, h2, hmul, he]
  simp +decide [mul, Descent.norm, zsmul_eq_mul]
  ring

/-- The displayed norm is the determinant in the power basis, even for
radicands where this order is smaller than the full ring of integers. -/
theorem order_norm (hν : ν ^ 3 = n) (hi : Irrational ν) (t : Triple) :
    Algebra.norm ℤ (element ν t) = norm n t := by
  obtain ⟨b,hb⟩ := order_basis hν hi
  have hc (x : Triple) : element ν x = x.a • b 0 + x.b • b 1 + x.c • b 2 := by
    apply Subtype.ext
    simp [element, eval, hb, zsmul_eq_mul]
  have hmul (x : Triple) : element ν t * element ν x = element ν (mul n t x) :=
    Subtype.ext (eval_mul hν t x).symm
  simpa using determinant n t b (element ν) hc hmul

/-- The element in the field generated by ν over the rationals. -/
def fieldElement (ν : ℝ) (t : Triple) : IntermediateField.adjoin ℚ ({ν} : Set ℝ) := by
  let K := IntermediateField.adjoin ℚ ({ν} : Set ℝ)
  have hv : ν ∈ K := IntermediateField.mem_adjoin_simple_self ℚ ν
  exact ⟨eval ν t, K.add_mem (K.add_mem (K.intCast_mem _)
    (K.mul_mem (K.intCast_mem _) hv)) (K.mul_mem (K.intCast_mem _) (K.toSubalgebra.pow_mem hv 2))⟩

/-- The same polynomial gives the field norm in ℚ(ν). -/
theorem field_norm (hν : ν ^ 3 = n) (hi : Irrational ν) (t : Triple) :
    Algebra.norm ℚ (fieldElement ν t) = (norm n t : ℚ) := by
  have hn : IsIntegral ℚ ν := (integral hν).tower_top
  let B := IntermediateField.adjoin.powerBasis hn
  have hd : B.dim = 3 := by
    change (minpoly ℚ ν).natDegree = 3
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral hν), minimal hν hi,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.natDegree_X_pow_sub_C]
  let b := B.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : (b i : ℝ) = ν ^ (i : ℕ) := by
    unfold b
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  apply determinant n t b (fieldElement ν)
  · intro x
    apply Subtype.ext
    simp [fieldElement, eval, hb, zsmul_eq_mul]
  · exact fun x => Subtype.ext (eval_mul hν t x).symm

end
end Gauss.PaperOpening
