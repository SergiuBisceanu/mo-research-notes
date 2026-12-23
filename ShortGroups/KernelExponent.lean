import ShortGroups.WordGrading

/-!
For two opposite roots with the same coefficient a, let G be the matrix
of their product. In characteristic two the transvections are involutions.
Thus adding G and its inverse leaves just a² in the two diagonal positions.
Raising the sum to the order of the product gives zero, so twice that
order bounds the nilpotence index of a.
-/

namespace ShortGroups.Steinberg.Congruence

open Matrix

variable {R S : Type} [Ring R] [Ring S] [CharP R 2]
  {n : ℕ} [NeZero n] {i j : Fin n}

private theorem opposite (h : i ≠ j) (a : R) :
    let g := (roots n R).x ⟨i,j,h⟩ a * (roots n R).x ⟨j,i,h.symm⟩ a
    matrix n R g + matrix n R g⁻¹ = single i i (a^2) + single j j (a^2) := by
  have inv (p : Root n) : ((roots n R).x p a)⁻¹ = (roots n R).x p a := by
    apply inv_eq_of_mul_eq_one_right
    rw [←Family.add,CharTwo.add_self_eq_zero,Family.at_zero]
  dsimp only
  rw [_root_.mul_inv_rev,inv,inv,map_mul,map_mul,matrix_x,matrix_x]
  change (1 + single i j a) * (1 + single j i a) +
    (1 + single j i a) * (1 + single i j a) = _
  rw [add_mul,one_mul,mul_add,mul_one,single_mul_single_same,
      add_mul,one_mul,mul_add,mul_one,single_mul_single_same,sq]
  have zero := CharTwo.add_self_eq_zero (1 + single i j a + single j i a : Mat n R)
  calc
    _ = ((1 + single i j a + single j i a) + (1 + single i j a + single j i a)) +
        (single i i (a*a) + single j j (a*a)) := by abel
    _ = _ := by rw [zero,zero_add]

omit [CharP R 2] [NeZero n] in
private theorem corner (h : i ≠ j) (a : R) (k : ℕ) :
    ((single i i a + single j j a : Mat n R)^k) i i = a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',add_mul,Matrix.add_apply,single_mul_apply_same,
      single_mul_apply_of_ne _ _ _ _ _ h,add_zero,ih,pow_succ']

/-- The assertion holds for any ring homomorphism in characteristic two
and any pair of distinct indices. -/
theorem nil_kernel_of_exponent (f : R →+* S) (h : i ≠ j)
    (two : IsPGroup 2 (change n f).ker) {m : ℕ} (hm : 0 < m)
    (power : ∀ g : (change n f).ker, g^m = 1) (a : R) (ha : f a = 0) :
    a^(2*m) = 0 := by
  let g := (roots n R).x ⟨i,j,h⟩ a * (roots n R).x ⟨j,i,h.symm⟩ a
  have mem : g ∈ (change n f).ker := by
    rw [MonoidHom.mem_ker,show g = _ from rfl,map_mul,change_x,change_x,
      ha,Family.at_zero,Family.at_zero,one_mul]
  let x : (change n f).ker := ⟨g,mem⟩
  obtain ⟨r,er⟩ := IsPGroup.iff_orderOf.mp two x
  have b : 2^r ≤ m := er.symm.le.trans (orderOf_le_of_pow_eq_one hm (power x))
  have e : x^(2^r) = 1 := er ▸ pow_orderOf_eq_one x
  have eg : g^(2^r) = 1 := congrArg Subtype.val e
  have es : (matrix n R g + matrix n R g⁻¹)^(2^r) = 0 := by
    rw [add_pow_char_pow_of_commute 2 r ((Commute.refl g).inv_right.map _),
      ←map_pow,←map_pow,inv_pow,eg,inv_one,map_one,CharTwo.add_self_eq_zero]
  rw [opposite h a] at es
  apply pow_eq_zero_of_le (Nat.mul_le_mul_left 2 b)
  rw [pow_mul,←corner h,es]
  rfl

end ShortGroups.Steinberg.Congruence

namespace ShortGroups.WordGrading

open PowerWitness Steinberg.Congruence

theorem nil_of_exponent {A : Type} (T : Transfer.Table A)
    (two : IsPGroup 2 (change 12 (aug T)).ker)
    (ex : ∃ m : ℕ, 0 < m ∧ ∀ g : (change 12 (aug T)).ker, g^m = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : Base T, aug T a = 0 → a^n = 0 := by
  letI : CharP (Base T) 2 := baseChar T
  obtain ⟨m,hm,power⟩ := ex
  exact ⟨2*m,by positivity,nil_kernel_of_exponent (aug T)
    (by decide : (0 : Fin 12) ≠ 1) two hm power⟩

end ShortGroups.WordGrading
