import MOResearchNotes.BorderedLegendreDeterminant
import MOResearchNotes.LegendreCoefficients

/-! Character diagonalization of the actual bordered Legendre matrix. -/
namespace MOResearchNotes.SunSpectrum
open MOResearchNotes.BorderedLegendreDeterminant Matrix Polynomial Finset
open scoped BigOperators Classical

section Circulant
variable {K : Type*} [Field K] [CharZero K]

def circ {n : ℕ} (a : ZMod n → K) : Matrix (ZMod n) (ZMod n) K := fun i j => a (i-j)

def border {n : ℕ} (a : ZMod n → K) : Matrix (Unit ⊕ ZMod n) (Unit ⊕ ZMod n) K :=
  fromBlocks 0 (fun _ _ => -1) (fun _ _ => 1) (circ a)

/-- Two unit triangular block operations replace the border by adding one
to every entry of the inner circulant. -/
theorem border_det {n : ℕ} [NeZero n] (a : ZMod n → K) (ha : ∑ i,a i=0) :
    (border a).det=(circ (fun i => a i+1)).det := by
  classical
  let r : Matrix Unit (ZMod n) K := fun _ _ => 1
  let c : Matrix (ZMod n) Unit K := fun _ _ => 1
  let l : Matrix Unit (ZMod n) K := fun _ _ => (n:K)⁻¹
  let A := circ (fun i => a i+1)
  have hn : (n:K)≠0 := by exact_mod_cast NeZero.ne n
  have hc : c*r+circ a=A := by
    ext i j
    simp [c,r,A,circ,Matrix.mul_apply,add_comm]
  have hlc : l*c=1 := by
    ext i j
    cases i; cases j
    simp [l,c,Matrix.mul_apply,ZMod.card,hn]
  have hlA : l*A=r := by
    ext i j
    have hs : ∑ x, a (x-j) = 0 := ((Equiv.subRight j).sum_comp a).trans ha
    simp only [l,A,r,Matrix.mul_apply,circ]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,hs]
    simp [ZMod.card,hn]
  let L : Matrix (Unit ⊕ ZMod n) (Unit ⊕ ZMod n) K := fromBlocks 1 l 0 1
  let R : Matrix (Unit ⊕ ZMod n) (Unit ⊕ ZMod n) K := fromBlocks 1 r 0 1
  have hB : border a=fromBlocks (0:Matrix Unit Unit K) (-r) c (circ a) := rfl
  have hLR : L*(border a*R) = fromBlocks (1:Matrix Unit Unit K) 0 c A := by
    simp only [L,R,hB,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,
      Matrix.one_mul,zero_add,add_zero,hc,hlc,hlA,neg_add_cancel]
  have h := congrArg Matrix.det hLR
  simpa only [det_mul,L,R,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,
    mul_one,one_mul] using h

noncomputable def waves {n : ℕ} (ζ : K) : Matrix (ZMod n) (ZMod n) K :=
  fun i j => (ζ^i.val)^j.val

omit [CharZero K] in
private theorem waves_det_ne_zero {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (waves (n := n) ζ).det≠0 := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    change (vandermonde (fun i : Fin (n+1) => ζ^i.val)).det≠0
    exact det_vandermonde_ne_zero_iff.mpr (fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h))

omit [CharZero K] in
theorem circ_det {n : ℕ} [NeZero n] (a : ZMod n → K) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (circ a).det = ∏ i : ZMod n, ∑ j : ZMod n, a j*(ζ^i.val)^j.val := by
  classical
  let d := fun i : ZMod n => ∑ j : ZMod n, a j*(ζ^i.val)^j.val
  have hmat : waves ζ * circ a = diagonal d * waves ζ := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    change (∑ x : ZMod n, (ζ^i.val)^x.val*a (x-j)) = _* (ζ^i.val)^j.val
    rw [← Equiv.sum_comp (Equiv.addRight j) (fun x : ZMod n => (ζ^i.val)^x.val*a (x-j))]
    change (∑ x : ZMod n, (ζ^i.val)^(x+j).val*a (x+j-j)) = _
    simp only [add_sub_cancel_right]
    change _ = (∑ b, a b*(ζ^i.val)^b.val)*(ζ^i.val)^j.val
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    have hi : (ζ^i.val)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    rw [pow_index_add _ hi]
    ring
  have he := congrArg Matrix.det hmat
  rw [det_mul,det_mul,det_diagonal,mul_comm (waves ζ).det] at he
  exact mul_right_cancel₀ (waves_det_ne_zero hζ) he

omit [CharZero K] in
private theorem sum_roots_powers {n : ℕ} [NeZero n] (z : K) (hz : z^n=1) (hz₁ : z≠1) :
    (∑ j : ZMod n, z^j.val) = 0 := by
  have he : (∑ j : ZMod n, z^j.val)=∑ j ∈ range n, z^j := by
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ n => exact Fin.sum_univ_eq_sum_range (z^·) (n+1)
  rw [he]
  have h := geom_sum_mul z n
  rw [hz,sub_self,mul_eq_zero] at h
  exact h.resolve_right (sub_ne_zero.mpr hz₁)

theorem border_spectrum {n : ℕ} [NeZero n] (a : ZMod n → ℤ) (ha : ∑ i,a i=0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (border (fun i => (a i:K))).det =
      (n:K)*∏ z ∈ (nthRootsFinset n (1:K)).erase 1, aeval z (fourier a) := by
  classical
  have hcast : ∑ i, (a i:K)=0 := by exact_mod_cast ha
  rw [border_det _ hcast,circ_det _ hζ]
  let d := fun i : ZMod n => ∑ j, ((a j:K)+1)*(ζ^i.val)^j.val
  change (∏ i : ZMod n,d i) = _
  rw [←Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (0 : ZMod n))]
  have d0 : d 0 = (n:K) := by simp [d,Finset.sum_add_distrib,hcast,ZMod.card]
  rw [d0]
  congr 1
  apply Finset.prod_nbij (fun j : ZMod n => ζ^j.val)
  · intro j hj
    have h₀ : j.val≠0 := by simpa using (Finset.mem_erase.mp hj).1
    refine Finset.mem_erase.mpr ⟨hζ.pow_ne_one_of_pos_of_lt h₀ (ZMod.val_lt j),?_⟩
    rw [mem_nthRootsFinset (NeZero.pos n),←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  · intro i _ j _ hij
    exact ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) hij)
  · intro z hz
    obtain ⟨hz₁,hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨j,hj,hp⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset (NeZero.pos n) _).mp hz')
    have hj₀ : j≠0 := by rintro rfl; simp at hp;exact hz₁ hp.symm
    refine ⟨(j:ZMod n), Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩, ?_⟩
    · intro he
      apply hj₀
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hj] using congrArg ZMod.val he
    · simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hj] using hp
  · intro j hj
    have hn : ζ^j.val≠1 := hζ.pow_ne_one_of_pos_of_lt
      (by simpa using (Finset.mem_erase.mp hj).1) (ZMod.val_lt j)
    have ht : (ζ^j.val)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    simp [d,eval_fourier,add_mul,Finset.sum_add_distrib,sum_roots_powers _ ht hn]

end Circulant
section Legendre

open MOResearchNotes.LegendreCoefficients

private def position {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1) (g : ZMod p) :
    Unit ⊕ ZMod (2*(k+1)) → Half p
  | .inl _ => ⟨0,by omega⟩
  | .inr j => representative hp (g^j.val)

private theorem position_sq {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1)
    (g : ZMod p) (j : ZMod (2*(k+1))) :
    (((position hp g (.inr j)).val : ZMod p)^2) = (g^2)^j.val := by
  change (((g^j.val).valMinAbs.natAbs : ZMod p)^2) = _
  rw [ZMod.natCast_natAbs_valMinAbs];split_ifs <;> simp [←pow_mul,Nat.mul_comm]

private noncomputable def indexEquiv {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1)
    {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1))) : Unit ⊕ ZMod (2*(k+1)) ≃ Half p := by
  apply Equiv.ofBijective (position hp g)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j hij
    have H := congrArg (fun t : Half p => (t.val : ZMod p)^2) hij
    dsimp only at H
    have hgen : IsPrimitiveRoot (g^2) (2*(k+1)) := IsPrimitiveRoot.pow (by omega) hg (by omega)
    have hne (u : ZMod (2*(k+1))) : (g^2)^u.val≠0 := pow_ne_zero _ (pow_ne_zero _ (generator_nonzero hg))
    cases i with
    | inl x =>
      cases j with
      | inl y => congr
      | inr y => rw [position_sq] at H; exact False.elim (hne y (by simpa [position] using H.symm))
    | inr x =>
      cases j with
      | inl y => rw [position_sq] at H; exact False.elim (hne x (by simpa [position] using H))
      | inr y =>
        rw [position_sq,position_sq] at H
        exact congrArg Sum.inr (ZMod.val_injective _ (hgen.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) H))
  · simp [Half,ZMod.card,hp]
    omega

private theorem indexEquiv_apply {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1)
    {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1))) (j) :
    indexEquiv hp hg j=position hp g j := rfl

private theorem square_character {p : ℕ} [Fact p.Prime] {g : ZMod p} (hg : g≠0) (i : ℕ) :
    quadraticChar (ZMod p) ((g^2)^i)=1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact quadraticChar_sq_one' (pow_ne_zero _ hg)

private theorem reindexed {K : Type*} [Field K] [CharZero K] {p k : ℕ} [Fact p.Prime]
    (hp : p=4*(k+1)+1) {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1))) :
    ((matrix p (g.val:ℤ)).map (fun x => (x:K))).submatrix (indexEquiv hp hg) (indexEquiv hp hg) =
      border (fun i : ZMod (2*(k+1)) => (legendreCoeff p (2*(k+1)) g i:K)) := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.map_apply,indexEquiv_apply,matrix,legendreSym,
    Int.cast_add,Int.cast_pow,Int.cast_natCast,Int.cast_mul,ZMod.natCast_zmod_val]
  have hg₀ := generator_nonzero hg
  have hc := primitive_character hp hg
  have hζ : (g^2)^(2*(k+1))=1 := by rw [←pow_mul,show 2*(2*(k+1))=4*(k+1) by omega];exact hg.pow_eq_one
  cases i with
  | inl x =>
    cases j with
    | inl y => simp [position,border]
    | inr y => rw [position_sq]; simp [position,border,map_mul,hc,square_character hg₀]
  | inr x =>
    cases j with
    | inl y => rw [position_sq];simp [position,border,square_character hg₀]
    | inr y =>
      rw [position_sq,position_sq]
      have hxy : (g^2)^x.val + g*(g^2)^y.val =
          ((g^2)^(x-y).val+g)*(g^2)^y.val := by
        rw [add_mul,←pow_index_add (g^2) hζ,sub_add_cancel]
      rw [hxy,map_mul,square_character hg₀,mul_one]
      simp [border,circ,legendreCoeff,pow_mul]

/-- Sawin's spectral reduction for the original Legendre determinant, proved
by reindexing along powers of the primitive generator and using the Fourier
basis over any characteristic-zero field containing the required roots. -/
theorem sawin {K : Type*} [Field K] [CharZero K] {p k : ℕ} [Fact p.Prime]
    (hp : p=4*(k+1)+1) {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1)))
    {ζ : K} (hζ : IsPrimitiveRoot ζ (2*(k+1))) :
    (borderedDet p (g.val:ℤ):K) = (2*((k:K)+1)) *
      ∏ z ∈ (nthRootsFinset (2*(k+1)) (1:K)).erase 1,
        aeval z (fourier (legendreCoeff p (2*(k+1)) g)) := by
  have hanti (i : ZMod (2*(k+1))) : legendreCoeff p _ g (1-i) = -legendreCoeff p _ g i := by
    simpa [legendreCoeff,coefficient,squareAt,pow_mul] using coefficient_reflection hp hg i
  have hs := Equiv.sum_comp (Equiv.subLeft (1:ZMod (2*(k+1)))) (legendreCoeff p _ g)
  simp only [Equiv.subLeft_apply,hanti,Finset.sum_neg_distrib] at hs
  have hzero : (∑ i : ZMod (2*(k+1)), legendreCoeff p _ g i)=0 := by omega
  change ((matrix p (g.val:ℤ)).det:K)=_
  rw [Int.cast_det,←Matrix.det_submatrix_equiv_self (indexEquiv hp hg),reindexed hp hg,
    border_spectrum _ hzero hζ]
  push_cast
  rfl

end Legendre
end MOResearchNotes.SunSpectrum
