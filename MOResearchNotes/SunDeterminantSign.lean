import MOResearchNotes.SunBinomialModes
import MOResearchNotes.SunConjecture

/-! The sign of the actual integer matrix determinant at a primitive root. -/
namespace MOResearchNotes.SunDeterminantSign
open MOResearchNotes.BorderedLegendreDeterminant MOResearchNotes.LegendreCoefficients
open MOResearchNotes.SunBinomialModes
open Polynomial Finset
open scoped Classical

/-- Completely signed answer at the generating nonresidue. -/
theorem determinant_sign {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1)
    {g : ZMod p} (hg : IsPrimitiveRoot g (4*(k+1))) :
    Int.sign (borderedDet p (g.val:ℤ)) =
      Int.sign (((2*(k+1):ℕ)*(Nat.choose (2*(k+1)) (k+1) : ZMod p)*g^(k+1)).valMinAbs) := by
  let K := MOResearchNotes.SunConjecture.K k
  letI := IsCyclotomicExtension.isGalois {2*(k+1)} ℚ K
  let ζ := IsCyclotomicExtension.zeta (2*(k+1)) ℚ K
  have root : IsPrimitiveRoot ζ (2*(k+1)) := IsCyclotomicExtension.zeta_spec _ _ _
  let a := legendreCoeff p (2*(k+1)) g
  have same (i) : a i=coefficient (k:=k) g i := by
    simp [a,legendreCoeff,coefficient,squareAt,pow_mul]
  have refl (i) : a (1-i) = -a i := by simp only [same];exact coefficient_reflection hp hg i
  have units (i) : a i=1 ∨ a i= -1 := by rw [same];exact coefficient_unit hp hg i
  have saw := MOResearchNotes.SunSpectrum.sawin hp hg root
  change (borderedDet p (g.val:ℤ):K) = _*(∏ z ∈ _, aeval z (fourier a)) at saw
  have hn : 0<2*(k+1) := by omega
  obtain ⟨H,hH⟩ := normalized_fourier k a refl units
  have symm (z : K) (hz : z ∈ modes K (2*(k+1))) : aeval z⁻¹ H = aeval z H := by
    have hm := (mem_modes hn).mp hz
    apply inverse_pair z _ _ (mode_ne_zero hn hz) hm.2.1
    rw [←hH K z hz, ←hH K z⁻¹ (mode_inv hn hz)]
    exact fourier_reciprocal (by omega) a refl z hm.1
  obtain ⟨v,hv⟩ := integer_trace_product hn H symm
  have hprod : (∏ z ∈ modes K (2*(k+1)), aeval z (fourier a)) =
      2^(2*k)*((k:K)+1)*(v:K)^2 := by
    calc _ = ∏ z ∈ modes K (2*(k+1)), (2*(z-1)*aeval z H) :=
             prod_congr rfl fun z hz => hH K z hz
         _ = _ := by
           rw [prod_mul_distrib,prod_mul_distrib,prod_const,mode_card k root,
             product_linear_factors k root,product_by_traces hn (fun z : K => aeval z H) symm,hv]
  have hminus : (-1:K) ∈ (nthRootsFinset (2*(k+1)) (1:K)).erase 1 :=
    mem_erase.mpr ⟨by norm_num, (mem_nthRootsFinset hn _).mpr (by rw [pow_mul];norm_num)⟩
  rw [←Finset.mul_prod_erase _ (fun z : K => aeval z (fourier a)) hminus] at saw
  change (borderedDet p (g.val:ℤ):K) = _*(aeval (-1:K) (fourier a) *
    (∏ z ∈ modes K (2*(k+1)), aeval z (fourier a))) at saw
  have ev : aeval (-1:K) (fourier a) = ((fourier a).eval (-1):ℤ) := by
    simpa using (aeval_algebraMap_apply_eq_algebraMap_eval (A:=K) (-1:ℤ) (fourier a))
  rw [hprod,ev] at saw
  have signed : borderedDet p (g.val:ℤ) =
     (2*((k:ℤ)+1))*((fourier a).eval (-1)*(2^(2*k)*((k:ℤ)+1)*v^2)) := by exact_mod_cast saw
  have hD : borderedDet p (g.val:ℤ)≠0 :=
    MOResearchNotes.SunNonvanishing.determinant_nonzero hp (g.val:ℤ) (by simpa using generator_nonzero hg)
  have vn : v≠0 := by intro e;rw [e] at signed;apply hD;simpa using signed
  have pos : 0<(2*((k:ℤ)+1))*(2^(2*k)*((k:ℤ)+1)*v^2) := by positivity
  have he : (fourier a).eval (-1) =
      ∑ i ∈ range (2*(k+1)), quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i := by
    simp only [MOResearchNotes.BorderedLegendreDeterminant.fourier,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    have h : (∑ i : ZMod (2*(k+1)), a i*(-1:ℤ)^i.val) =
      ∑ i ∈ range (2*(k+1)), quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i := by
      let f (i : ℕ) := quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i
      have hh (N : ℕ) [NeZero N] : (∑ i : ZMod N, f i.val)=∑ i ∈ range N, f i := by
        cases N with
        | zero => exact False.elim (NeZero.ne 0 rfl)
        | succ N => exact Fin.sum_univ_eq_sum_range f _
      simpa [f,a,legendreCoeff,pow_mul] using hh (2*(k+1))
    exact h
  rw [signed,show (2*((k:ℤ)+1))*((fourier a).eval (-1)*(2^(2*k)*((k:ℤ)+1)*v^2))=
    ((2*((k:ℤ)+1))*(2^(2*k)*((k:ℤ)+1)*v^2))*(fourier a).eval (-1) by ring,
    Int.sign_mul,Int.sign_eq_one_of_pos pos,one_mul,he,signed_mode hp (by omega) hg]

end MOResearchNotes.SunDeterminantSign
