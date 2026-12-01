import MOResearchNotes.SunBinomialModes
import MOResearchNotes.SunConjecture

/-! Computing the signed half-product after reduction at the generating prime. -/
namespace MOResearchNotes.SunRootResidue
open Polynomial Finset MOResearchNotes.BorderedLegendreDeterminant
open scoped Classical

/-- An integer-polynomial identity at a primitive characteristic-zero root
persists at a primitive root of the same order in the prime field. -/
theorem transfer {K F : Type*} [Field K] [CharZero K] [Field F] {N : ℕ}
    [NeZero (N:F)] (hn : 0 < N) {z : K} {w : F} (hz : IsPrimitiveRoot z N)
    (hw : IsPrimitiveRoot w N) (P Q : ℤ[X]) (h : aeval z P = aeval z Q) :
    aeval w P = aeval w Q := by
  have H := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
    (p:=P-Q) (by rw [map_sub,h,sub_self])
  rw [←cyclotomic_eq_minpoly hz hn] at H
  have hr : aeval w (cyclotomic N ℤ)=0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,←IsRoot.def]
    exact isRoot_cyclotomic_iff.mpr hw
  obtain ⟨B,hB⟩ := H
  apply sub_eq_zero.mp
  rw [←map_sub,hB,map_mul,hr,zero_mul]

private theorem eval_two {F : Type*} [Field F] (z : F) : aeval z (2:ℤ[X])=(2:F) := by
  rw [show (2:ℤ[X])=1+1 by norm_num,map_add,map_one]
  norm_num

private theorem half_mode {K : Type*} [Field K] [CharZero K] {k : ℕ} {z : K}
    (hz : IsPrimitiveRoot z (2*(k+1))) (j : Fin k) : z^(j.val+1) ∈ modes K (2*(k+1)) := by
  apply (mem_modes (by omega)).mpr
  refine ⟨by rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow],
    hz.pow_ne_one_of_pos_of_lt (by omega) (by have := j.isLt;omega),?_⟩
  intro h
  have he : z^(2*(j.val+1))=1 := by rw [Nat.mul_comm,pow_mul,h];norm_num
  apply hz.pow_ne_one_of_pos_of_lt (by omega) (by have := j.isLt;omega) he

private noncomputable def halfTrace {K : Type*} [Field K] [CharZero K] {k : ℕ} {z : K}
    (hz : IsPrimitiveRoot z (2*(k+1))) (j : Fin k) : ↥(traces K (2*(k+1))) :=
  ⟨rootTrace (z^(j.val+1)),mem_image.mpr ⟨_,half_mode hz j,rfl⟩⟩

private theorem half_bij {K : Type*} [Field K] [CharZero K] {k : ℕ} {z : K}
    (hz : IsPrimitiveRoot z (2*(k+1))) : Function.Bijective (halfTrace hz) := by
  have hn : 0<2*(k+1) := by omega
  have non (i : Fin k) := mode_ne_zero hn (half_mode hz i)
  constructor
  · intro i j h
    have H := congrArg Subtype.val h
    change rootTrace (z^(i.val+1))=rootTrace (z^(j.val+1)) at H
    rcases (trace_fiber (non i) (non j)).mp H with H|H
    · have h' := hz.pow_inj (i:=i.val+1) (j:=j.val+1)
        (by have := i.isLt;omega) (by have := j.isLt;omega) H
      exact Fin.ext (by omega)
    · have he : z^(i.val+1+(j.val+1))=1 := by rw [pow_add,H,inv_mul_cancel₀ (non j)]
      exact False.elim (hz.pow_ne_one_of_pos_of_lt (by omega) (by have := i.isLt;have := j.isLt;omega) he)
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨yp,y₁,y₂⟩ := (mem_modes hn).mp hy
    obtain ⟨j,hj,hzy⟩ := hz.eq_pow_of_pow_eq_one yp
    have jpos : 0<j := by
      by_contra! h
      have eq : j=0 := by omega
      apply y₁
      simpa [eq] using hzy.symm
    have hminus : z^(k+1) = -1 := by
      have e := hz.pow_of_dvd (show k+1≠0 by omega) (show k+1 ∣ 2*(k+1) from dvd_mul_left _ _)
      rw [show 2*(k+1)/(k+1)=2 by exact Nat.mul_div_cancel _ (by omega)] at e
      exact e.eq_neg_one_of_two_right
    have jm : j≠k+1 := by intro h;rw [h,hminus] at hzy;exact y₂ hzy.symm
    by_cases h : j<k+1
    · refine ⟨⟨j-1,by omega⟩,Subtype.ext ?_⟩
      change rootTrace (z^(j-1+1))=rootTrace y
      rw [show j-1+1=j by omega,hzy]
    · let d := 2*(k+1)-j
      have dl : 0<d ∧ d≤k := by dsimp [d];omega
      have yy : z^d*y=1 := by rw [←hzy,←pow_add,show d+j=2*(k+1) by dsimp [d];omega,hz.pow_eq_one]
      have ny := mode_ne_zero hn hy
      have ze : z^d=y⁻¹ := by calc
        z^d = z^d*y*y⁻¹ := by field_simp
        _ = y⁻¹ := by rw [yy,one_mul]
      refine ⟨⟨d-1,by omega⟩,Subtype.ext ?_⟩
      change rootTrace (z^(d-1+1))=rootTrace y
      rw [show d-1+1=d by omega,ze]
      simp [rootTrace,add_comm]

/-- Every trace appears once among the first half of the cyclic indices. -/
theorem integer_half_product {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] {k : ℕ} {z : K}
    (hz : IsPrimitiveRoot z (2*(k+1))) (H : ℤ[X])
    (hs : ∀ w ∈ modes K (2*(k+1)), aeval w⁻¹ H=aeval w H) :
    ∃ q : ℤ, (∏ j : Fin k, aeval (z^(j.val+1)) H) = q ∧
      (∏ t : ↥(traces K (2*(k+1))), aeval (representative t) H) = q := by
  have hn : 0<2*(k+1) := by omega
  obtain ⟨q,hq⟩ := integer_trace_product hn H hs
  refine ⟨q,?_,hq⟩
  rw [←hq]
  let e := Equiv.ofBijective (halfTrace hz) (half_bij hz)
  rw [←Equiv.prod_comp e]
  apply prod_congr rfl
  intro j _
  let t := halfTrace hz j
  have hp := representative_spec t
  change _=aeval (representative t) H
  have eq : rootTrace (representative t) = rootTrace (z^(j.val+1)) := hp.2
  rcases (trace_fiber (mode_ne_zero hn hp.1) (mode_ne_zero hn (half_mode hz j))).mp eq with he|he
  · rw [he]
  · rw [he,hs _ (half_mode hz j)]

private theorem finite_eval {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (4*(k+1))) (j : Fin k) :
    aeval ((g^2)^(j.val+1)) (fourier (legendreCoeff p (2*(k+1)) g)) =
      (2*(k+1):ℕ)*(Nat.choose (2*(k+1)) (j.val+1):ZMod p)*g^(j.val+1) := by
  rw [eval_fourier]
  let f (i : ℕ) := (quadraticChar (ZMod p) ((g^2)^i+g):ZMod p)*((g^2)^(j.val+1))^i
  have H (N : ℕ) [NeZero N] : (∑ i : ZMod N, f i.val)=∑ i ∈ range N, f i := by
    cases N with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ N => exact Fin.sum_univ_eq_sum_range f _
  rw [←MOResearchNotes.SunBinomialModes.legendre_mode hp (by omega) (by have := j.isLt;omega) hg]
  simpa [f,legendreCoeff,pow_mul] using H (2*(k+1))

/-- The signed root factor itself and its finite-field product. -/
theorem root_residue {p k : ℕ} [Fact p.Prime] (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (4*(k+1))) :
    let K := MOResearchNotes.SunConjecture.K k
    let z := IsCyclotomicExtension.zeta (2*(k+1)) ℚ K
    let F := fourier (legendreCoeff p (2*(k+1)) g)
    ∃ (H : ℤ[X]) (q : ℤ),
      (∀ w ∈ modes K (2*(k+1)), aeval w F=2*(w-1)*aeval w H) ∧
      (∏ j : Fin k, aeval (z^(j.val+1)) H) = q ∧
      (∏ w ∈ modes K (2*(k+1)), aeval w F) = 2^(2*k)*((k:K)+1)*(q:K)^2 ∧
      (q:ZMod p) = ∏ j : Fin k,
        ((2*(k+1):ℕ)*(Nat.choose (2*(k+1)) (j.val+1):ZMod p)*g^(j.val+1))/
        (2*((g^2)^(j.val+1)-1)) := by
  dsimp only
  let K := MOResearchNotes.SunConjecture.K k
  letI := IsCyclotomicExtension.isGalois {2*(k+1)} ℚ K
  let z := IsCyclotomicExtension.zeta (2*(k+1)) ℚ K
  have hz : IsPrimitiveRoot z (2*(k+1)) := IsCyclotomicExtension.zeta_spec _ _ _
  let a := legendreCoeff p (2*(k+1)) g
  let F := fourier a
  have hn : 0<2*(k+1) := by omega
  have same (i) : a i=MOResearchNotes.LegendreCoefficients.coefficient (k:=k) g i := by
    simp [a,legendreCoeff,MOResearchNotes.LegendreCoefficients.coefficient,
          MOResearchNotes.LegendreCoefficients.squareAt,pow_mul]
  have refl (i) : a (1-i) = -a i := by simp only [same];exact MOResearchNotes.LegendreCoefficients.coefficient_reflection hp hg i
  have units (i) : a i=1 ∨ a i= -1 := by rw [same];exact MOResearchNotes.LegendreCoefficients.coefficient_unit hp hg i
  obtain ⟨H,hH⟩ := normalized_fourier k a refl units
  have symm (w : K) (hw : w∈modes K (2*(k+1))) : aeval w⁻¹ H=aeval w H := by
    have hm := (mem_modes hn).mp hw
    apply inverse_pair w _ _ (mode_ne_zero hn hw) hm.2.1
    rw [←hH K w hw,←hH K w⁻¹ (mode_inv hn hw)]
    exact fourier_reciprocal (by omega) a refl w hm.1
  obtain ⟨q,hq,htrace⟩ := integer_half_product hz H symm
  have product : (∏ w ∈ modes K (2*(k+1)), aeval w F) = 2^(2*k)*((k:K)+1)*(q:K)^2 := by
    calc _ = ∏ w ∈ modes K (2*(k+1)), (2*(w-1)*aeval w H) :=
             prod_congr rfl fun w hw => hH K w hw
         _ = _ := by
           rw [prod_mul_distrib,prod_mul_distrib,prod_const,mode_card k hz,
             product_linear_factors k hz,product_by_traces hn (fun w : K => aeval w H) symm,htrace]
  refine ⟨H,q,hH K,hq,product,?_⟩
  have hw : IsPrimitiveRoot (g^2) (2*(k+1)) := IsPrimitiveRoot.pow (by omega) hg (by omega)
  letI : NeZero ((2*(k+1):ℕ):ZMod p) := ⟨by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    have := Nat.le_of_dvd hn hd;omega⟩
  let B : ℤ[X] := ∏ j : Fin k, H.comp (X^(j.val+1))
  have eqz : aeval z B = aeval z (C q) := by simpa [B,aeval_comp] using hq
  have eqw := transfer hn hz hw B (C q) eqz
  have eq : (q:ZMod p)=∏ j : Fin k, aeval ((g^2)^(j.val+1)) H := by
    simpa [B,aeval_comp] using eqw.symm
  rw [eq]
  apply prod_congr rfl
  intro j _
  let Y : ℤ[X] := X^(j.val+1)
  have he : aeval z (F.comp Y)=aeval z (C (2:ℤ)*(Y-1)*(H.comp Y)) := by
    simpa [F,Y,aeval_comp,eval_two] using hH K _ (half_mode hz j)
  have hf := transfer hn hz hw _ _ he
  have ev : aeval ((g^2)^(j.val+1)) F =
       2*((g^2)^(j.val+1)-1)*aeval ((g^2)^(j.val+1)) H := by simpa [Y,aeval_comp,eval_two] using hf
  have h2 : (2:ZMod p)≠0 := by
    norm_cast;intro h;have h' := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0<2) h';omega
  apply (eq_div_iff (mul_ne_zero h2 (sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt (by omega) (by have := j.isLt;omega))))).mpr
  rw [mul_comm,←ev,finite_eval hp hg]

end MOResearchNotes.SunRootResidue
