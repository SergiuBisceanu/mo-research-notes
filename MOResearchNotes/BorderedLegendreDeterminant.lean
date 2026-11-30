import Mathlib

/-! The square extraction from the character product for Sun's bordered
determinant. The Galois descent is stated for any finite Galois extension of ℚ. -/
namespace MOResearchNotes.BorderedLegendreDeterminant
open scoped BigOperators Polynomial Classical
open Polynomial

/-- After coefficientwise division by two, the zero at one supplies the second
factor required to normalize the character polynomial. -/
theorem polynomial_normalization (F D K : ℤ[X]) (h : F-D=2*K)
    (hF : F.eval 1=0) (hD : D.eval 1=0) : ∃ H, F=D+2*(X-1)*H := by
  have he := congrArg (Polynomial.eval (1:ℤ)) h
  simp [hF,hD] at he
  have hd : X-C (1:ℤ) ∣ K := dvd_iff_isRoot.mpr he
  obtain ⟨H,hH⟩ := hd
  refine ⟨H, ?_⟩
  rw [hH, map_one] at h
  linear_combination h

theorem inverse_pair {K : Type*} [Field K] [CharZero K] (z A B : K)
    (hz : z ≠ 0) (hz₁ : z ≠ 1)
    (h : 2*(z⁻¹-1)*B = -z⁻¹*(2*(z-1)*A)) : B=A := by
  have h' : (z-1)*(B-A)=0 := by
    field_simp [hz] at h
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hz₁))

/-- A Galois-stable family of algebraic integers has a rational-integer product.
Here the indices are the unordered inverse pairs. -/
theorem integral_orbit_product {K ι : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [Fintype ι] (H : ι → K)
    (hint : ∀ i, IsIntegral ℤ (H i))
    (hperm : ∀ σ : K ≃ₐ[ℚ] K, ∃ π : ι ≃ ι, ∀ i, σ (H i)=H (π i)) :
    ∃ q : ℤ, (∏ i, H i) = q := by
  have hi : IsIntegral ℤ (∏ i, H i) := IsIntegral.prod H (fun i _ => hint i)
  apply hi.exists_int_iff_exists_rat.mp
  obtain ⟨q,hq⟩ : (∏ i, H i) ∈ Set.range (algebraMap ℚ K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨π,hπ⟩ := hperm σ
    simpa only [map_prod, hπ] using (show (∏ i, σ (H i)) = ∏ i, H i by
      simp only [hπ]; exact Equiv.prod_comp π H)
  exact ⟨q, hq.symm.trans (by simp)⟩

/-- Numerical assembly. The factor at -1 is ±2y by Jacobsthal; all other
modes are given by the paired product. Here the number of pairs is k=m-1. -/
theorem determinant_square (k : ℕ) (T exceptional y q : ℤ)
    (hjac : |exceptional|=2*y)
    (hsaw : T = (2*((k:ℤ)+1))*exceptional *
      (2^(2*k)*((k:ℤ)+1)*q^2)) (hnz : T ≠ 0) :
    ∃ t : ℤ, 0<t ∧ ((k:ℤ)+1) ∣ t ∧ |T|=2^(2*(k+1))*y*t^2 := by
  have hq : q ≠ 0 := by intro h; simp [h] at hsaw; exact hnz hsaw
  refine ⟨((k:ℤ)+1)*|q|, by positivity, dvd_mul_right _ _, ?_⟩
  rw [hsaw, abs_mul, abs_mul, hjac, abs_of_nonneg (by positivity : 0 ≤ 2*((k:ℤ)+1)),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^(2*k)*((k:ℤ)+1)*q^2),
    Nat.mul_add, pow_add]
  rw [mul_pow, sq_abs]
  ring

section CyclotomicOrbits

variable {K : Type*} [Field K]

/-- The nonexceptional roots, indexed without a choice of primitive generator. -/
noncomputable def modes (K : Type*) [Field K] (n : ℕ) : Finset K := by
  classical exact ((nthRootsFinset n (1:K)).erase 1).erase (-1)

theorem mem_modes {n : ℕ} (hn : 0<n) {x : K} :
    x ∈ modes K n ↔ x^n=1 ∧ x≠1 ∧ x≠ -1 := by
  classical
  simp only [modes, Finset.mem_erase, mem_nthRootsFinset hn]
  tauto

theorem mode_ne_zero {n : ℕ} (hn : 0<n) {x : K} (hx : x ∈ modes K n) : x ≠ 0 := by
  intro h; subst x
  simpa [zero_pow hn.ne'] using ((mem_modes hn).mp hx).1

theorem mode_inv {n : ℕ} (hn : 0<n) {x : K} (hx : x ∈ modes K n) : x⁻¹ ∈ modes K n := by
  obtain ⟨hp,hp₁,hp₂⟩ := (mem_modes hn).mp hx
  apply (mem_modes hn).mpr
  refine ⟨by rw [inv_pow,hp,inv_one], by simpa using hp₁, ?_⟩
  intro h
  have := congrArg Inv.inv h
  simp at this
  exact hp₂ this

noncomputable def rootTrace (z : K) := z+z⁻¹

theorem trace_fiber {z w : K} (hz : z≠0) (hw : w≠0) :
    rootTrace z = rootTrace w ↔ z=w ∨ z=w⁻¹ := by
  constructor
  · intro h
    have H : (z-w)*(z-w⁻¹)=0 := by
      calc _ = z*(rootTrace z-rootTrace w) := by unfold rootTrace; field_simp; ring
           _ = 0 := by rw [h];ring
    simpa [sub_eq_zero] using mul_eq_zero.mp H
  · rintro (rfl|rfl) <;> simp [rootTrace,add_comm]

theorem mode_ne_inv {n : ℕ} (hn : 0<n) {z : K} (hz : z ∈ modes K n) : z≠z⁻¹ := by
  intro heq
  have h0 := mode_ne_zero hn hz
  have hsq : z*z=1 := by calc z*z = z*z⁻¹ := by nth_rw 2 [heq]
                               _ = 1 := mul_inv_cancel₀ h0
  have h : (z-1)*(z+1)=0 := by linear_combination hsq
  rcases mul_eq_zero.mp h with h | h
  · exact ((mem_modes hn).mp hz).2.1 (sub_eq_zero.mp h)
  · exact ((mem_modes hn).mp hz).2.2 (eq_neg_of_add_eq_zero_left h)

noncomputable def traces (K : Type*) [Field K] (n : ℕ) : Finset K := by
  classical exact (modes K n).image rootTrace

noncomputable def representative {n : ℕ} (t : ↥(traces K n)) : K :=
  Classical.choose (Finset.mem_image.mp t.property)

theorem representative_spec {n : ℕ} (t : ↥(traces K n)) :
    representative t ∈ modes K n ∧ rootTrace (representative t)=t :=
  Classical.choose_spec (Finset.mem_image.mp t.property)

theorem fiber_pair {n : ℕ} (hn : 0<n) {z : K} (hz : z ∈ modes K n) :
    (modes K n).filter (fun x => rootTrace x = rootTrace z) = {z,z⁻¹} := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨hx,ht⟩
    exact (trace_fiber (mode_ne_zero hn hx) (mode_ne_zero hn hz)).mp ht
  · rintro (rfl|rfl)
    · exact ⟨hz,rfl⟩
    · exact ⟨mode_inv hn hz, by simp [rootTrace,add_comm]⟩

theorem integral_value {n : ℕ} (hn : 0<n) {z : K} (hz : z ∈ modes K n) (H : ℤ[X]) :
    IsIntegral ℤ (aeval z H) := by
  have hi : IsIntegral ℤ z := ⟨X^n-C 1, monic_X_pow_sub_C 1 hn.ne', by
    simp [((mem_modes hn).mp hz).1]⟩
  induction H using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a => simpa only [aeval_monomial] using (isIntegral_algebraMap (A := K) (R := ℤ) (x := a)).mul (hi.pow n)

variable [CharZero K] [Algebra ℚ K]

omit [CharZero K] in
theorem map_mode {n : ℕ} (hn : 0<n) (σ : K ≃ₐ[ℚ] K) {z : K} (hz : z ∈ modes K n) :
    σ z ∈ modes K n := by
  obtain ⟨h,h₁,h₂⟩ := (mem_modes hn).mp hz
  apply (mem_modes hn).mpr
  exact ⟨by rw [← map_pow,h,map_one], by simpa using h₁, by intro he; apply h₂; apply σ.injective; simpa using he⟩

theorem map_trace_mem {n : ℕ} (hn : 0<n) (σ : K ≃ₐ[ℚ] K) {t : K} (ht : t ∈ traces K n) :
    σ t ∈ traces K n := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨σ z, map_mode hn σ hz, by simp [rootTrace]⟩

noncomputable def tracePerm {n : ℕ} (hn : 0<n) (σ : K ≃ₐ[ℚ] K) :
    ↥(traces K n) ≃ ↥(traces K n) where
  toFun t := ⟨σ t, map_trace_mem hn σ t.property⟩
  invFun t := ⟨σ.symm t, map_trace_mem hn σ.symm t.property⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp

/-- An integral polynomial constant on inverse pairs has an integer product
with one factor from each trace. Both the permutation and integrality follow
from the actual root set. -/
theorem integer_trace_product [FiniteDimensional ℚ K] [IsGalois ℚ K] {n : ℕ} (hn : 0<n)
    (H : ℤ[X]) (hsym : ∀ z ∈ modes K n, aeval z⁻¹ H = aeval z H) :
    ∃ q : ℤ, (∏ t : ↥(traces K n), aeval (representative t) H) = q := by
  apply integral_orbit_product
  · intro t
    exact integral_value hn (representative_spec t).1 H
  · intro σ
    refine ⟨tracePerm hn σ, fun t => ?_⟩
    let r := representative t
    let w := representative (tracePerm hn σ t)
    have hr := representative_spec t
    have hw := representative_spec (tracePerm hn σ t)
    have ht : rootTrace (σ r) = rootTrace w := by
      calc _ = σ (rootTrace r) := by simp [rootTrace]
           _ = σ (t:K) := by rw [show rootTrace r = t from hr.2]
           _ = rootTrace w := hw.2.symm
    have hmap : σ (aeval r H) = aeval (σ r) H := by
      exact (aeval_algHom_apply (σ.toAlgHom.restrictScalars ℤ) r H).symm
    change σ (aeval r H) = aeval w H
    rw [hmap]
    rcases (trace_fiber (mode_ne_zero hn (map_mode hn σ hr.1)) (mode_ne_zero hn hw.1)).mp ht with h|h
    · rw [h]
    · rw [h, hsym w hw.1]

omit [CharZero K] [Algebra ℚ K] in
/-- Squaring the trace-indexed product counts each nonexceptional root once. -/
theorem product_by_traces {n : ℕ} (hn : 0<n) (f : K → K)
    (hf : ∀ z ∈ modes K n, f z⁻¹ = f z) :
    (∏ z ∈ modes K n, f z) = (∏ t : ↥(traces K n), f (representative t))^2 := by
  classical
  let v : K → K := fun t => if h : t ∈ traces K n then f (representative ⟨t,h⟩) else 0
  have hval {z : K} (hz : z ∈ modes K n) : v (rootTrace z) = f z := by
    have ht : rootTrace z ∈ traces K n := Finset.mem_image.mpr ⟨z,hz,rfl⟩
    have hr := representative_spec (⟨rootTrace z,ht⟩ : ↥(traces K n))
    simp only [v,dif_pos ht]
    rcases (trace_fiber (mode_ne_zero hn hr.1) (mode_ne_zero hn hz)).mp hr.2 with h|h
    · rw [h]
    · rw [h,hf _ hz]
  have hprod : (∏ t ∈ traces K n, v t ^ 2) = ∏ z ∈ modes K n, f z := by
    apply Finset.prod_image'
    intro z hz
    rw [hval hz, fiber_pair hn hz, Finset.prod_insert (by simpa using mode_ne_inv hn hz),
      Finset.prod_singleton, hf _ hz, pow_two]
  have hv : (∏ t ∈ traces K n, v t) = ∏ t : ↥(traces K n), f (representative t) := by
    rw [← Finset.prod_attach]
    exact Finset.prod_congr rfl fun t _ => by simp [v,t.property]
  calc (∏ z ∈ modes K n, f z) = ∏ t ∈ traces K n, v t ^ 2 := hprod.symm
       _ = (∏ t ∈ traces K n, v t)^2 := by simp [Finset.prod_pow]
       _ = _ := congrArg (·^2) hv

end CyclotomicOrbits

section RootProduct

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem nontrivial_product {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (n+1)) :
    (∏ z ∈ (nthRootsFinset (n+1) (1:K)).erase 1, (1-z)) = (n:K)+1 := by
  classical
  rw [← hζ.prod_one_sub_pow_eq_order]
  symm
  apply Finset.prod_nbij (fun j => ζ^(j+1))
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine Finset.mem_erase.mpr ⟨hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega), ?_⟩
    rw [mem_nthRootsFinset (by omega), ← pow_mul, Nat.mul_comm, pow_mul,hζ.pow_eq_one,one_pow]
  · intro a ha b hb hab
    obtain hh := hζ.pow_inj (i := a+1) (j := b+1)
      (by have := Finset.mem_range.mp ha; omega) (by have := Finset.mem_range.mp hb; omega) hab
    omega
  · intro z hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hz
    obtain ⟨j,hj,hp⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset (by omega) _).mp h₂)
    cases j with
    | zero => simp at hp; exact False.elim (h₁ hp.symm)
    | succ j => exact ⟨j, Finset.mem_range.mpr (by omega), hp⟩
  · intro j _; rfl

private theorem neg_one_nontrivial (k : ℕ) :
    (-1:K) ∈ (nthRootsFinset (2*(k+1)) (1:K)).erase 1 := by
  apply Finset.mem_erase.mpr
  exact ⟨by norm_num, (mem_nthRootsFinset (by omega) _).mpr (by rw [pow_mul]; norm_num)⟩

theorem mode_card (k : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*(k+1))) :
    (modes K (2*(k+1))).card = 2*k := by
  rw [modes,Finset.card_erase_of_mem (neg_one_nontrivial k),
    Finset.card_erase_of_mem (one_mem_nthRootsFinset (by omega)), hζ.card_nthRootsFinset]
  omega

theorem product_linear_factors (k : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*(k+1))) :
    (∏ z ∈ modes K (2*(k+1)), (z-1)) = (k:K)+1 := by
  classical
  have hζ' : IsPrimitiveRoot ζ ((2*k+1)+1) := by convert hζ using 1
  have he := nontrivial_product hζ'
  rw [show 2*k+1+1=2*(k+1) by omega] at he
  rw [←Finset.mul_prod_erase _ (fun z : K => 1-z) (neg_one_nontrivial k)] at he
  change (1-(-1:K))*(∏ z ∈ modes K (2*(k+1)), (1-z))=_ at he
  have hsign : ((-1:K)^(modes K (2*(k+1))).card)=1 := by
    rw [mode_card k hζ,pow_mul]; norm_num
  calc _ = ∏ z ∈ modes K (2*(k+1)), (-1)*(1-z) := by
               apply Finset.prod_congr rfl; intro z _;ring
       _ = ∏ z ∈ modes K (2*(k+1)), (1-z) := by rw [Finset.prod_mul_distrib,Finset.prod_const,hsign,one_mul]
       _ = _ := by push_cast at he; linear_combination he / 2

end RootProduct

section Fourier

noncomputable def fourier {n : ℕ} [NeZero n] (a : ZMod n → ℤ) : ℤ[X] :=
  ∑ i, C (a i)*X^i.val

theorem eval_fourier {n : ℕ} [NeZero n] {K : Type*} [Field K]
    (a : ZMod n → ℤ) (z : K) :
    aeval z (fourier a) = ∑ i, (a i : K)*z^i.val := by simp [fourier]

private theorem pow_remainder {K : Type*} [Field K] (z : K) {n : ℕ}
    (hz : z^n=1) (b : ℕ) : z^(b%n)=z^b := by
  conv_rhs => rw [← Nat.mod_add_div b n, pow_add, pow_mul,hz,one_pow,mul_one]

theorem pow_index_add {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (z : K) (hz : z^n=1) (a b : ZMod n) :
    z^(a+b).val=z^a.val*z^b.val := by rw [ZMod.val_add,pow_remainder z hz,pow_add]

theorem fourier_reciprocal {n : ℕ} [NeZero n] (hn : 1<n) {K : Type*} [Field K]
    (a : ZMod n → ℤ) (ha : ∀ i, a (1-i) = -a i) (z : K) (hz : z^n=1) :
    aeval z⁻¹ (fourier a) = -z⁻¹*aeval z (fourier a) := by
  have hz₀ : z≠0 := by intro h; simp [h,zero_pow (by omega : n≠0)] at hz
  have hflip (i : ZMod n) : z*(z⁻¹)^i.val=z^(1-i).val := by
    apply mul_right_cancel₀ (pow_ne_zero i.val hz₀)
    rw [←pow_index_add z hz,sub_add_cancel, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hn,pow_one,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hz₀),mul_one]
  rw [eval_fourier,eval_fourier]
  apply mul_left_cancel₀ hz₀
  calc z*(∑ i, (a i:K)*(z⁻¹)^i.val) = ∑ i, -((a (1-i):K)*z^(1-i).val) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [ha,Int.cast_neg,←hflip];ring
       _ = -(∑ i, (a i:K)*z^i.val) := by
          rw [Finset.sum_neg_distrib]
          exact congrArg Neg.neg ((Equiv.subLeft (1:ZMod n)).sum_comp (fun i => (a i:K)*z^i.val))
       _ = _ := by field_simp

private theorem fourier_at_one {n : ℕ} [NeZero n] (a : ZMod n → ℤ)
    (ha : ∀ i, a (1-i) = -a i) : (fourier a).eval 1=0 := by
  have hs := (Equiv.subLeft (1:ZMod n)).sum_comp a
  simp only [Equiv.subLeft_apply, ha, Finset.sum_neg_distrib] at hs
  simpa [fourier,eval_finset_sum] using (show (∑ i, a i) = 0 by omega)

private theorem sum_lifts {n : ℕ} [NeZero n] {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ i : ZMod n, f i.val) = ∑ j ∈ Finset.range n, f j := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n => exact Fin.sum_univ_eq_sum_range f (n+1)

private def alternating {n : ℕ} (i : ZMod n) : ℤ := -(-1)^i.val

private theorem alternating_zero {K : Type*} [Field K] (k : ℕ) (z : K)
    (hz : z^(2*(k+1))=1) (hne : z≠ -1) :
    aeval z (fourier (alternating (n := 2*(k+1))))=0 := by
  rw [eval_fourier]
  calc (∑ i : ZMod (2*(k+1)), (alternating i:K)*z^i.val) =
         -(∑ i : ZMod (2*(k+1)), (-z)^i.val) := by
           rw [← Finset.sum_neg_distrib]
           apply Finset.sum_congr rfl
           intro i _
           simp only [alternating,Int.cast_neg,Int.cast_pow,Int.cast_one,neg_mul]
           congr 1
           rw [← mul_pow,neg_one_mul]
       _ = 0 := by
         rw [sum_lifts]
         have h := geom_sum_mul (-z) (2*(k+1))
         have hz' : (-z)^(2*(k+1))=1 := by rw [pow_mul,neg_sq,← pow_mul,hz]
         rw [hz', sub_self, mul_eq_zero] at h
         exact neg_eq_zero.mpr (h.resolve_right (by intro h;apply hne;linear_combination -h))

theorem normalized_fourier (k : ℕ) (a : ZMod (2*(k+1)) → ℤ)
    (ha : ∀ i, a (1-i) = -a i) (hunit : ∀ i, a i=1 ∨ a i= -1) :
    ∃ H : ℤ[X], ∀ (K : Type*) [Field K] [CharZero K], ∀ z ∈ modes K (2*(k+1)),
      aeval z (fourier a) = 2*(z-1)*aeval z H := by
  let D := fourier (alternating (n := 2*(k+1)))
  let b := fun i => (a i-alternating i)/2
  have hdiff : fourier a-D=2*fourier b := by
    unfold D fourier
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hb : a i-alternating i=2*b i := by
      rcases hunit i with h|h <;> rcases neg_one_pow_eq_or ℤ i.val with h'|h' <;>
        norm_num [b,alternating,h,h']
    rw [←sub_mul,←map_sub,hb,map_mul]; simp;ring
  have hD : D.eval 1=0 := by
    have H := alternating_zero k (1:ℚ) (by simp) (by norm_num)
    have H' : (algebraMap ℤ ℚ) (D.eval 1)=0 := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval]; simpa [D] using H
    change (↑(D.eval 1):ℚ)=0 at H'
    exact_mod_cast H'
  obtain ⟨H,hH⟩ := polynomial_normalization _ _ _ hdiff (fourier_at_one a ha) hD
  refine ⟨H, fun K _ _ z hz => ?_⟩
  have hm := (mem_modes (by omega)).mp hz
  rw [hH,map_add,map_mul,map_mul,map_sub,aeval_X,map_one,
    show (aeval z) D = 0 from alternating_zero k z hm.1 hm.2.2]
  rw [show (2 : ℤ[X])=1+1 by norm_num, map_add, map_one]
  ring

end Fourier

section Jacobsthal

/-- This is the original character polynomial coefficient, indexed in the
cyclic group of square classes. -/
noncomputable def legendreCoeff (p n : ℕ) [Fact p.Prime] (g : ZMod p) (j : ZMod n) : ℤ :=
  quadraticChar (ZMod p) (g^(2*j.val) + g)

private theorem sum_nonzero_powers (p : ℕ) [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) (f : ZMod p → ℤ) (hf : f 0=0) :
    (∑ x, f x) = ∑ j ∈ Finset.range (p-1), f (g^j) := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  letI : NeZero (p-1) := ⟨by omega⟩
  have hg' := (hg.isUnit (by omega)).ne_zero
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p)),hf,zero_add]
  symm
  apply Finset.sum_nbij (g^·)
  · intro j _; simp [pow_ne_zero _ hg']
  · intro i hi j hj hij
    exact hg.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro x hx
    obtain ⟨hx₀,_⟩ := Finset.mem_erase.mp hx
    obtain ⟨j,hj,hpower⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx₀)
    exact ⟨j,Finset.mem_range.mpr hj,hpower⟩
  · intro j _; rfl

theorem jacobsthal_mode (p k : ℕ) [Fact p.Prime] (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) (hχ : quadraticChar (ZMod p) g = -1) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x*(x^2+g))) =
      2*(fourier (legendreCoeff p (2*(k+1)) g)).eval (-1) := by
  let n := 2*(k+1)
  have he : p-1=n+n := by dsimp [n];omega
  let b := fun i : ℕ => (-1:ℤ)^i*quadraticChar (ZMod p) (g^(2*i)+g)
  have hterm (i : ℕ) : quadraticChar (ZMod p) (g^i*((g^i)^2+g))=b i := by
    rw [map_mul,map_pow,hχ,←pow_mul,Nat.mul_comm i 2]
  have hperiod (i : ℕ) : b (n+i)=b i := by
    have hgpow : g^(2*n)=1 := by rw [show 2*n=p-1 by omega,hg.pow_eq_one]
    have hsign : (-1:ℤ)^n=1 := by dsimp [n];rw [pow_mul];norm_num
    simp [b,pow_add,hsign,Nat.mul_add,hgpow]
  have hev : (fourier (legendreCoeff p n g)).eval (-1)=∑ j ∈ Finset.range n,b j := by
    simp only [fourier,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
    rw [← sum_lifts (n := n) b]
    apply Finset.sum_congr rfl
    intro j _
    simp [b,legendreCoeff,mul_comm]
  change _ = 2*(fourier (legendreCoeff p n g)).eval (-1)
  rw [sum_nonzero_powers p hg _ (by simp),he,Finset.sum_range_add,hev]
  simp only [hterm,hperiod]
  ring

end Jacobsthal

noncomputable def borderedDet (p : ℕ) [Fact p.Prime] (d : ℤ) : ℤ :=
  Matrix.det (fun i j : Fin ((p-1)/2+1) =>
    legendreSym p ((i.val : ℤ)^2 + d*(j.val:ℤ)^2))

/-- The factor over all nontrivial roots is the form supplied by Sawin's
diagonalization. The alternating parity correction, pairing, Galois descent,
and product of linear factors are derived above. -/
theorem square_of_sawin {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] (d y : ℤ) (k : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*(k+1)))
    (a : ZMod (2*(k+1)) → ℤ)
    (ha : ∀ i, a (1-i) = -a i) (hunit : ∀ i, a i=1 ∨ a i= -1)
    (hsaw : (borderedDet p d : K) = (2*((k:K)+1)) *
      ∏ z ∈ (nthRootsFinset (2*(k+1)) (1:K)).erase 1, aeval z (fourier a))
    (hjac : |(fourier a).eval (-1)| = 2*y) (hnz : borderedDet p d ≠ 0) :
    ∃ t : ℤ, 0<t ∧ ((k:ℤ)+1) ∣ t ∧ |borderedDet p d|=2^(2*(k+1))*y*t^2 := by
  classical
  have hn : 0<2*(k+1) := by omega
  obtain ⟨H,hH⟩ := normalized_fourier k a ha hunit
  have hsym (z : K) (hz : z ∈ modes K (2*(k+1))) : aeval z⁻¹ H = aeval z H := by
    have hm := (mem_modes hn).mp hz
    apply inverse_pair z _ _ (mode_ne_zero hn hz) hm.2.1
    rw [←hH K z hz, ←hH K z⁻¹ (mode_inv hn hz)]
    exact fourier_reciprocal (by omega) a ha z hm.1
  obtain ⟨q,hq⟩ := integer_trace_product hn H hsym
  have hprod : (∏ z ∈ modes K (2*(k+1)), aeval z (fourier a)) =
      2^(2*k)*((k:K)+1)*(q:K)^2 := by
    calc _ = ∏ z ∈ modes K (2*(k+1)), (2*(z-1)*aeval z H) :=
               Finset.prod_congr rfl fun z hz => hH K z hz
         _ = _ := by
           rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
             mode_card k hζ,product_linear_factors k hζ,
             product_by_traces hn (fun z : K => aeval z H) hsym,hq]
  rw [←Finset.mul_prod_erase _ (fun z : K => aeval z (fourier a)) (neg_one_nontrivial k)] at hsaw
  change (borderedDet p d:K) = _*(aeval (-1:K) (fourier a) *
    (∏ z ∈ modes K (2*(k+1)), aeval z (fourier a))) at hsaw
  rw [hprod] at hsaw
  have hem : aeval (-1:K) (fourier a) = ((fourier a).eval (-1):ℤ) := by
    simpa using (aeval_algebraMap_apply_eq_algebraMap_eval (A := K) (-1:ℤ) (fourier a))
  rw [hem,←mul_assoc] at hsaw
  apply determinant_square k (borderedDet p d) _ y q hjac _ hnz
  exact_mod_cast hsaw

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual p=5, d=2 matrix, including its extra row and column. -/
private theorem small_matrix :
    Matrix.det (!![0,-1,-1;1,-1,1;1,1,-1] : Matrix (Fin 3) (Fin 3) ℤ) = -4 := by
  rw [Matrix.det_fin_three]
  decide

theorem determinant_five : borderedDet 5 2 = -4 := by
  unfold borderedDet
  have h : (fun i j : Fin 3 => legendreSym 5 ((i.val:ℤ)^2 + 2*(j.val:ℤ)^2)) =
      (!![0,-1,-1;1,-1,1;1,1,-1] : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.isValue]
  exact (congrArg Matrix.det h).trans small_matrix

end MOResearchNotes.BorderedLegendreDeterminant
