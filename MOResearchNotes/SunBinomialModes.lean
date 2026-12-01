import MOResearchNotes.LegendreCoefficients

/-! Reduction of every nonconstant Fourier mode to one binomial coefficient. -/
namespace MOResearchNotes.SunBinomialModes
open Finset

private theorem powers_sum {K : Type*} [Field K] {N : ℕ} {w : K}
    (hw : IsPrimitiveRoot w N) (d : ℕ) :
    (∑ i ∈ range N, (w^d)^i) = if N ∣ d then (N:K) else 0 := by
  split_ifs with h
  · rw [(hw.pow_eq_one_iff_dvd d).mpr h]
    simp
  · have hne : w^d≠1 := fun e => h ((hw.pow_eq_one_iff_dvd d).mp e)
    have hN : (w^d)^N=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
    have H := geom_sum_mul (w^d) N
    rw [hN,sub_self,mul_eq_zero] at H
    exact H.resolve_right (sub_ne_zero.mpr hne)

/-- Fourier transform over the roots of unity of the sampled translated power. -/
theorem binomial_mode {K : Type*} [Field K] {N j : ℕ} (hj : 0<j) (hjN : j<N)
    {w : K} (hw : IsPrimitiveRoot w N) (g : K) :
    (∑ i ∈ range N, (w^i+g)^N*(w^j)^i) = (N:K)*(N.choose j : K)*g^j := by
  classical
  have term (i : ℕ) :
      (w^i+g)^N*(w^j)^i = ∑ h ∈ range (N+1),
        (N.choose h:K)*g^(N-h)*(w^(h+j))^i := by
    rw [add_pow,Finset.sum_mul]
    apply sum_congr rfl
    intro h _
    rw [pow_add,mul_pow,←pow_mul,←pow_mul]
    have he : i*h=h*i := Nat.mul_comm _ _
    rw [he]
    ring
  simp_rw [term]
  rw [sum_comm]
  simp_rw [←mul_sum,powers_sum hw]
  rw [sum_eq_single (N-j)]
  · have e : N-j+j=N := by omega
    rw [e,if_pos (dvd_refl _),Nat.choose_symm hjN.le,show N-(N-j)=j by omega]
    ring
  · intro h hm hne
    have hh := mem_range.mp hm
    have hnd : ¬ N ∣ h+j := by
      rintro ⟨k,hk⟩
      rcases k with _|k
      · simp at hk;omega
      · rcases k with _|k
        · simp at hk;omega
        · have e : 2*N≤N*(k+1+1) := by nlinarith
          omega
    simp [hnd]
  · simp;omega

/-- An actual nonconstant eigenvalue of Sun's Legendre sequence in its prime field. -/
theorem legendre_mode {p m j : ℕ} [Fact p.Prime] (hp : p=4*m+1)
    (hj : 0<j) (hjN : j<2*m) {g : ZMod p} (hg : IsPrimitiveRoot g (4*m)) :
    (∑ i ∈ range (2*m), (quadraticChar (ZMod p) ((g^2)^i+g) : ZMod p) *
      ((g^2)^j)^i) = (2*m : ℕ)*(Nat.choose (2*m) j : ZMod p)*g^j := by
  have hw : IsPrimitiveRoot (g^2) (2*m) := by
    have H := hg.pow_of_dvd (show 2≠0 by decide) (show 2 ∣ 4*m by exact ⟨2*m,by omega⟩)
    simpa [show 4*m/2=2*m by omega] using H
  simp_rw [quadraticChar_eq_pow_of_char_ne_two'
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n];omega),
    ZMod.card,show p/2=2*m by omega]
  exact binomial_mode hj hjN hw g

/-- The signed exceptional mode, recovered without constructing the determinant. -/
theorem signed_mode {p m : ℕ} [Fact p.Prime] (hp : p=4*m+1) (hm : 0 < m)
    {g : ZMod p} (hg : IsPrimitiveRoot g (4*m)) :
    ((2*m : ℕ)*(Nat.choose (2*m) m : ZMod p)*g^m).valMinAbs =
      ∑ i ∈ range (2*m), quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i := by
  let c (i : ℕ) := quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i
  have hn : (g^2)^m = -1 := by
    have H := hg.pow_of_dvd (show 2*m≠0 by omega) (show 2*m ∣ 4*m by exact ⟨2,by omega⟩)
    have he : 4*m/(2*m)=2 := Nat.div_eq_of_eq_mul_left (by omega) (by omega)
    rw [he] at H
    simpa [← pow_mul] using H.eq_neg_one_of_two_right
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · have e := (legendre_mode hp hm (show m < 2*m by omega) hg).symm
    rw [hn] at e
    simpa using e
  · have hbound : |∑ i ∈ range (2*m), c i| ≤ (2*m:ℕ) := by
      calc _ ≤ ∑ i ∈ range (2*m), |c i| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ ∑ _i ∈ range (2*m), (1:ℤ) := by
            apply sum_le_sum
            intro i _
            change |quadraticChar (ZMod p) ((g^2)^i+g)*(-1:ℤ)^i| ≤ 1
            rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
            by_cases h : (g^2)^i+g=0
            · simp [h]
            · rcases quadraticChar_dichotomy h with he|he <;> rw [he] <;> norm_num
           _ = _ := by simp
    rw [abs_le] at hbound
    change -(p:ℤ) < (∑ i ∈ range (2*m), c i)*2 ∧ (∑ i ∈ range (2*m), c i)*2 ≤ (p:ℤ)
    constructor <;> omega

end MOResearchNotes.SunBinomialModes
