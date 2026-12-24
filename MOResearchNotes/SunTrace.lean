import MOResearchNotes.BorderedLegendreDeterminant

/-! A direct integer polynomial in the trace. Pair the coefficient at j+1
with the coefficient at -j before multiplying any Fourier values. -/
namespace MOResearchNotes.SunTrace
open MOResearchNotes.BorderedLegendreDeterminant Polynomial Finset
noncomputable section

def kernel : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X+1
  | j+2 => X * kernel (j+1) - kernel j

variable {K : Type*} [Field K]

theorem kernel_identity (z : K) (hz : z ≠ 0) (j : ℕ) :
    (z-1) * aeval (rootTrace z) (kernel j) = z^(j+1) - (z⁻¹)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel,rootTrace]; field_simp; ring
  | more j h₀ h₁ =>
    rw [kernel,map_sub,map_mul,aeval_X,mul_sub,mul_left_comm,h₁,h₀]
    unfold rootTrace
    simp only [pow_succ]
    field_simp
    ring

private theorem pair_sum (m : ℕ) (f : ℕ → K) (hf : f (2*m) = f 0) :
    ∑ i ∈ range (2*m), f i =
      ∑ i ∈ range m, (f (i+1) + f (2*m-i)) := by
  have rotate := sum_range_succ' f (2*m)
  rw [sum_range_succ, hf, add_left_inj] at rotate
  rw [rotate, two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun j => f (m+j+1)) m]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    congr 1
    omega

private theorem reverse_power (m i : ℕ) (hi : i < m) (z : K) (hz : z^(2*m)=1) :
    z^(2*m-i) = (z⁻¹)^i := by
  have hn : z ≠ 0 := by
    intro e
    simp [e,zero_pow (show 2*m ≠ 0 by omega)] at hz
  rw [inv_pow, ← mul_left_inj' (pow_ne_zero i hn), inv_mul_cancel₀ (pow_ne_zero i hn),
      ← pow_add, Nat.sub_add_cancel (by omega)]
  exact hz

private theorem alternating_sum (m : ℕ) (z : K) (hz : z^(2*m)=1) (hne : z≠-1) :
    ∑ i ∈ range m, (-1:K)^i * (z^(i+1) - (z⁻¹)^i) = 0 := by
  have hn : (-z)^(2*m) = 1 := by rw [pow_mul,neg_sq,←pow_mul,hz]
  have h := geom_sum_mul (-z) (2*m)
  rw [hn,sub_self,mul_eq_zero] at h
  have e := h.resolve_right (by intro a; apply hne; linear_combination -a)
  rw [pair_sum m (fun i => (-z)^i) (by simp [hn])] at e
  rw [← neg_zero, ← e, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [reverse_power m i (mem_range.mp hi) (-z) hn, inv_neg, neg_pow, neg_pow, pow_succ, pow_succ]
  ring

def tracePolynomial (k : ℕ) (a : ZMod (2*(k+1)) → ℤ) : ℤ[X] :=
  ∑ i ∈ range (k+1), C ((a (↑(i+1:ℕ)) - (-1)^i)/2) * kernel i

/-- This works also after reduction modulo p. No choice of a root above
a given trace is needed to evaluate the normalized mode. -/
theorem trace_factor (k : ℕ) (a : ZMod (2*(k+1)) → ℤ)
    (ha : ∀ i, a (1-i) = -a i) (hu : ∀ i, a i=1 ∨ a i= -1)
    (z : K) (hz : z^(2*(k+1))=1) (hne : z ≠ -1) :
    aeval z (fourier a) = 2*(z-1)*aeval (rootTrace z) (tracePolynomial k a) := by
  have nz : z ≠ 0 := by
    intro e
    simp [e,zero_pow (show 2*(k+1) ≠ 0 by omega)] at hz
  let f (i : ℕ) : K := (a i : K) * z^i
  have hsum : aeval z (fourier a) = ∑ i ∈ range (2*(k+1)), f i := by
    rw [eval_fourier, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    change (a i : K) * z^i.val = f i.val
    simp [f]
  rw [hsum,pair_sum _ f (by simp [f,hz])]
  conv_lhs => rw [← sub_zero (∑ i ∈ range _, _), ← alternating_sum (k+1) z hz hne]
  rw [← sum_sub_distrib,tracePolynomial,map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have flip : (↑(2*(k+1)-i:ℕ) : ZMod (2*(k+1))) = 1 - ↑(i+1:ℕ) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_add, Nat.cast_one]
    ring
  have hb : 2 * ((a ↑(i+1:ℕ) - (-1)^i)/2) = a ↑(i+1:ℕ) - (-1)^i := by
    rcases hu ↑(i+1:ℕ) with h|h <;> rcases neg_one_pow_eq_or ℤ i with h'|h' <;>
      rw [h,h'] <;> norm_num
  have hc := congrArg (Int.cast : ℤ → K) hb
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_one] at hc
  dsimp only [f]
  rw [flip,ha, Int.cast_neg, reverse_power (k+1) i hi' z hz,map_mul,aeval_C,
      Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, mul_mul_mul_comm,
      hc, kernel_identity z nz]
  ring

/-- The trace recurrence computes the same signed half-product as the
original normalization, irrespective of the selected inverse roots. -/
theorem trace_agreement [CharZero K] (k : ℕ) (a : ZMod (2*(k+1)) → ℤ)
    (ha : ∀ i, a (1-i) = -a i) (hu : ∀ i, a i=1 ∨ a i= -1)
    (H : ℤ[X]) (hH : ∀ z ∈ modes K (2*(k+1)), aeval z (fourier a) = 2*(z-1)*aeval z H) :
    (∏ t : ↥(traces K (2*(k+1))), aeval t.val (tracePolynomial k a)) =
      ∏ t : ↥(traces K (2*(k+1))), aeval (representative t) H := by
  apply prod_congr rfl
  intro t _
  obtain ⟨hm,he⟩ := representative_spec t
  obtain ⟨hz,h₁,h₂⟩ := (mem_modes (by omega)).mp hm
  rw [← he]
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K) ≠ 0) (sub_ne_zero.mpr h₁))
  rw [← hH _ hm, trace_factor k a ha hu _ hz h₂]

end
end MOResearchNotes.SunTrace
