import MOResearchNotes.ParabolaRatios
import MOResearchNotes.ParabolaDivisors

/-! # A power-saving bound for repeated parabola crossings

The cutoff L leaves at most 4n⁴/L translated exceptions. The good gaps use
at most 10L⁵ ratios and integers of size at most 24L⁶n². The elementary
cubic divisor bound suffices once n dominates L²⁴. Allowing every
fixed divisor power then gives O_ε(n^(23/6+ε)) by balancing the two counts.
-/
namespace MOResearchNotes.ParabolaPowerSaving
open MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaSieve
open MOResearchNotes.ParabolaDivisors
open Filter Asymptotics
open scoped Topology

private def cutoffConstant : ℕ := (8*64^8)*24*1000

private lemma choice_le (L : ℕ) (hL : 0 < L) :
    (4*L^3+1)*(L^2+1) ≤ 10*L^5 := by
  have ha : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
  have hb : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  calc _ ≤ (5*L^3)*(2*L^2) := Nat.mul_le_mul (by omega) (by omega)
       _ = _ := by ring

private lemma height_le (L : ℕ) (hL : 0 < L) :
    4*(2*L^3)*(L^2+2*L^3) ≤ 24*L^6 := by
  have h : L^2 ≤ L^3 := Nat.pow_le_pow_right hL (by omega)
  calc _ ≤ 4*(2*L^3)*(3*L^3) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring

private lemma divisor_cutoff (L n : ℕ) (hL : 0 < L) (hn : cutoffConstant*L^24 ≤ n) :
    (8*64^8)*(4*(2*L^3)*(L^2+2*L^3))*(10*L^6)^3 ≤ n := by
  calc _ ≤ (8*64^8)*(24*L^6)*(10*L^6)^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (height_le L hL))
       _ = cutoffConstant*L^24 := by unfold cutoffConstant; ring
       _ ≤ n := hn

private lemma combine (D n L : ℕ) (hL : 0 < L)
    (bound : D ≤ n*(badGaps n L).card +
      ((4*L^3+1)*(L^2+1))*n^3*(n/(10*L^6))) :
    D*L ≤ 5*n^4 := by
  let Q := 10*L^6
  have HC : ((4*L^3+1)*(L^2+1))*L ≤ Q :=
    (Nat.mul_le_mul_right L (choice_le L hL)).trans_eq (by dsimp [Q];ring)
  have HI : ((4*L^3+1)*(L^2+1))*L*(n/Q) ≤ n := by
    calc _ ≤ Q*(n/Q) := Nat.mul_le_mul_right _ HC
         _ ≤ n := by simpa [mul_comm] using Nat.div_mul_le_self n Q
  calc D*L ≤ (n*(badGaps n L).card+((4*L^3+1)*(L^2+1))*n^3*(n/Q))*L :=
          Nat.mul_le_mul_right L bound
       _ = n*((badGaps n L).card*L) + (((4*L^3+1)*(L^2+1))*L*(n/Q))*n^3 := by ring
       _ ≤ n*(4*n^3) + n*n^3 := Nat.add_le_add (Nat.mul_le_mul_left n (badGaps_bound n L hL))
          (Nat.mul_le_mul_right _ HI)
       _ = _ := by ring

/-- For every positive integer L beyond its explicit threshold n ≥ C L²⁴,
the loss is at most 5n⁴/L. -/
theorem finite_power_saving (n L : ℕ) (hL : 0 < L)
    (hn : ((8*64^8)*24*1000)*L^24 ≤ n) :
    (n.choose 4-(points n).card)*L ≤ 5*n^4 := by
  let Q := 10*L^6
  apply combine _ n L hL
  apply ParabolaRatios.finite_bound n L (n/Q) signedDivisors
    (fun _ _ hm hf => mem_signed hm hf)
  intro m _ hm
  exact divisor_budget _ Q n (by dsimp [Q]; positivity) (divisor_cutoff L n hL hn) m hm

/-- Uniform divisor powers. Only primes below 2^k need a constant. -/
theorem signed_power (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℤ, (signedDivisors m).card ^ k ≤ C * m.natAbs := by
  obtain ⟨B,hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).bddAbove_range
  obtain ⟨A,hA⟩ := exists_nat_gt (max (2*B) 1)
  have hA0 : 1 ≤ A := by exact_mod_cast (le_max_right _ _).trans hA.le
  have small (e : ℕ) : (e+1)^k ≤ A * 2^e := by
    have H : ((↑(e+1) : ℝ)^k * (1/2:ℝ)^(e+1)) ≤ B :=
      hB (Set.mem_range_self (e+1))
    rw [one_div, inv_pow, ←div_eq_mul_inv, div_le_iff₀ (by positivity), pow_succ] at H
    have T := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hA.le)
      (by positivity : 0 ≤ (2:ℝ)^e)
    have U : (↑(e+1) : ℝ)^k ≤ A * (2:ℝ)^e := by linarith
    exact_mod_cast U
  have one (p e : ℕ) (hp : 2 ≤ p) :
      (e+1)^k ≤ (if p < 2^k then A else 1) * p^e := by
    split_ifs with h
    · exact (small _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e))
    rw [one_mul]
    calc (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
         _ = (2^k)^e := by rw [←pow_mul, Nat.mul_comm, pow_mul]
         _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt h) _
  have bound (n : ℕ) : n.divisors.card ^ k ≤ A^(2^k)*n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [Nat.ne_of_gt hk]
    rw [Nat.card_divisors hn,←Finset.prod_pow]
    calc (∏ p ∈ n.primeFactors, (n.factorization p+1)^k) ≤
          ∏ p ∈ n.primeFactors, (if p < 2^k then A else 1)*p^(n.factorization p) :=
            Finset.prod_le_prod' fun p hp => one _ _ (Nat.prime_of_mem_primeFactors hp).two_le
         _ = (A^(n.primeFactors.filter (· < 2^k)).card)*n := by
            rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.prod_const]
            congr 1
            simpa [Finsupp.prod] using Nat.factorization_prod_pow_eq_self hn
         _ ≤ _ := by
            apply Nat.mul_le_mul_right
            apply Nat.pow_le_pow_right hA0
            exact (Finset.card_le_card (show n.primeFactors.filter (· < 2^k) ⊆ Finset.range (2^k)
              from fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range _)
  refine ⟨2^k*A^(2^k),by positivity, fun m => ?_⟩
  have hcard : (signedDivisors m).card ≤ 2*m.natAbs.divisors.card :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans_eq (two_mul _).symm)
  exact (Nat.pow_le_pow_left hcard k).trans (by rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ (bound _))

private lemma uniform_divisors {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ, m.natAbs ≤ 24*n^3 →
      (signedDivisors m).card ≤ ⌊B*(n:ℝ)^ε⌋₊ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/ε)
  have hk0 : 0 < k := by exact_mod_cast lt_trans (by positivity : 0 < 3/ε) hk
  obtain ⟨C,hC,H⟩ := signed_power k hk0
  refine ⟨(C:ℝ)*24,by positivity, fun n hn m hm => Nat.le_floor ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have left : ((signedDivisors m).card:ℝ)^k ≤ (C:ℝ)*(24*(n:ℝ)^3) := by
    exact_mod_cast (H m).trans (Nat.mul_le_mul_left _ hm)
  suffices T : ((signedDivisors m).card:ℝ)^k ≤ (C*24*(n:ℝ)^ε)^k from
    le_of_not_gt (fun h => (not_lt_of_ge T) (pow_lt_pow_left₀ h (by positivity) hk0.ne'))
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
  have scale : (C:ℝ)*24 ≤ (C*24:ℝ)^k := by
    exact_mod_cast Nat.le_self_pow hk0.ne' (C*24)
  have p : (n:ℝ)^3 ≤ (n:ℝ)^(ε*k) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    push_cast
    linarith [(div_lt_iff₀ hε).mp hk]
  rw [←mul_assoc] at left
  exact left.trans (mul_le_mul scale p (by positivity) (by positivity))

/-- The sixth-root cutoff balances 4 n⁴/L against L⁵ n³ before the divisor loss. -/
theorem elementary_power_family {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => (n.choose 4:ℝ)-(points n).card) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(23/6+ε)) := by
  obtain ⟨B,hB,divs⟩ := uniform_divisors hε
  apply IsBigO.of_bound (8+20*B)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let L := ⌊(n:ℝ)^(1/6:ℝ)⌋₊
  let M := ⌊B*(n:ℝ)^ε⌋₊
  have hL : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one];exact Real.one_le_rpow hn' (by norm_num))
  have small : L^6 ≤ n := by
    have low : (L:ℝ) ≤ (n:ℝ)^(1/6:ℝ) := Nat.floor_le (by positivity)
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast] at low
    exact_mod_cast low
  have near : (n:ℝ)^(1/6:ℝ) ≤ 2*L := by
    have : 1 ≤ (L:ℝ) := by exact_mod_cast hL
    have hi := Nat.lt_floor_add_one ((n:ℝ)^(1/6:ℝ))
    dsimp [L] at *
    linarith
  let D := n.choose 4-(points n).card
  have H := ParabolaRatios.finite_bound n L M signedDivisors
    (fun _ _ hm hf => mem_signed hm hf) (fun m _ hm => divs n hn m (hm.trans (by
      calc _ ≤ (24*L^6)*n^2 := Nat.mul_le_mul_right _ (height_le L hL)
           _ ≤ (24*n)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
           _ = _ := by ring)))
  have fin : D*L ≤ 4*n^4+10*n^4*M := by
    calc D*L ≤ (n*(badGaps n L).card+(10*L^5)*n^3*M)*L := Nat.mul_le_mul_right _
          (H.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choice_le L hL))) _))
         _ = n*((badGaps n L).card*L)+10*n^3*L^6*M := by ring
         _ ≤ n*(4*n^3)+10*n^3*n*M :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (badGaps_bound n L hL))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
         _ = _ := by ring
  have fr : (D:ℝ)*L ≤ 4*(n:ℝ)^4+10*(n:ℝ)^4*M := by exact_mod_cast fin
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ←Nat.cast_sub (count_le n),
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(1/6:ℝ))
  have Mbound : (M:ℝ) ≤ B*(n:ℝ)^ε := Nat.floor_le (by positivity)
  have npos : 0 < (n:ℝ) := by linarith
  calc (D:ℝ)*(n:ℝ)^(1/6:ℝ) ≤ D*(2*(L:ℝ)) := by gcongr
       _ = 2*((D:ℝ)*L) := by ring
       _ ≤ 2*(4*(n:ℝ)^4+10*(n:ℝ)^4*M) := by gcongr
       _ ≤ 2*(4*(n:ℝ)^4*(n:ℝ)^ε+10*(n:ℝ)^4*(B*(n:ℝ)^ε)) := by
          exact mul_le_mul_of_nonneg_left (add_le_add
            (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn' hε.le))
            (mul_le_mul_of_nonneg_left Mbound (by positivity))) (by positivity)
       _ = (8+20*B)*(n:ℝ)^(23/6+ε)*(n:ℝ)^(1/6:ℝ) := by
          rw [mul_assoc (8+20*B),←Real.rpow_add npos,show 23/6+ε+1/6 = 4+ε by ring,
            Real.rpow_add npos,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
          ring

/-- The original explicit exponent is recovered at ε=1/8. -/
theorem elementary_power_saving :
    (fun n : ℕ => (n.choose 4:ℝ)-(points n).card) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(95/24:ℝ)) := by
  rw [show (95/24:ℝ) = 23/6 + 1/8 by norm_num]
  exact elementary_power_family (by norm_num)

end MOResearchNotes.ParabolaPowerSaving
