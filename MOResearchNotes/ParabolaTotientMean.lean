import MOResearchNotes.ParabolaDefectLower

/-! A bounded-error form of the mean of `φ(d)/d²`.  The elementary identity
`∑_{d ∣ m} φ(d)=m` suffices: after interchanging two finite sums the missing
square-reciprocal tails cost less than two in total. -/
noncomputable section
namespace MOResearchNotes.ParabolaTotientMean
open Finset Filter
open scoped Topology

/-- The arithmetic mass governing the number of chord pairs on an integral slice. -/
def totientMass (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, (d.totient:ℝ)/(d:ℝ)^2

private def partialZeta (m : ℕ) : ℝ := ∑ j ∈ range (m+1), (1:ℝ)/(j:ℝ)^2

private lemma partial_eq (m : ℕ) : partialZeta m = ∑ j ∈ Icc 1 m, (1:ℝ)/(j:ℝ)^2 := by
  have he : range (m+1) = insert 0 (Icc 1 m) := by ext j; simp; omega
  simp [partialZeta,he]

private lemma zeta_tail {m : ℕ} (hm : 0 < m) : Real.pi^2/6 ≤ partialZeta m+(m:ℝ)⁻¹ := by
  have step (k : ℕ) (hk : 0<k) : partialZeta (k+1)+((k+1:ℕ):ℝ)⁻¹ ≤ partialZeta k+(k:ℝ)⁻¹ := by
    rw [partialZeta, sum_range_succ]
    change partialZeta k + _ + _ ≤ _
    push_cast
    have hp : (0:ℝ)<k := by exact_mod_cast hk
    have h : 1/((k:ℝ)+1)^2 + ((k:ℝ)+1)⁻¹ ≤ (k:ℝ)⁻¹ := by
      field_simp
      nlinarith
    linarith
  have bound (k : ℕ) (h : m≤k) : partialZeta k + (k:ℝ)⁻¹ ≤ partialZeta m+(m:ℝ)⁻¹ := by
    induction k,h using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (step k (hm.trans_le hk)).trans ih
  have conv : Tendsto partialZeta atTop (𝓝 (Real.pi^2/6)) :=
    hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto conv
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (le_add_of_nonneg_right (by positivity)).trans (bound k hk)

/-- Exact triangular convolution of the totient weights with the square reciprocals. -/
private theorem harmonic_split (N : ℕ) :
    (harmonic N:ℝ) = ∑ d ∈ Icc 1 N, ((d.totient:ℝ)/(d:ℝ)^2)*partialZeta (N/d) := by
  let S := (Icc 1 N).sigma Nat.divisors
  let T := (Icc 1 N).sigma (fun d => Icc 1 (N/d))
  let W := fun d j : ℕ => ((d.totient:ℝ)/(d:ℝ)^2)*(1/(j:ℝ)^2)
  let f := fun z : (Σ _ : ℕ, ℕ) => (⟨z.2,z.1/z.2⟩ : Σ _ : ℕ, ℕ)
  let g := fun z : (Σ _ : ℕ, ℕ) => (⟨z.2*z.1,z.1⟩ : Σ _ : ℕ, ℕ)
  have fromS {z : Σ _ : ℕ, ℕ} (hz : z∈S) : z.2∣z.1 ∧ 0<z.2 ∧ z.2≤z.1 ∧ z.1≤N := by
    obtain ⟨hm,hd⟩ := mem_sigma.mp hz
    obtain ⟨hpos,hN⟩ := mem_Icc.mp hm
    have dv := (Nat.mem_divisors.mp hd).1
    exact ⟨dv,Nat.pos_of_dvd_of_pos dv hpos,Nat.le_of_dvd hpos dv,hN⟩
  have addr (m : ℕ) (h : m∈Icc 1 N) : (m:ℝ)⁻¹ = ∑ d ∈ m.divisors, W d (m/d) := by
    have hp : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by have := (mem_Icc.mp h).1;omega)
    calc (m:ℝ)⁻¹ = (∑ d ∈ m.divisors, (d.totient:ℝ))/(m:ℝ)^2 := by
           rw [←Nat.cast_sum,Nat.sum_totient];field_simp
         _ = _ := by
           rw [sum_div];apply sum_congr rfl;intro d hd
           have eq : ((m/d:ℕ):ℝ)*d=m := by exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
           dsimp [W];rw [←eq,mul_pow];ring
  calc (harmonic N:ℝ) = ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
       _ = ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, W d (m/d) := sum_congr rfl addr
       _ = ∑ z ∈ S, W (f z).1 (f z).2 := (sum_sigma' _ _ _)
       _ = ∑ z ∈ T, W z.1 z.2 := by
         apply sum_bij' (fun z _ => f z) (fun z _ => g z)
         · intro z hz
           obtain ⟨_,hp,hq,hn⟩ := fromS hz
           exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hq.trans hn⟩,
             mem_Icc.mpr ⟨Nat.div_pos hq hp,Nat.div_le_div_right hn⟩⟩
         · intro z hz
           obtain ⟨hd,hj⟩ := mem_sigma.mp hz
           obtain ⟨d₁,_⟩ := mem_Icc.mp hd
           obtain ⟨j₁,j₂⟩ := mem_Icc.mp hj
           have hpos := Nat.mul_pos j₁ d₁
           exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,(Nat.le_div_iff_mul_le d₁).mp j₂⟩,
             Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hpos.ne'⟩⟩
         · intro z hz
           obtain ⟨dv,_,_,_⟩ := fromS hz
           cases z with | mk m d => simp_all [g,f,Nat.div_mul_cancel dv]
         · intro z hz
           obtain ⟨hd,_⟩ := mem_sigma.mp hz
           have hp := (mem_Icc.mp hd).1
           cases z with | mk d j => simp_all [g,f,Nat.mul_div_cancel _ hp]
         · intros;rfl
       _ = _ := by
         rw [sum_sigma]
         apply sum_congr rfl;intro d _
         rw [partial_eq,mul_sum]

/-- Restoring the square-reciprocal tails to the divisor convolution costs at most two. -/
theorem zeta_times_mass_le {N : ℕ} (hN : 0<N) :
    (Real.pi^2/6)*totientMass N ≤ (harmonic N:ℝ)+2 := by
  have each (d : ℕ) (hd : d∈Icc 1 N) :
      (Real.pi^2/6)*((d.totient:ℝ)/(d:ℝ)^2) ≤
        ((d.totient:ℝ)/(d:ℝ)^2)*partialZeta (N/d)+2/N := by
    obtain ⟨dp,dle⟩ := mem_Icc.mp hd
    have de := Nat.div_pos dle dp
    have hf : N ≤ 2*(N/d)*d := by
      have hh := Nat.mod_add_div N d
      have h := Nat.mod_lt N dp
      nlinarith [Nat.mul_le_mul_right d de]
    have hp : 0<(d:ℝ) := by exact_mod_cast dp
    have hq : 0<((N/d:ℕ):ℝ) := by exact_mod_cast de
    have hN' : 0<(N:ℝ) := by exact_mod_cast hN
    have H : (N:ℝ) ≤ 2*((N/d:ℕ):ℝ)*d := by exact_mod_cast hf
    have t : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have a : ((d.totient:ℝ)/(d:ℝ)^2)*((N/d:ℕ):ℝ)⁻¹ ≤ 2/N := by
      calc _ ≤ (d/(d:ℝ)^2)*((N/d:ℕ):ℝ)⁻¹ := by gcongr
           _ ≤ _ := by
             field_simp
             nlinarith [mul_le_mul_of_nonneg_left H hp.le]
    have c := mul_le_mul_of_nonneg_right (zeta_tail de) (show (0:ℝ) ≤ d.totient/(d:ℝ)^2 by positivity)
    linarith
  have hh := sum_le_sum each
  rw [←mul_sum,sum_add_distrib,←harmonic_split] at hh
  simpa [totientMass, Nat.card_Icc, Nat.cast_sub, hN.ne', mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N:ℝ)≠0)] using hh

/-- A uniform error with the exact leading coefficient, valid from `N=1`. -/
theorem totient_mean {N : ℕ} (hN : 0<N) :
    0 ≤ totientMass N - (6/Real.pi^2)*Real.log N ∧
    totientMass N - (6/Real.pi^2)*Real.log N ≤ 18/Real.pi^2 := by
  have b := MOResearchNotes.ParabolaDefectLower.harmonic_totient N
  have z : MOResearchNotes.ParabolaDefectLower.zetaBound=Real.pi^2/6 := hasSum_zeta_two.tsum_eq
  rw [z] at b
  change Real.log ((N:ℝ)+1) ≤ totientMass N*(Real.pi^2/6) at b
  have a := zeta_times_mass_le hN
  have lg : Real.log N ≤ Real.log ((N:ℝ)+1) := Real.log_le_log (by exact_mod_cast hN) (by linarith)
  have harm := harmonic_le_one_add_log N
  constructor
  · apply sub_nonneg.mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith
  · rw [sub_le_iff_le_add,div_mul_eq_mul_div,←add_div,le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    linarith

end MOResearchNotes.ParabolaTotientMean
