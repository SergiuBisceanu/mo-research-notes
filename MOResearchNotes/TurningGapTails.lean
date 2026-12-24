import MOResearchNotes.TurningMeanArea

/-! Independent rotations erase the effect of unequal gap lengths
exponentially fast, at any fixed number of vertices. -/
namespace MOResearchNotes.TurningGapTails
open Finset MeasureTheory Set intervalIntegral Filter
open scoped Topology

variable {n : ℕ}

noncomputable def survival (L : ℝ) (u : Fin n → ℝ) (s : ℝ) : ℝ :=
  (∑ i, max (u i-s) 0)/L

noncomputable def shortfall (L : ℝ) (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..L, Real.sin s*(survival L u s)^k

private lemma cont (L : ℝ) (u : Fin n → ℝ) : Continuous (survival L u) := by
  unfold survival; fun_prop

private lemma small_gap {L a : ℝ} (hL : 0<L) (u : Fin n → ℝ)
    (hu : ∑ i,u i=L) (ha : ∀ i,a≤u i) {s : ℝ} (hs : s≤a) :
    survival L u s=1-n*s/L := by
  unfold survival
  simp only [max_eq_left (sub_nonneg.mpr (hs.trans (ha _)))]
  simp [sum_sub_distrib,hu,sub_div,hL.ne']

private lemma anti {L : ℝ} (hL : 0<L) (u : Fin n → ℝ) : Antitone (survival L u) := by
  intro a b hab; unfold survival
  gcongr with i

/-- Two lists of equally many gaps have the same polynomial asymptotics:
their normalized mean area deficits differ by an explicit geometric tail. -/
theorem exponential_comparison {L a : ℝ} (hL : 0<L) (ha : 0<a) (hab : a≤L)
    (u v : Fin n → ℝ) (hu : ∑ i,u i=L) (hv : ∑ i,v i=L)
    (au : ∀ i,a≤u i) (av : ∀ i,a≤v i) (k : ℕ) :
    |shortfall L u k-shortfall L v k| ≤ (1-n*a/L)^k*(L-a) := by
  let f (z : Fin n → ℝ) (s : ℝ) := Real.sin s*(survival L z s)^k
  have intg (z : Fin n → ℝ) (l r : ℝ) : IntervalIntegrable (f z) volume l r :=
    (Real.continuous_sin.mul ((cont L z).pow k)).intervalIntegrable _ _
  have near : (∫ s in (0:ℝ)..a,f u s)=(∫ s in (0:ℝ)..a,f v s) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le ha.le] at hx
    dsimp [f]; rw [small_gap hL u hu au hx.2,small_gap hL v hv av hx.2]
  have sub : shortfall L u k-shortfall L v k=∫ s in a..L,f u s-f v s := by
    change (∫ x in (0:ℝ)..L,f u x)-(∫ x in (0:ℝ)..L,f v x)=_
    rw [←integral_add_adjacent_intervals (intg u 0 a) (intg u a L),
        ←integral_add_adjacent_intervals (intg v 0 a) (intg v a L),near,
        integral_sub (intg u a L) (intg v a L)];ring
  rw [sub]
  have bound (z : Fin n → ℝ) (hz : ∑ i,z i=L) (az : ∀ i,a≤z i) (x : ℝ) (hx : a≤x) :
      0≤(survival L z x)^k ∧ (survival L z x)^k≤(1-n*a/L)^k := by
    have hnon : 0≤survival L z x := by unfold survival; positivity
    refine ⟨pow_nonneg hnon _,pow_le_pow_left₀ hnon ?_ k⟩
    exact (anti hL z hx).trans_eq (small_gap hL z hz az le_rfl)
  have H := norm_integral_le_of_norm_le_const (a:=a) (b:=L)
    (f:=fun s => f u s-f v s) (C:=(1-n*a/L)^k) (fun x hx => by
      rw [uIoc_of_le hab] at hx
      obtain ⟨U,U'⟩ := bound u hu au x hx.1.le
      obtain ⟨V,V'⟩ := bound v hv av x hx.1.le
      rw [Real.norm_eq_abs]
      change |Real.sin x*(survival L u x)^k-Real.sin x*(survival L v x)^k|≤_
      rw [←mul_sub,abs_mul]
      calc _ ≤ 1*|(survival L u x)^k-(survival L v x)^k| :=
             mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (abs_nonneg _)
           _ ≤ _ := by rw [one_mul,abs_le];constructor <;> linarith)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using H

/-- For regular spacing K, the normalized deficit is a single sine integral. -/
noncomputable def regular (K : ℝ) (k : ℕ) :=
  ∫ s in (0:ℝ)..K,Real.sin s*(1-s/K)^k

noncomputable def factor (K : ℝ) (k : ℕ) := K^2/((k+1:ℝ)*(k+2:ℝ))

private theorem by_parts {K : ℝ} (hK : 0<K) (k : ℕ) (u u' : ℝ → ℝ)
    (du : ∀ s,HasDerivAt u (u' s) s) (cu : Continuous u') :
    (∫ s in (0:ℝ)..K,u s*(1-s/K)^k)=
      K/(k+1)*(u 0+∫ s in (0:ℝ)..K,u' s*(1-s/K)^(k+1)) := by
  let c : ℝ := K/(k+1)
  let v (s : ℝ) := -c*(1-s/K)^(k+1)
  have dv (s : ℝ) : HasDerivAt v ((1-s/K)^k) s := by
    have H := ((((hasDerivAt_id s).div_const K).const_sub 1).pow (k+1)).const_mul (-c)
    dsimp [v,c]
    convert H using 1
    simp only [Nat.succ_sub_one,Nat.cast_succ,id_eq]
    dsimp [c];field_simp [hK.ne']
  have I := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=K) (fun s _ => (du s).continuousAt.continuousWithinAt)
    (fun s _ => (dv s).continuousAt.continuousWithinAt) (fun s _ => du s) (fun s _ => dv s)
    (cu.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s : ℝ => (1-s/K)^k)).intervalIntegrable _ _)
  have V (s : ℝ) : u' s*v s = -c*(u' s*(1-s/K)^(k+1)) := by dsimp [v];ring
  simp_rw [V] at I
  rw [intervalIntegral.integral_const_mul] at I
  dsimp [v] at I
  simp [hK.ne'] at I
  dsimp [c] at I
  linear_combination I

/-- Two integrations by parts give the regular integral at every sample size. -/
theorem regular_recurrence {K : ℝ} (hK : 0<K) (k : ℕ) :
    regular K k=factor K k*(1-regular K (k+2)) := by
  have a := by_parts hK k Real.sin Real.cos Real.hasDerivAt_sin Real.continuous_cos
  have b := by_parts hK (k+1) Real.cos (fun s => -Real.sin s) Real.hasDerivAt_cos Real.continuous_sin.neg
  simp only [Real.sin_zero,zero_add] at a
  simp only [Real.cos_zero,neg_mul,intervalIntegral.integral_neg,Nat.cast_add,Nat.cast_one] at b
  rw [b] at a
  unfold regular factor
  rw [a]
  have h₁ : (k:ℝ)+1≠0 := by positivity
  have h₂ : (k:ℝ)+2≠0 := by positivity
  rw [show (k:ℝ)+1+1=(k:ℝ)+2 by ring]
  change K/((k:ℝ)+1)*(K/((k:ℝ)+2)*(1+ -regular K (k+2)))=K^2/(((k:ℝ)+1)*((k:ℝ)+2))*(1-regular K (k+2))
  field_simp [h₁,h₂];ring

/-- Replacing |sin s| by s already bounds the entire tail needed below. -/
theorem regular_factor_bound {K : ℝ} (hK : 0 < K) (k : ℕ) :
    |regular K k| ≤ factor K k := by
  have I := by_parts hK k id (fun _ => 1) hasDerivAt_id continuous_const
  have J := by_parts hK (k+1) (fun _ => 1) (fun _ => 0)
    (fun s => hasDerivAt_const s (1:ℝ)) continuous_const
  simp only [id_eq,zero_add,one_mul] at I
  simp [Nat.cast_add] at J
  calc |regular K k| ≤ ∫ s in (0:ℝ)..K, |Real.sin s*(1-s/K)^k| :=
          abs_integral_le_integral_abs hK.le
       _ ≤ ∫ s in (0:ℝ)..K, s*(1-s/K)^k := by
          refine integral_mono_on hK.le (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
          intro s hs
          have a : 0 ≤ (1-s/K)^k := pow_nonneg (sub_nonneg.mpr ((div_le_one hK).mpr hs.2)) _
          rw [abs_mul,abs_of_nonneg a]
          exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg hs.1)) a
       _ = factor K k := by
          rw [I,J,show (k:ℝ)+1+1=(k:ℝ)+2 by ring]
          unfold factor
          rw [div_mul_div_comm,pow_two]

/-- Stop after m substitutions into the two-step recurrence. -/
noncomputable def truncation (K : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => factor K k * (1 - truncation K (k+2) m)

/-- At every order the error is bounded by the first omitted product. -/
theorem all_order_error {K : ℝ} (hK : 0 < K) (k m : ℕ) :
    |regular K k - truncation K k m| ≤ ∏ i ∈ Finset.range (m+1), factor K (k+2*i) := by
  induction m generalizing k with
  | zero => simpa [truncation] using regular_factor_bound hK k
  | succ m ih =>
    rw [truncation,regular_recurrence hK k,←mul_sub,sub_sub_sub_cancel_left,
      abs_mul,abs_sub_comm (truncation K (k+2) m),abs_of_nonneg
      (show 0 ≤ factor K k by unfold factor; positivity),prod_range_succ']
    simp only [mul_zero,add_zero,show ∀ i : ℕ, k+2*(i+1)=k+2+2*i by intro i;omega]
    rw [mul_comm _ (factor K k)]
    exact mul_le_mul_of_nonneg_left (ih (k+2)) (by unfold factor; positivity)

/-- The first two terms have an explicit sixth-order remainder for all k. -/
theorem two_term_error {K : ℝ} (hK : 0<K) (k : ℕ) :
    |regular K k-(factor K k-factor K k*factor K (k+2))| ≤
      factor K k*factor K (k+2)*factor K (k+4)*(1+K) := by
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold factor;positivity) (by linarith))
  simpa [truncation,prod_range_succ,mul_sub] using all_order_error hK k 2

private theorem uniform_shortfall {L K : ℝ} (hK : 0<K) (hL : 0<L) (hKL : K≤L)
    (len : (n:ℝ)*K=L) (k : ℕ) (hk : k≠0) :
    shortfall L (fun _ : Fin n => K) k = regular K k := by
  let f (s : ℝ) := Real.sin s*(survival L (fun _ : Fin n => K) s)^k
  have intg (a b : ℝ) : IntervalIntegrable f volume a b :=
    (Real.continuous_sin.mul ((cont L _).pow k)).intervalIntegrable _ _
  have small : (∫ s in (0:ℝ)..K,f s)=regular K k := by
    apply integral_congr
    intro x h
    rw [uIcc_of_le hK.le] at h
    dsimp [f]
    rw [small_gap hL (fun _ : Fin n => K) (by simpa using len) (fun _ => le_rfl) h.2]
    have eq : n*x/L=x/K := by field_simp [hK.ne',hL.ne']; linear_combination x*len
    rw [eq]
  have far : (∫ s in K..L,f s)=0 := by
    have H (s : ℝ) (hs : s∈Set.uIcc K L) : f s=0 := by
      rw [uIcc_of_le hKL] at hs
      simp [f,survival,max_eq_right (sub_nonpos.mpr hs.1),zero_pow hk]
    simpa using integral_congr H
  exact (integral_add_adjacent_intervals (intg 0 K) (intg K L)).symm.trans (by rw [small,far,add_zero])

private theorem factor_zero (K : ℝ) : Tendsto (factor K) atTop (𝓝 0) := by
  have hi (a : ℝ) : Tendsto (fun k : ℕ => ((k:ℝ)+a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have H := (tendsto_const_nhds (x:=K^2)).mul ((hi 1).mul (hi 2))
  change Tendsto (fun k : ℕ => K^2/(((k:ℝ)+1)*((k:ℝ)+2))) atTop (𝓝 0)
  simpa [div_eq_mul_inv,mul_comm] using H

private theorem regular_zero {K : ℝ} (hK : 0<K) : Tendsto (regular K) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a:=factor K)
  · filter_upwards with k
    rw [Real.norm_eq_abs]
    exact regular_factor_bound hK k
  · exact factor_zero K

private theorem regular_leading {K : ℝ} (hK : 0<K) :
    Tendsto (fun k : ℕ => (k:ℝ)^2*regular K k) atTop (𝓝 (K^2)) := by
  have G := ((tendsto_const_nhds (x:=K^2)).mul ((tendsto_natCast_div_add_atTop (1:ℝ)).mul
    (tendsto_natCast_div_add_atTop (2:ℝ)))).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).sub ((regular_zero hK).comp (tendsto_add_atTop_nat 2)))
  simp only [mul_one,sub_zero] at G
  refine G.congr (fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [regular_recurrence hK k]
  unfold factor
  field_simp

/-- The normalized mean deficit for every positive finite gap list satisfies
k² times the shortfall tending to the square of the mean spacing. -/
theorem leading_limit {n : ℕ} (hn : 0<n) {L : ℝ} (hL : 0<L) (u : Fin n → ℝ)
    (pos : ∀ i,0<u i) (len : ∑ i,u i=L) :
    Tendsto (fun k : ℕ => (k:ℝ)^2*shortfall L u k) atTop (𝓝 ((L/n)^2)) := by
  let K := L/n
  have hK : 0<K := by dsimp [K];positivity
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have hKL : K≤L := (div_le_self hL.le (by exact_mod_cast hn))
  have nK : (n:ℝ)*K=L := by dsimp [K];field_simp
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  let a := min K ((Finset.univ.image u).min' (ne.image u))
  have haK : a≤K := min_le_left _ _
  have ha : 0<a := lt_min hK (by obtain ⟨i,_,e⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image u) (ne.image u)); rw [←e];exact pos i)
  have au (i : Fin n) : a ≤ u i := (min_le_right _ _).trans (min'_le _ _ (mem_image_of_mem u (mem_univ _)))
  let ρ := 1-(n:ℝ)*a/L
  have ρ0 : 0≤ρ := sub_nonneg.mpr ((div_le_one hL).mpr ((mul_le_mul_of_nonneg_left haK npos.le).trans_eq nK))
  have ρ1 : ρ<1 := by dsimp [ρ]; have := div_pos (mul_pos npos ha) hL; linarith
  have small : Tendsto (fun k : ℕ => (k:ℝ)^2*(shortfall L u k-regular K k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun k : ℕ => ((k:ℝ)^2*ρ^k)*(L-a))
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have E := exponential_comparison hL ha (haK.trans hKL) u (fun _ => K) len (by simpa using nK)
        au (fun _ => haK) k
      rw [uniform_shortfall hK hL hKL nK k (by omega)] at E
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
      exact mul_le_mul_of_nonneg_left E (sq_nonneg _)
    · simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 ρ0 ρ1).mul_const (L-a)
  have H := small.add (regular_leading hK)
  simpa [mul_sub] using H

end MOResearchNotes.TurningGapTails
