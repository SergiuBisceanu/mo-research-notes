import MOResearchNotes.ParabolaDyadicSlices
import MOResearchNotes.ParabolaSliceFamilies

/-! Summing the gains on vertical lines of small reduced denominator.
The cutoff is chosen after the uniform lower bound on each weighted slice. -/
namespace MOResearchNotes.ParabolaSummation
open Finset Filter
open MOResearchNotes.ParabolaIncidence
open scoped Classical

private def denoms (Q : ℕ) := (Icc 2 Q).filter fun q => q≤2*q.totient

private theorem density {Q : ℕ} (hQ : 100≤Q)
    (h : (Q:ℚ)/50 ≤ ((Ioc 0 Q).filter fun q => q≤2*q.totient).card) :
    (Q:ℝ)/100 ≤ (denoms Q).card := by
  have sub : (Ioc 0 Q).filter (fun q => q≤2*q.totient) ⊆ insert 1 (denoms Q) := by
    intro q hq; obtain ⟨H,g⟩ := mem_filter.mp hq
    rcases eq_or_ne q 1 with rfl|e
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Ioc.mp H).1;omega,(mem_Ioc.mp H).2⟩,g⟩)
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  have lower : (Q:ℚ) ≤ 50 * (((Ioc 0 Q).filter fun q => q≤2*q.totient).card:ℚ) := by linarith
  have hn : Q ≤ 50*(((Ioc 0 Q).filter fun q => q≤2*q.totient).card) := by exact_mod_cast lower
  have nn : Q ≤ 100*(denoms Q).card := by omega
  have rr : (Q:ℝ) ≤ 100*((denoms Q).card:ℝ) := by exact_mod_cast nn
  linarith

private theorem sum_slices (n N Q : ℕ) (W : ℕ → ℕ) (D : ℕ) (c η : ℝ)
    (hc : 0<c) (hη : 0<η) (hsmall : η≤c/100) (hN : 5≤N) (hn : n≤5*N)
    (lo : η*Real.log N/2≤Q) (hi : (Q:ℝ)≤η*Real.log N)
    (hdens : (Q:ℝ)/100≤(denoms Q).card)
    (weight : ∀ q ∈ denoms Q, c*(N:ℝ)^2*Real.log N ≤ (q:ℝ)*W q)
    (geo : N*∑ q ∈ denoms Q, q.totient*W q ≤ D+N*(∑ q ∈ denoms Q,q.totient)*n^2) :
    c*η/800*(N:ℝ)^3*(Real.log N)^2≤D := by
  let S := denoms Q
  let L := Real.log (N:ℝ)
  let gain := c/4*(N:ℝ)^2*L
  have L0 : 0≤L := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have g0 : 0≤gain := by dsimp [gain];positivity
  have per (q : ℕ) (hq : q∈S) :
      2*gain ≤ (q.totient:ℝ)*W q := by
    have H := weight q hq
    have h : (q:ℝ)≤2*q.totient := by exact_mod_cast (mem_filter.mp hq).2
    have T := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (W q) (α:=ℝ))
    dsimp [gain,L]; linarith
  have qbound (q : ℕ) (hq : q∈S) : q.totient≤Q :=
    (Nat.totient_le q).trans (mem_Icc.mp (mem_filter.mp hq).1).2
  have sums := sum_le_sum per
  have cost := sum_le_sum qbound
  simp only [sum_const,nsmul_eq_mul] at sums cost
  have gr : (N:ℝ)*(∑ q ∈ S,(q.totient:ℝ)*W q) ≤ D+N*(∑ q ∈ S,(q.totient:ℝ))*(n:ℝ)^2 := by
    exact_mod_cast geo
  have cr : (∑ q ∈ S,(q.totient:ℝ)) ≤ S.card*(Q:ℝ) := by exact_mod_cast cost
  have size : (n:ℝ)^2≤25*(N:ℝ)^2 := by
    calc (n:ℝ)^2 ≤ (5*(N:ℝ))^2 := by gcongr; exact_mod_cast hn
         _ = _ := by ring
  have onecost : (Q:ℝ)*(n:ℝ)^2≤gain := by
    calc (Q:ℝ)*(n:ℝ)^2 ≤ (η*L)*(25*(N:ℝ)^2) := mul_le_mul hi size (by positivity) (mul_nonneg hη.le L0)
         _ ≤ (c/100*L)*(25*(N:ℝ)^2) := by gcongr
         _ = gain := by dsimp [gain];ring
  have totalcost : (N:ℝ)*(∑ q ∈ S,(q.totient:ℝ))*(n:ℝ)^2 ≤ N*(S.card:ℝ)*gain := by
    calc _ ≤ (N:ℝ)*(S.card*(Q:ℝ))*(n:ℝ)^2 := by gcongr
         _ = (N:ℝ)*(S.card:ℝ)*((Q:ℝ)*n^2) := by ring
         _ ≤ _ := by gcongr
  have hcount : η*L/200 ≤ (S.card:ℝ) := by dsimp [S,L];linarith
  have nett : (N:ℝ)*(S.card:ℝ)*gain≤D := by
    have m := mul_le_mul_of_nonneg_left sums (Nat.cast_nonneg N (α:=ℝ))
    nlinarith only [m,gr,totalcost]
  calc c*η/800*(N:ℝ)^3*(Real.log N)^2 = (N:ℝ)*(η*L/200)*gain := by dsimp [gain,L];ring
       _ ≤ (N:ℝ)*(S.card:ℝ)*gain := by gcongr
       _ ≤ _ := nett

/-- A positive density of good denominators, uniform primitive-ratio counts
and the finite geometric loss imply a squared logarithm in the deficit. -/
theorem sum_good_denominators (W : ℕ → ℕ → ℕ)
    (hden : ∀ Q : ℕ, (Q:ℚ)/50≤((Ioc 0 Q).filter fun q => q≤2*q.totient).card)
    (hweight : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, ∀ q ∈ Icc 2 ⌊Real.log (N:ℝ)⌋₊,
      q≤2*q.totient → c*(N:ℝ)^2*Real.log N≤(q:ℝ)*W N q)
    (hgeo : ∀ N n : ℕ, 3*N+1≤n → ∀ D : Finset ℕ, (∀ q ∈ D,2≤q) →
      N*∑ q ∈ D,q.totient*W N q ≤ n.choose 4-(points n).card+N*(∑ q ∈ D,q.totient)*n^2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^3*(Real.log n)^2 ≤ ((n.choose 4-(points n).card:ℕ):ℝ) := by
  obtain ⟨c,hc,hw⟩ := hweight
  let η := min 1 (c/100)
  have e0 : 0<η := lt_min (by norm_num) (by positivity)
  have e1 : η≤1 := min_le_left _ _
  have small : η≤c/100 := min_le_right _ _
  let M := ⌈Real.exp (200/η)⌉₊
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hw
  refine ⟨c*η/400000,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*(M+N₀+6))] with n hn
  let N := n/4
  let Q := ⌊η*Real.log (N:ℝ)⌋₊
  have large : M+N₀+6≤N := by dsimp [N];omega
  have ge : 5≤N := by omega
  have scale : n≤5*N := by dsimp [N] at *;omega
  have rs : (n:ℝ) ≤ 5*(N:ℝ) := by exact_mod_cast scale
  have log0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hbig : 200/η≤Real.log (N:ℝ) := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0<N by omega))).2
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show M≤N by omega))
  have more : 200≤η*Real.log (N:ℝ) := by
    have H := (div_le_iff₀ e0).mp hbig;linarith
  have hQ : 100≤Q := (Nat.le_floor_iff (by positivity : 0≤η*Real.log (N:ℝ))).2 (by push_cast;linarith)
  have qlo : η*Real.log (N:ℝ)/2 ≤ Q := by
    have H := Nat.lt_floor_add_one (η*Real.log (N:ℝ)); dsimp [Q];linarith
  have qhi : (Q:ℝ) ≤ η*Real.log (N:ℝ) := Nat.floor_le (by positivity)
  have cap : Q≤⌊Real.log (N:ℝ)⌋₊ := Nat.floor_mono (by nlinarith [mul_le_mul_of_nonneg_right e1 log0])
  have G := hgeo N n (by dsimp [N];omega) (denoms Q) (fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1)
  have bound := sum_slices n N Q (W N) _ c η hc e0 small ge scale qlo qhi (density hQ (hden Q))
    (fun q hq => h₀ N (by omega) q (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1,
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans cap⟩) (mem_filter.mp hq).2) G
  have logn : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have n2 : n≤N^2 := by nlinarith [Nat.mul_le_mul_right N ge]
  have nl := Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast n2 : (n:ℝ)≤(N:ℝ)^2)
  rw [Real.log_pow] at nl
  norm_num at nl
  calc c*η/400000*(n:ℝ)^3*(Real.log n)^2 ≤ c*η/400000*(5*(N:ℝ))^3*(2*Real.log N)^2 := by gcongr
       _ = c*η/800*(N:ℝ)^3*(Real.log N)^2 := by ring
       _ ≤ _ := bound

/-- The actual deficit of distinct crossings in the consecutive integer
parabola polygon is at least a constant times n³(log n)². -/
theorem square_logarithmic_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^3*(Real.log n)^2 ≤ ((n.choose 4-(points n).card:ℕ):ℝ) :=
  sum_good_denominators ParabolaRationalSlices.ratioWeight
    ParabolaDenominators.good_denominators ParabolaDyadicSlices.uniform_ratio_weight
    (fun N n h D hD => ParabolaSliceFamilies.finite_aggregate n N D (by omega) hD)

end MOResearchNotes.ParabolaSummation
