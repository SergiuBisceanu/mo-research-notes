import MOResearchNotes.ParabolaIntegerSlices
import MOResearchNotes.ParabolaTotientMean

/-! Integer verticals in the integer-parabola polygon. We sum the actual
number of crossing pairs minus the number of distinct crossing points on
each such vertical. -/
namespace MOResearchNotes.ParabolaIntegerDeficit
open Finset Filter MOResearchNotes.ParabolaIncidence MOResearchNotes.ParabolaRationalSlices
open scoped Asymptotics Classical

def loss (n m : ℕ) : ℕ :=
  (slice n m).card - ((slice n m).image hit).card

def integerDeficit (n : ℕ) : ℕ := ∑ m ∈ range n, loss n m

private theorem log_shift (a b n : ℕ) (ha : a≤n) (hb : b≤n) :
    |(a:ℝ)*b*(Real.log n-Real.log (min a b : ℕ))| ≤ (n:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos a with rfl|a0
  · simp
  rcases Nat.eq_zero_or_pos b with rfl|b0
  · simp
  let K := min a b
  have K0 : (0:ℝ)<K := by exact_mod_cast lt_min a0 b0
  have Kn : (K:ℝ)≤n := by exact_mod_cast (min_le_left a b).trans ha
  have n0 : (0:ℝ)<n := K0.trans_le Kn
  have ab : (a:ℝ)*b ≤ n*(K:ℝ) := by
    rcases le_total a b with h|h
    · simp only [K,min_eq_left h];rw [mul_comm];gcongr
    · simp only [K,min_eq_right h];gcongr
  have l0 := Real.log_le_log K0 Kn
  change |(a:ℝ)*b*(Real.log n-Real.log (K:ℝ))|≤_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr l0))]
  calc (a:ℝ)*b*(Real.log n-Real.log (K:ℝ)) ≤ n*(K:ℝ)*(n/(K:ℝ)) := by
         apply mul_le_mul ab _ (sub_nonneg.mpr l0) (by positivity)
         rw [←Real.log_div n0.ne' K0.ne'];exact Real.log_le_self (by positivity)
       _ = _ := by field_simp

private theorem weight_sum (n : ℕ) :
    (∑ m ∈ range n, (m:ℝ)*(↑(n-1-m):ℝ)) = (n:ℝ)*(n-1)*(n-2)/6 := by
  let f (i : ℕ) : ℝ := (i:ℝ)*(i-1)*(3*n-2*i-2)/6
  calc _ = ∑ m ∈ range n, (f (m+1)-f m) := by
         apply sum_congr rfl
         intro m hm
         have h := mem_range.mp hm
         rw [Nat.cast_sub (by omega : m≤n-1),Nat.cast_sub (by omega : 1≤n)]
         dsimp [f];push_cast;ring
       _ = _ := by rw [sum_range_sub];dsimp [f];ring

/-- Summing a uniform estimate on each rectangular slice gives the leading
coefficient for the geometric deficit restricted to integer abscissae. -/
theorem sum_integer_slices (c D : ℝ) (hc : 0≤c) (hD : 0≤D)
    (perLine : ∀ n m : ℕ, m<n →
      |((slice n m).card:ℝ)-c*m*(↑(n-1-m):ℝ)*Real.log (min m (n-1-m):ℕ)|≤D*m*(↑(n-1-m):ℝ)) :
    (fun n : ℕ => (integerDeficit n:ℝ)-(c/6)*(n:ℝ)^3*Real.log n)
      =O[atTop] (fun n : ℕ => (n:ℝ)^3) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨D+2*c+1,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n nh
  have n2 : (2:ℝ)≤n := by exact_mod_cast nh
  let wt (m : ℕ) : ℝ := (m:ℝ)*(↑(n-1-m):ℝ)
  have single (m : ℕ) (hm : m∈range n) :
      |(loss n m:ℝ)-c*wt m*Real.log n| ≤ (D+c+1)*(n:ℝ)^2 := by
    let b := n-1-m
    let K := min m b
    have mn := mem_range.mp hm
    have bn : b≤n := by dsimp [b];omega
    have mn' : (m:ℝ)≤n := by exact_mod_cast mn.le
    have bn' : (b:ℝ)≤n := by exact_mod_cast bn
    have ww : wt m ≤ (n:ℝ)^2 := by change (m:ℝ)*b≤_;rw [pow_two];gcongr
    have U := perLine n m mn
    change |((slice n m).card:ℝ)-c*m*b*Real.log (K:ℝ)| ≤ D*m*b at U
    have V := log_shift m b n mn.le bn
    have I : (((slice n m).image hit).card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (ParabolaIntegerSlices.integer_heights mn).trans
        (show m*(n-1-m)≤n^2 by rw [pow_two];exact Nat.mul_le_mul mn.le bn)
    have J : (loss n m:ℝ) = ((slice n m).card:ℝ)-(((slice n m).image hit).card:ℝ) :=
      Nat.cast_sub card_image_le
    rw [J,abs_le]
    obtain ⟨u,u'⟩ := abs_le.mp U
    obtain ⟨v,v'⟩ := abs_le.mp V
    change -(n:ℝ)^2 ≤ (m:ℝ)*b*(Real.log n-Real.log (K:ℝ)) at v
    change (m:ℝ)*b*(Real.log n-Real.log (K:ℝ))≤(n:ℝ)^2 at v'
    have V₁ := mul_le_mul_of_nonneg_left v hc
    have V₂ := mul_le_mul_of_nonneg_left v' hc
    have D₁ := mul_le_mul_of_nonneg_left ww hD
    change (m:ℝ)*b≤_ at ww
    change D*((m:ℝ)*b)≤_ at D₁
    rw [show wt m=(m:ℝ)*(b:ℝ) from rfl]
    constructor <;> nlinarith only [I,u,u',V₁,V₂,D₁,Nat.cast_nonneg (((slice n m).image hit).card) (α:=ℝ)]
  have sum_bound : |(integerDeficit n:ℝ) - c*(∑ m ∈ range n,wt m)*Real.log n|
      ≤ (D+c+1)*(n:ℝ)^3 := by
    rw [integerDeficit,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum single).trans
    simp;ring_nf;exact le_rfl
  have ws : ∑ m ∈ range n,wt m=(n:ℝ)*(n-1)*(n-2)/6 := weight_sum n
  rw [ws] at sum_bound
  obtain ⟨lo,hi⟩ := abs_le.mp sum_bound
  let x : ℝ := n
  have lx : 0≤Real.log x := Real.log_nonneg (by dsimp [x];linarith)
  have ux : Real.log x≤x := Real.log_le_self (by positivity)
  have dl : 0 ≤ x^3-x*(x-1)*(x-2) := by dsimp [x];nlinarith only [n2,sq_nonneg ((n:ℝ)-1)]
  have du : x^3-x*(x-1)*(x-2) ≤ 3*x^2 := by dsimp [x];nlinarith only [n2]
  have low := mul_nonneg (mul_nonneg hc dl) lx
  have high := mul_le_mul_of_nonneg_left (mul_le_mul du ux lx (by positivity)) hc
  change ‖(integerDeficit n:ℝ)-(c/6)*x^3*Real.log x‖≤_ * ‖x^3‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤x^3 by positivity),abs_le]
  dsimp only [x] at low high ⊢
  constructor <;> nlinarith only [lo,hi,low,high,mul_nonneg hc (show 0≤(n:ℝ)^3 by positivity)]

/-- The part of the actual crossing deficit supported on integer abscissae
equals n³ log(n) / π² up to an error of order n³. -/
theorem integer_asymptotic :
    (fun n : ℕ => (integerDeficit n:ℝ)-(1/Real.pi^2)*(n:ℝ)^3*Real.log n)
      =O[atTop] (fun n : ℕ => (n:ℝ)^3) := by
  let c : ℝ := 6/Real.pi^2
  let D : ℝ := 3+18/Real.pi^2
  have coeff : c/6=1/Real.pi^2 := by dsimp [c];ring
  rw [←coeff]
  apply sum_integer_slices c D (by dsimp [c];positivity) (by dsimp [D];positivity)
  intro n m hm
  let b := n-1-m
  let K := min m b
  rw [ParabolaIntegerSlices.integer_slice_count hm]
  change |((∑ v ∈ Icc 2 K, v.totient*(m/v)*(b/v):ℕ):ℝ)-c*m*b*Real.log (K:ℝ)| ≤ D*m*b
  rcases Nat.eq_zero_or_pos m with rfl|m0
  · simp [K]
  by_cases bz : b=0
  · simp [K,bz]
  have kp : 0<K := lt_min m0 (Nat.pos_of_ne_zero bz)
  have cut : Icc 1 K=insert 1 (Icc 2 K) := by ext v;simp;omega
  let T := ∑ v ∈ Icc 2 K, (v.totient:ℝ)/(v:ℝ)^2
  have mass : ParabolaTotientMean.totientMass K=1+T := by
    unfold ParabolaTotientMean.totientMass
    rw [cut,sum_insert (by simp)]
    simp [T]
  obtain ⟨A,B⟩ := ParabolaTotientMean.totient_mean kp
  rw [mass] at A B
  change 0≤1+T-c*Real.log K at A
  change 1+T-c*Real.log K≤18/Real.pi^2 at B
  have W₁ := mul_le_mul_of_nonneg_left A (show 0≤(m:ℝ)*b by positivity)
  have W₂ := mul_le_mul_of_nonneg_left B (show 0≤(m:ℝ)*b by positivity)
  have F := ParabolaIntegerSlices.floor_error m b
  change |(m:ℝ)*b*T-((∑ v ∈ Icc 2 K,v.totient*(m/v)*(b/v):ℕ):ℝ)|≤2*m*b at F
  obtain ⟨f,g⟩ := abs_le.mp F
  dsimp only [D]
  rw [abs_le]
  constructor <;> nlinarith only [W₁,W₂,f,g,
    (show 0≤(18/Real.pi^2)*m*b by positivity),(show 0≤(m:ℝ)*b by positivity)]

end MOResearchNotes.ParabolaIntegerDeficit
