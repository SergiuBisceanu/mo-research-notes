import Gauss.OrderBasis
import Gauss.SmallRows
import Gauss.Comparisons

/-!
The two *relative* remainders in (3). All asymptotics are along an arbitrary
filter of integer triples. No hypothesis on the growth of the norm is needed.
-/
namespace Gauss.PaperMean
open Real Descent Correction SmallRows Filter Topology Asymptotics
noncomputable section

variable {ν n a b c A B C D t L p q ρ : ℝ}

theorem three_errors (hn : ν^3 = n) (ha : A = b^2-a*c)
    (hb : B = n*c^2-a*b) (hc : C = a^2-n*b*c) (ht : t = a+b*ν+c*ν^2) :
    ν*A-B = (b-ν*c)*t ∧ ν*B-C = (ν^2*c-a)*t ∧ ν*C-n*A = ν*(a-ν*b)*t := by
  rw [ha,hb,hc,ht,← hn]
  exact ⟨by ring,by ring,by ring⟩

theorem equation_two (hn : ν^3 = n) (ha : A = b^2-a*c)
    (hb : B = n*c^2-a*b) (hc : C = a^2-n*b*c) (ht : t = a+b*ν+c*ν^2)
    (habc : A*B*C ≠ 0) :
    3*(G n A B C - ν) = t^2/(A*B*C) *
      (a*(a*A-b*B) + ν*b*(b*B-c*C) + ν^2*c*(c*C-a*A)) := by
  obtain ⟨⟨ha',hb'⟩,hc'⟩ := (mul_ne_zero_iff.trans (and_congr_left' mul_ne_zero_iff)).mp habc
  unfold G
  field_simp
  linear_combination gauss hn ha hb hc ht

/-- The polar coordinates on the plane give both the radius and the
homogeneous cubic in the numerator of the mean. -/
theorem plane (p q : ℝ) :
    X p q + Y p q + Z p = 3 ∧
    (X p q-1)^2 + (Y p q-1)^2 + (Z p-1)^2 = 6 * R p q ∧
    3 * H p q = (Y p q-1)^2*(X p q-1) + (X p q-1)^2*(Z p-1) +
      (Z p-1)^2*(Y p q-1) - 3*(X p q-1)*(Y p q-1)*(Z p-1) := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold X Y Z R H
  refine ⟨by ring,?_,?_⟩
  · linear_combination 2*q^2*hr
  · ring_nf
    simp only [show (√3)^3 = 3*√3 by rw [pow_succ,hr],hr]
    ring

/-- The identities just above (3), including the exact change of scale
between the two leading terms. -/
theorem leading_terms (hν : ν^3 = n) (hv : ν ≠ 0) (hL : 0 < L)
    (htL : t*L = D) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C)
    (hc : Coordinates ν A B C (L/3) p q)
    (he : R p q = ρ^2)
    (ha : A ≠ 0) (hb : B ≠ 0) (hc' : C ≠ 0) :
    ρ^2 = t^2/L ∧
    3*G n A B C/ν = Y p q / Z p + X p q / Y p q + Z p / X p q ∧
    P p q * (G n A B C/ν - 1) = 3*ρ^2 + H p q ∧
    t^2/B = 3*ν*ρ^2/Y p q ∧ t^2/B = X p q^2*(D^2/(9*B*C^2)) := by
  have hk : L/3 ≠ 0 := by positivity
  have hx : X p q ≠ 0 := hc.x.symm ▸ div_ne_zero hc' hk
  have hy : Y p q ≠ 0 := by rw [hc.y]; exact div_ne_zero (mul_ne_zero hv hb) hk
  have hz : Z p ≠ 0 := by rw [hc.z]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) ha) hk
  have h := uncorrected hx hy hz
  have hm := hc.mean hk hν hv ha hb hc'
  rw [← hm,he,mul_comm] at h
  have hR := hc.norm hk hν hD
  rw [← htL,he,show 3*(L/3) = L by ring] at hR
  have hr : ρ^2 = t^2/L := by
    field_simp
    apply mul_right_cancel₀ (show L^2 ≠ 0 by positivity)
    linear_combination -hR
  refine ⟨hr,?_,h,?_,?_⟩
  · rw [mul_div_assoc,hm]
    ring
  · rw [hr,hc.y]
    field_simp
  · rw [hc.x,← htL]
    field_simp
    ring

theorem cubic_order {ι : Type*} {l : Filter ι} {p q r : ι → ℝ}
    (h : ∀ᶠ i in l, R (p i) (q i) = (r i)^2) :
    (fun i => H (p i) (q i)) =O[l] (fun i => (r i)^3) := by
  apply IsBigO.of_bound 4
  filter_upwards [h] with i hi
  have he := H_bound (p i) (q i)
  rw [hi] at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_abs]
  linarith only [he,sq_nonneg (r i ^ 3)]

theorem relative_identities (hν : ν^3 = n) (hv : ν ≠ 0) (hL : 0 < L)
    (htL : t*L = D) (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C)
    (hc : Coordinates ν A B C (L/3) p q)
    (hr : 0 < ρ) (he : R p q = ρ^2)
    (ha : A ≠ 0) (hb : B ≠ 0) (hc' : C ≠ 0) :
    (G n A B C - ν)/(t^2/B) = (1 + H p q/(3*ρ^2))/(X p q*Z p) ∧
    (G n A B C - ν)/(D^2/(9*B*C^2)) = (1 + H p q/(3*ρ^2))*X p q/Z p := by
  have hk : L/3 ≠ 0 := by positivity
  have hx : X p q ≠ 0 := hc.x.symm ▸ div_ne_zero hc' hk
  have hy : Y p q ≠ 0 := by rw [hc.y]; exact div_ne_zero (mul_ne_zero hv hb) hk
  have hz : Z p ≠ 0 := by rw [hc.z]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) ha) hk
  obtain ⟨_,_,h,hT,_⟩ := leading_terms hν hv hL htL hD hc he ha hb hc'
  rw [P,mul_comm] at h
  have hd := (div_eq_iff hv).mp (hc.first hk hν hD hv hb hc')
  rw [he] at hd
  rw [hT,hd]
  field_simp at h
  constructor
  · field_simp
    linear_combination h
  · field_simp
    linear_combination h


theorem correction_bound (hr : 0 < ρ) (hs : ρ ≤ 1/8) (he : R p q = ρ^2) :
    |(1 + H p q/(3*ρ^2))*X p q/Z p-1| ≤ 11*ρ := by
  obtain ⟨hx,hy,hz,_,hd,_,hh⟩ := SmallRows.circle_bounds hr hs he
  have hx₀ : 0 < X p q := by linarith
  have hz₀ : 0 < Z p := by linarith
  have hx' : X p q ≤ 3 := by linarith [(plane p q).1]
  have hw : 0 < 3*ρ^2*Z p := by positivity
  apply le_of_mul_le_mul_right _ hw
  rw [← abs_of_pos hw,← abs_mul,abs_of_pos hw,
    show ((1+H p q/(3*ρ^2))*X p q/Z p-1)*(3*ρ^2*Z p) =
      H p q * X p q + 3*ρ^2*(X p q-Z p) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hx₀,abs_of_pos (show 0 < 3*ρ^2 by positivity)]
  linarith only [mul_le_mul hh hx' hx₀.le (by positivity),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*ρ^2 by positivity),
    mul_le_mul_of_nonneg_left hz (show 0 ≤ 33*ρ^3 by positivity),pow_pos hr 3]

variable {m : ℤ}

def rel₁ (m : ℤ) (ν : ℝ) (x : Triple) : ℝ :=
  (Bridge.mean m (adj m x) - ν) / ((eval ν x)^2/(adj m x).b) - 1

def rel₂ (m : ℤ) (ν : ℝ) (x : Triple) : ℝ :=
  (Bridge.mean m (adj m x) - ν) /
    ((Descent.norm m x:ℝ)^2/(9*(adj m x).b*((adj m x).a:ℝ)^2)) - 1

theorem finite_relative {x : Triple} (hν : ν^3 = m) (hi : Irrational ν)
    (hx : x ≠ const 0) (hs : |eval ν x| ≤ 1/4) :
    |rel₁ m ν x| ≤ 13 * rad m ν x ∧ |rel₂ m ν x| ≤ 11 * rad m ν x := by
  obtain ⟨_,_,ha,hb,hc,hu,_⟩ := integer_estimates hν hi hx hs
  obtain ⟨hr,hsmall,hL,htL,_,hD,p,q,hc',he⟩ := coordinate_data hν hi hx
  have h8 : rad m ν x ≤ 1/8 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
    nlinarith
  refine ⟨hu,?_⟩
  unfold rel₂ Bridge.mean
  rw [(relative_identities hν hi.ne_zero hL htL hD hc' hr he ha hb hc).2]
  exact correction_bound hr h8 he

/-- Equation (3), including eventual validity of every denominator. -/
theorem equation_three {ι : Type*} {l : Filter ι} {x : ι → Triple}
    (hν : ν^3 = m) (hnc : ¬ ∃ k : ℤ, k^3 = m) (hx₀ : ∀ᶠ i in l, eval ν (x i) ≠ 0)
    (ht : Tendsto (fun i => eval ν (x i)) l (𝓝 0)) :
    Tendsto (fun i => rad m ν (x i)) l (𝓝 0) ∧
    (∀ᶠ i in l, (adj m (x i)).c ≠ 0 ∧ (adj m (x i)).b ≠ 0 ∧ (adj m (x i)).a ≠ 0) ∧
    (fun i => rel₁ m ν (x i)) =O[l] (fun i => rad m ν (x i)) ∧
    (fun i => rel₂ m ν (x i)) =O[l] (fun i => rad m ν (x i)) := by
  have hi := PaperOpening.irrational_root hν hnc
  have hx : ∀ᶠ i in l, x i ≠ const 0 :=
    hx₀.mono fun _ h e => h (by rw [e]; simp [eval,const])
  have hs : ∀ᶠ i in l, |eval ν (x i)| ≤ 1/4 :=
    ht.abs.eventually (ge_mem_nhds (by norm_num))
  refine ⟨?_,?_,IsBigO.of_bound 13 ?_,IsBigO.of_bound 11 ?_⟩
  · have hs' : Tendsto (fun i => |eval ν (x i)|^3) l (𝓝 0) := by
      simpa using ht.abs.pow 3
    have hs'' : Tendsto (fun i => (rad m ν (x i))^2) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs'
        (Eventually.of_forall fun _ => sq_nonneg _) (hx.mono fun _ h => (coordinate_data hν hi h).2.1)
    simpa only [Real.sqrt_sq_eq_abs,rad,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_zero,Function.comp_def] using hs''.sqrt
  · filter_upwards [hx,hs] with i h h'
    obtain ⟨_,_,ha,hb,hc,_⟩ := integer_estimates hν hi h h'
    exact_mod_cast And.intro ha (And.intro hb hc)
  · filter_upwards [hx,hs] with i h h'
    simpa only [Real.norm_eq_abs,abs_of_pos (coordinate_data hν hi h).1] using
      (finite_relative hν hi h h').1
  · filter_upwards [hx,hs] with i h h'
    simpa only [Real.norm_eq_abs,abs_of_pos (coordinate_data hν hi h).1] using
      (finite_relative hν hi h h').2


open Bridge Comparisons

theorem midpoint_test {α : ℝ} (hα : α^3 = 2) (u v : ℝ) :
    |u-α| < |v-α| ↔ (u-v)*((u+v)^3-16) < 0 := by
  have he : (2*α)^3 = 16 := by rw [mul_pow,hα]; norm_num
  have ho : Odd 3 := by decide
  rw [← he, ← sq_lt_sq, ← sub_neg (a := (u-α)^2) (b := (v-α)^2),
    show (u-α)^2-(v-α)^2 = (u-v)*(u+v-2*α) by ring]
  simp only [mul_neg_iff, sub_pos, sub_neg, ho.pow_lt_pow]

/-- Identify the two rational numbers in the midpoint test with the
two real estimates on exactly the same power. -/
theorem midpoint_estimates (j : ℕ) :
    ((estimates j).1 : ℝ) = marginal 2 (row 2 ⟨1,1,1⟩ j) ∧
    ((estimates j).2.1 : ℝ) = Bridge.averaged 2 (row 2 ⟨1,1,1⟩ j) := by
  dsimp only [estimates, marginal, mean, G, d₁, Bridge.averaged, lambda, Correction.L]
  push_cast
  constructor <;> ring

/-- The order on all nine manuscript rows persists through the thirteenth
power. The fourteenth is the first strict reversal. -/
theorem first_reversal {α : ℝ} (hα : α^3 = 2) :
    let x := row 2 ⟨1,1,1⟩
    (∀ j, 1 ≤ j → j ≤ 13 →
      |Bridge.averaged 2 (x j)-α| < |marginal 2 (x j)-α|) ∧
    |marginal 2 (x 14)-α| < |Bridge.averaged 2 (x 14)-α| := by
  dsimp only
  constructor
  · intro j hj hu
    rw [← (midpoint_estimates j).1,← (midpoint_estimates j).2,← wins_iff _ _ hα]
    apply of_decide_eq_true
    apply List.all_eq_true.mp comparison.1 (estimates j)
    exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hj]⟩
  · rw [← (midpoint_estimates 14).1,← (midpoint_estimates 14).2,← wins_iff _ _ hα]
    exact comparison.2.1

end
end Gauss.PaperMean
