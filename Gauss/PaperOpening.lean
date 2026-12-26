import Gauss.OrderBasis
import Gauss.Checks
import Gauss.Ending
import Gauss.Units
import Gauss.PowerTable

/-!
# The descent, the two worked examples and the table of means

The sign of the modulus is retained throughout. In the table of powers
we store the coefficients in increasing order, so the adjoint has entries
(C,B,A). The historical ordering of the quotients is B/A, C/B, nA/C.
-/

namespace Gauss.PaperOpening

open Descent

noncomputable section

section Descent

variable {n g ℓ s : ℤ} {ν : ℝ} {t u v q : Triple}

/-- At any prime divisor of ℓ the last coefficient of u is nonzero
modulo the prime. In fact the two displayed adjoint components suffice. -/
theorem prime_obstruction {p : ℤ} (hp : Prime p) (hℓ : p ∣ ℓ)
    (hu : adj n u = scale ℓ t) (hc : p ∣ u.c) : p ∣ u.a ∧ p ∣ u.b := by
  have ha := congrArg Triple.a hu
  have hb := congrArg Triple.c hu
  simp only [adj, scale] at ha hb
  constructor
  · apply hp.dvd_of_dvd_pow (n := 2)
    rw [sub_eq_iff_eq_add.mp ha]
    exact dvd_add (dvd_mul_of_dvd_left hℓ _) (dvd_mul_of_dvd_right hc _)
  · apply hp.dvd_of_dvd_pow (n := 2)
    rw [sub_eq_iff_eq_add.mp hb]
    exact dvd_add (dvd_mul_of_dvd_left hℓ _) (dvd_mul_of_dvd_right hc _)

/-- Equation (1), with the quotient in the order and the actual rational
norm quotient. The equality defining the congruence uses an integral w. -/
structure Reduction (ν : ℝ) (n : ℤ) (t u : Triple) (g ℓ s : ℤ) (v q : Triple) : Prop where
  input : Primitive t
  data : Pair n t u g ℓ
  modulus : (ℓ : ℚ) = (norm n t : ℚ) / (g : ℚ)^2
  inverse : s * u.c ≡ 1 [ZMOD ℓ]
  monic : v.c = 1
  congruent : ∃ w, v = plus (scale s u) (scale ℓ w)
  irrational : Irrational (eval ν v)
  half : |eval ν v| < |(ℓ : ℝ)| / 2
  product : mul n t v = scale ℓ q
  value : eval ν q = eval ν t * eval ν v / (ℓ : ℝ)
  integral : eval ν t * eval ν v / (ℓ : ℝ) ∈ Order ν
  contraction : |eval ν q| < |eval ν t| / 2
  norm_quotient : (norm n q : ℚ) = (g : ℚ)^2 * norm n v / (ℓ : ℚ)^2

theorem reduction_of_data (hν : ν ^ 3 = n) (hi : Irrational ν) (ht : Primitive t)
    (hp : Pair n t u g ℓ) {w : Triple} (hv : v = plus (scale s u) (scale ℓ w))
    (hc : v.c = 1) (hs : |eval ν v| < |(ℓ : ℝ)| / 2) (hq : mul n t v = scale ℓ q) :
    Reduction ν n t u g ℓ s v q := by
  have h₀ : eval ν t ≠ 0 := fun h => ht.nonzero (eval_kernel hν hi _ h)
  have he : eval ν q = eval ν t * eval ν v / (ℓ : ℝ) := by
    have hm := congrArg (eval ν) hq
    rw [eval_mul hν, eval_scale] at hm
    rw [hm, mul_div_cancel_left₀ _ (by exact_mod_cast hp.lne)]
  refine ⟨ht,hp,?_,?_,hc,⟨w,hv⟩,irrational_monic hν hi hc,hs,hq,he,
    he ▸ eval_mem ν q, contraction hν h₀ hp.lne hq hs,?_⟩
  · rw [hp.norm_t]
    push_cast
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 (by exact_mod_cast hp.gpos.ne'))).symm
  · rw [Int.modEq_iff_dvd, ← hc, hv]
    exact ⟨w.c, by simp [plus,scale]⟩
  · rw [eq_div_iff (pow_ne_zero 2 (by exact_mod_cast hp.lne)), mul_comm]
    exact_mod_cast quotient_norm hp hq

/-- After s and the middle coefficient y have been chosen, only the
constant coefficient needs changing. This works also for negative ℓ. -/
theorem choose_constant (hν : ν ^ 3 = n) (hi : Irrational ν) (ht : Primitive t)
    (hp : Pair n t u g ℓ) (hs : s * u.c ≡ 1 [ZMOD ℓ]) {y : ℤ}
    (hy : s * u.b ≡ y [ZMOD ℓ]) :
    ∃ (x : ℤ) (q : Triple), Reduction ν n t u g ℓ s ⟨x,y,1⟩ q := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hy
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp hs
  obtain ⟨k,hk⟩ := centre (eval ν ⟨s*u.a,y,1⟩) hp.lne
  let w : Triple := ⟨k,r,j⟩
  let v : Triple := ⟨s*u.a+ℓ*k,y,1⟩
  have hv : v = plus (scale s u) (scale ℓ w) := by
    ext <;> simp only [v,w,plus,scale] <;> omega
  have he : eval ν v = eval ν ⟨s*u.a,y,1⟩ + (ℓ : ℝ)*k := by
    simp only [v,eval]
    push_cast
    ring
  refine ⟨v.a, plus (const (s*g)) (mul n t w),
    reduction_of_data hν hi ht hp (v := v) hv rfl ?_ (by rw [hv, integral_quotient hp])⟩
  rw [← he] at hk
  apply lt_of_le_of_ne hk
  intro h
  have hd : |2 * eval ν v| = |(ℓ : ℝ)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rcases abs_eq_abs.mp hd with h' | h'
  · exact twice_ne_int hν hi (v := v) rfl ℓ h'
  · exact twice_ne_int hν hi (v := v) rfl (-ℓ) (by rwa [Int.cast_neg])

/-- The complete step at an arbitrary primitive element of a positive
noncube order. It includes the primitive part of the unscaled quotient. -/
theorem half_step (hn : 0 < n) (hnc : ¬ ∃ m : ℤ, m ^ 3 = n) (ht : Primitive t) :
    let ν := (n : ℝ) ^ (1/3 : ℝ)
    ∃ (g ℓ s : ℤ) (u v q y : Triple),
      Reduction ν n t u g ℓ s v q ∧ 2 * |v.b| ≤ |ℓ| ∧
      0 < content q ∧ q = scale (content q) y ∧
      Primitive y ∧ |eval ν y| < |eval ν t| / 2 := by
  have hv := cube_root hn
  have hi := irrational_root hv hnc
  obtain ⟨y,⟨⟨g,ℓ,s,d,u,w,v,q,hp,he,hc,hb,hs,hq,_,rfl,hd,hy⟩,hprim,hsmall⟩⟩ :=
    descent hv hi ht
  exact ⟨g,ℓ,s,u,v,q,y,reduction_of_data hv hi ht hp he hc hs hq,hb,hd,hy,hprim,hsmall⟩

theorem can_iterate (hν : ν ^ 3 = n) (hnc : ¬ ∃ m : ℤ, m ^ 3 = n) (ht : Primitive t) :
    ∃ T : ℕ → Triple, T 0 = t ∧ ∀ j, Primitive (T j) ∧ Step ν n (T j) (T (j+1)) := by
  have hi := irrational_root hν hnc
  have h : ∀ x : {x : Triple // Primitive x}, ∃ y : {y : Triple // Primitive y},
      Step ν n x y := by
    intro x
    obtain ⟨y,hy⟩ := descent hν hi x.property
    exact ⟨⟨y,hy.prim⟩,hy⟩
  choose f hf using h
  let T (j : ℕ) := f^[j] (⟨t,ht⟩ : {x : Triple // Primitive x})
  refine ⟨fun j => (T j).val,rfl,fun j => ⟨(T j).property,?_⟩⟩
  dsimp only [T]
  rw [Function.iterate_succ_apply']
  exact hf _

end Descent

section Examples

/-- Read the first five rows with the left triple increasing in degree
and the right triple decreasing. The first entry in every row is |N|. -/
theorem first_five_41 :
    (Ledger.rows.take 5).map (fun r => (r.M, r.t.a, r.t.b, r.t.c, r.v.c, r.v.b, r.v.a)) =
      [(14,3,-1,0,1,3,-19), (15,7,-2,0,1,-4,1), (2,5,2,-1,1,-1,-9),
       (49,39,-32,6,1,13,-27), (48,17,33,-11,1,-1,-8)] ∧
    (Ledger.rows.take 5).map (fun r => |norm 41 r.t|) = [14,15,2,49,48] ∧
    mul 41 ⟨3,-1,0⟩ ⟨-19,3,1⟩ = scale (-14) ⟨7,-2,0⟩ ∧
    mul 41 ⟨7,-2,0⟩ ⟨1,-4,1⟩ = scale (-15) ⟨5,2,-1⟩ ∧
    mul 41 ⟨5,2,-1⟩ ⟨-9,-1,1⟩ = scale 2 ⟨39,-32,6⟩ ∧
    mul 41 ⟨39,-32,6⟩ ⟨-27,13,1⟩ = scale 49 ⟨17,33,-11⟩ := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- The first multiplier at 41. The two short rational intervals
also give the initial four decimal places of the absolute values. -/
theorem first_41 {ν : ℝ} (hν : ν^3 = 41) :
    Reduction ν 41 ⟨3,-1,0⟩ ⟨9,3,1⟩ 1 (-14) 1 ⟨-19,3,1⟩ ⟨7,-2,0⟩ ∧
    norm 41 ⟨3,-1,0⟩ = -14 ∧ norm 41 ⟨7,-2,0⟩ = 15 ∧
    (3-ν) * (ν^2 + 3*ν - 19) = -14*(7-2*ν) ∧
    (4482/10000 < |3-ν| ∧ |3-ν| < 4483/10000) ∧
    (1035/10000 < |7-2*ν| ∧ |7-2*ν| < 1036/10000) := by
  obtain ⟨hl,hu⟩ := Gap.root_interval hν
  have h : ν^3 = ((41 : ℤ) : ℝ) := by exact_mod_cast hν
  refine ⟨?_,by decide,by decide,?_,?_,?_⟩
  · apply reduction_of_data h (FortyOne.irrational_root hν) _ _ (w := ⟨2,0,0⟩)
    all_goals first
      | rw [primitive_iff_content]; decide
      | constructor <;> first | rw [primitive_iff_content]; decide | decide
      | decide
      | norm_num [eval,abs_lt]; constructor <;> nlinarith
  · linear_combination -hν
  · rw [abs_of_neg (by linarith : 3-ν < 0)]
    constructor <;> linarith
  · rw [abs_of_pos (by linarith : 0 < 7-2*ν)]
    constructor <;> linarith

/-- The sign convention on the fourth row of the transcript gives +49
as the divisor. Equation (1) instead has ℓ = −49. The bound involves |ℓ|. -/
theorem fourth_41 {ν : ℝ} (hν : ν^3 = 41) :
    Pair 41 ⟨39,-32,6⟩ ⟨9393,2724,790⟩ 1 (-49) ∧
    mul 41 ⟨39,-32,6⟩ ⟨-27,13,1⟩ = scale 49 ⟨17,33,-11⟩ ∧
    (Ledger.rows[3]?).map Ledger.Entry.v = some ⟨-27,13,1⟩ ∧
    49/2 < ν^2 + 13*ν - 27 ∧ ν^2 + 13*ν - 27 < 49 := by
  obtain ⟨hl,hu⟩ := Gap.root_interval hν
  refine ⟨?_,by decide,by decide,?_,?_⟩
  · constructor <;> first | rw [primitive_iff_content]; decide | decide
  · nlinarith
  · nlinarith

theorem irrational_two {α : ℝ} (ha : α^3 = 2) : Irrational α := by
  refine irrational_root (n := 2) (by exact_mod_cast ha) ?_
  rintro ⟨k,hk⟩
  have ho : Odd 3 := by decide
  have hl : (1:ℤ) < k := ho.pow_lt_pow.mp (by rw [hk]; decide)
  have hu : k < (2:ℤ) := ho.pow_lt_pow.mp (by rw [hk]; decide)
  omega

/-- The adjoint of the reduced output is the positive unit, independent
of the change of sign from 1 − α to α − 1. -/
theorem first_two {α : ℝ} (ha : α^3 = 2) :
    Reduction α 2 ⟨0,1,0⟩ ⟨0,0,1⟩ 1 2 1 ⟨-2,0,1⟩ ⟨1,-1,0⟩ ∧
    α * (α^2 - 2) / 2 = 1 - α ∧
    adj 2 ⟨1,-1,0⟩ = ⟨1,1,1⟩ ∧ adj 2 ⟨-1,1,0⟩ = ⟨1,1,1⟩ ∧
    (α-1)⁻¹ = 1 + α + α^2 ∧
    mul 2 ⟨-1,1,0⟩ ⟨1,1,1⟩ = const 1 ∧ norm 2 ⟨-1,1,0⟩ = 1 := by
  obtain ⟨hl,hu⟩ := Gauss.Units.cube_bounds ha
  have h : α^3 = ((2 : ℤ) : ℝ) := by exact_mod_cast ha
  refine ⟨?_,?_,by decide,by decide,inv_eq_of_mul_eq_one_left (Gauss.Units.inverse ha),
    by decide,by decide⟩
  · apply reduction_of_data h (irrational_two ha) _ _ (w := ⟨-1,0,0⟩)
    all_goals first
      | rw [primitive_iff_content]; decide
      | constructor <;> first | rw [primitive_iff_content]; decide | decide
      | decide
      | norm_num [eval,abs_lt]; constructor <;> nlinarith [le_abs_self α]
  · linear_combination ha/2

end Examples

section Units

/-- Adjoint identities inside the order, with the algebraic norm. -/
theorem identities {n : ℤ} {ν : ℝ} (hν : ν ^ 3 = n) (hi : Irrational ν) (t : Triple) :
    element ν t * element ν (adj n t) = (Algebra.norm ℤ (element ν t) : Order ν) ∧
    element ν (adj n (adj n t)) = Algebra.norm ℤ (element ν t) • element ν t := by
  rw [order_norm hν hi, adj_adj]
  constructor
  · have hm : element ν t * element ν (adj n t) = element ν (const (norm n t)) := by
      rw [← mul_adj]
      exact Subtype.ext (eval_mul hν _ _).symm
    rw [hm]
    apply Subtype.ext
    simp [element,eval,const]
  · apply Subtype.ext
    simp [element,eval_scale,zsmul_eq_mul]

theorem unit_iff {n : ℤ} {ν : ℝ} (hν : ν ^ 3 = n) (hi : Irrational ν) (t : Triple) :
    IsUnit (element ν t) ↔ norm n t = 1 ∨ norm n t = -1 := by
  constructor
  · intro hu
    have h := hu.map (Algebra.norm ℤ)
    rwa [order_norm hν hi, Int.isUnit_iff] at h
  · intro hn
    have h := (identities hν hi t).1
    rw [order_norm hν hi] at h
    rcases hn with hp|hp
    · rw [hp, Int.cast_one] at h
      exact isUnit_of_mul_eq_one _ _ h
    · exact isUnit_of_mul_eq_one _ (-element ν (adj n t)) (by simp [mul_neg,h,hp])

/-- The order-theoretic version of the first unit at radicand 2. -/
theorem least_unit {α : ℝ} (ha : α^3 = 2) :
    IsUnit (element α ⟨-1,1,0⟩) ∧ IsUnit (element α ⟨1,1,1⟩) ∧
    1 < 1+α+α^2 ∧
    ∀ x : Order α, IsUnit x → 1 < (x : ℝ) → 1 + α + α^2 ≤ (x : ℝ) := by
  have ha' : α^3 = ((2 : ℤ) : ℝ) := by exact_mod_cast ha
  have hi := irrational_two ha
  refine ⟨(unit_iff ha' hi _).mpr (by decide), (unit_iff ha' hi _).mpr (by decide),
    (Gauss.Units.eps_bounds ha).1, ?_⟩
  intro x hx hgt
  obtain ⟨t,ht⟩ := (mem_order_iff ha').mp x.property
  have he : element α t = x := Subtype.ext ht
  rw [← he] at hx
  let p : Gauss.Units.Triple := (t.a,t.b,t.c)
  have he' : Gauss.Units.value α p = (x : ℝ) := ht
  have hgt' : 1 < Gauss.Units.value α p := he' ▸ hgt
  have hp : Gauss.Units.norm p = 1 := by
    have hn : Gauss.Units.norm p = norm 2 t := by norm_num [p, Gauss.Units.norm, Descent.norm]
    have hn' : 0 ≤ (Gauss.Units.norm p : ℝ) := by
      rw [← Gauss.Units.norm_factor ha]
      exact mul_nonneg (le_trans zero_le_one hgt'.le) (Gauss.Units.quad_nonneg _ _ _)
    have h' := (unit_iff ha' hi t).mp hx
    rw [← hn] at h'
    rcases h' with h|h
    · exact h
    · rw [h] at hn'; norm_num at hn'
  by_contra! hlt
  rw [← he'] at hlt
  have he₁ := Gauss.Units.reduced ha p hp hgt'.le hlt
  rw [he₁] at hgt'
  simp [Gauss.Units.value] at hgt'

end Units

section Powers

open Bridge

def lower (j : ℕ) := row 2 ⟨-1,1,0⟩ j
def upper (j : ℕ) := row 2 ⟨1,1,1⟩ j

theorem adj_mul (n : ℤ) (x y : Triple) :
    adj n (mul n x y) = mul n (adj n x) (adj n y) := by
  ext <;> simp only [adj, mul] <;> ring

/-- The paired powers, with no bound on the exponent j. -/
theorem powers {α : ℝ} (ha : α^3 = 2) (j : ℕ) :
    eval α (lower j) = (α-1)^j ∧ eval α (upper j) = (1+α+α^2)^j ∧
    norm 2 (lower j) = 1 ∧ norm 2 (upper j) = 1 ∧
    adj 2 (lower j) = upper j ∧ mul 2 (lower j) (upper j) = const 1 := by
  have h : α^3 = ((2 : ℤ) : ℝ) := by exact_mod_cast ha
  have hm : norm 2 (lower j) = 1 := row_norm (by decide : norm 2 ⟨-1,1,0⟩ = 1) j
  have hf : adj 2 (lower j) = upper j := by
    clear hm
    induction j with
    | zero => decide
    | succ j ih =>
      unfold lower upper at *
      rw [row_succ, row_succ, adj_mul, ih, show adj 2 ⟨-1,1,0⟩ = ⟨1,1,1⟩ by decide]
  refine ⟨?_,?_,hm,row_norm (by decide : norm 2 ⟨1,1,1⟩ = 1) j,hf,?_⟩
  · rw [lower, row_eval h]
    simp [eval, sub_eq_add_neg, add_comm]
  · rw [upper, row_eval h]
    simp [eval]
  · rw [← hf, mul_adj, hm]

theorem powers_positive {j : ℕ} (hj : 0 < j) :
    0 < (upper j).a ∧ 0 < (upper j).b ∧ 0 < (upper j).c := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    unfold upper at *
    rw [row_succ]
    simp only [mul]
    omega

set_option maxRecDepth 8000 in
/-- The arithmetic in the first nine lines of the power table agrees
with the two independent recursions. -/
theorem table_powers : Checks.table =
    (List.range 9).map (fun i => (lower (i+1), upper (i+1))) := by decide +kernel

/-- All ratios and means are defined in ℚ, before casting into ℝ. -/
def fractions (n : ℤ) (x : Triple) : ℚ × ℚ × ℚ :=
  (x.b / (x.c : ℚ), x.a / (x.b : ℚ), (n : ℚ) * x.c / x.a)

def arithmetic (n : ℤ) (x : Triple) : ℚ :=
  let f := fractions n x
  (f.1 + f.2.1 + f.2.2) / 3

def delta (D : ℤ) (x : Triple) : ℚ :=
  (D : ℚ)^2 / (9 * x.b * (x.a : ℚ)^2)

theorem product_ratios (n : ℤ) (x : Triple) (hx : x.c * x.b * x.a ≠ 0) :
    let f := fractions n x
    f.1 * f.2.1 * f.2.2 = n := by
  obtain ⟨⟨hc,hb⟩,ha⟩ := (show (x.c ≠ 0 ∧ x.b ≠ 0) ∧ x.a ≠ 0 by
    simpa only [ne_eq, mul_eq_zero, not_or] using hx)
  dsimp only [fractions]
  field_simp

theorem arithmetic_mean (n : ℤ) (x : Triple) :
    (arithmetic n x : ℝ) = mean n x ∧
    ((arithmetic n x - delta 1 x : ℚ) : ℝ) = marginal n x := by
  simp [arithmetic, fractions, delta, marginal, mean, Correction.G, d₁]

theorem actual_correction (n : ℤ) (x : Triple) :
    let y := adj n x
    ((arithmetic n y - delta (norm n x) y : ℚ) : ℝ) =
      mean n y - (norm n x : ℝ)^2 / (9 * y.b * (y.a : ℝ)^2) := by
  dsimp only
  rw [Rat.cast_sub, (arithmetic_mean n _).1]
  simp [delta]

/-- Every positive-index column consists of positive rational numbers.
Their geometric mean is the real cube root, and the arithmetic and
marginal expressions are computed on this very same coefficient triple. -/
theorem column {α : ℝ} (ha : α^3 = 2) {j : ℕ} (hj : 0 < j) :
    let y := adj 2 (lower j)
    let f := fractions 2 y
    0 < f.1 ∧ 0 < f.2.1 ∧ 0 < f.2.2 ∧
    f.1 * f.2.1 * f.2.2 = 2 ∧
    (((f.1 * f.2.1 * f.2.2 : ℚ) : ℝ) ^ (1/3 : ℝ)) = α ∧
    (arithmetic 2 y : ℝ) = mean 2 (upper j) ∧
    ((arithmetic 2 y - delta (norm 2 (lower j)) y : ℚ) : ℝ) = marginal 2 (upper j) := by
  obtain ⟨_,_,hn,_,he,_⟩ := powers ha j
  dsimp only
  rw [he, hn]
  obtain ⟨ha',hb,hc⟩ := powers_positive hj
  have hp := product_ratios 2 (upper j) (by positivity)
  dsimp only at hp
  rw [Int.cast_ofNat] at hp
  refine ⟨?_,?_,?_,hp,?_,arithmetic_mean 2 _⟩
  · dsimp [fractions]; positivity
  · dsimp [fractions]; positivity
  · dsimp [fractions]; positivity
  · rw [hp, Rat.cast_ofNat, ← ha]
    simpa using Real.pow_rpow_inv_natCast
      (show 0 ≤ α by linarith [(Gauss.Units.cube_bounds ha).1]) (by decide : 3 ≠ 0)

/-- Four exact columns, displaying the middle coefficient in both
the first and second fractions before cancellation. -/
theorem four_columns :
    lower 1 = ⟨-1,1,0⟩ ∧ upper 1 = ⟨1,1,1⟩ ∧
    lower 2 = ⟨1,-2,1⟩ ∧ upper 2 = ⟨5,4,3⟩ ∧
    lower 3 = ⟨1,3,-3⟩ ∧ upper 3 = ⟨19,15,12⟩ ∧
    lower 4 = ⟨-7,-2,6⟩ ∧ upper 4 = ⟨73,58,46⟩ ∧
    fractions 2 (upper 1) = (1,1,2) ∧
    fractions 2 (upper 2) = (4/3,5/4,6/5) ∧
    fractions 2 (upper 3) = (15/12,19/15,24/19) ∧
    fractions 2 (upper 4) = (58/46,73/58,2*46/73) ∧
    (58:ℚ)/46 = 29/23 := by decide +kernel

theorem four_means :
    arithmetic 2 (upper 1) = 4/3 ∧
    arithmetic 2 (upper 2) = 227/180 ∧
    arithmetic 2 (upper 3) = 4309/3420 ∧
    arithmetic 2 (upper 4) = 368081/292146 ∧
    delta 1 (upper 1) = 1/9 ∧ delta 1 (upper 2) = 1/900 ∧
    delta 1 (upper 3) = 1/48735 ∧ delta 1 (upper 4) = 1/2781738 ∧
    arithmetic 2 (upper 4) - delta 1 (upper 4) = 40304858/31989987 := by decide +kernel

theorem fourth_power {α : ℝ} (ha : α^3 = 2) :
    (1+α+α^2)^4 = 46*α^2 + 58*α + 73 := by
  rw [← (powers ha 4).2.1, show upper 4 = ⟨73,58,46⟩ by decide]
  norm_num [eval]
  ring

theorem fourth_errors {α : ℝ} (ha : α^3 = 2) :
    35926/10^11 < mean 2 (upper 4) - α ∧ mean 2 (upper 4) - α < 35927/10^11 ∧
    -2240/10^13 < marginal 2 (upper 4) - α ∧ marginal 2 (upper 4) - α < -2239/10^13 := by
  have ho : Odd 3 := by decide
  have hl : 125992104989487/10^14 < α := ho.pow_lt_pow.mp (by rw [ha]; norm_num)
  have hu : α < 125992104989488/10^14 := ho.pow_lt_pow.mp (by rw [ha]; norm_num)
  rw [show upper 4 = ⟨73,58,46⟩ by decide]
  norm_num [mean, marginal, Correction.G, d₁]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end Powers

/-- The interval specifying a decimal truncated, rather than rounded,
at d places. All comparisons take place in the rational numbers. -/
def prefixAt (d k : ℕ) (x : ℚ) : Prop := k ≤ 10^d*x ∧ 10^d*x < k+1

instance (d k : ℕ) (x : ℚ) : Decidable (prefixAt d k x) := by
  unfold prefixAt
  infer_instance

def columnDigits (j d u v w m : ℕ) : Prop :=
  let f := fractions 2 (upper j)
  prefixAt d u f.1 ∧ prefixAt d v f.2.1 ∧ prefixAt d w f.2.2 ∧
  prefixAt d m (arithmetic 2 (upper j))

instance (j d u v w m : ℕ) : Decidable (columnDigits j d u v w m) := by
  unfold columnDigits
  infer_instance

set_option maxHeartbeats 600000 in
/-- Each column tests the three quotients and their arithmetic mean.
The integers in this statement are a proposed reading of the leaf. -/
theorem decimal_columns :
    columnDigits 1 3 1000 1000 2000 1333 ∧
    columnDigits 2 4 13333 12500 12000 12611 ∧
    columnDigits 3 5 125000 126666 126315 125994 ∧
    columnDigits 4 8 126086956 125862068 126027397 125992140 := by decide +kernel

/-- The three short error figures below the first three columns are
compatible with rounding the exact arithmetic means minus α. -/
theorem mean_errors {α : ℝ} (ha : α^3 = 2) :
    |Bridge.mean 2 (upper 1) - α - 73/1000| < 1/2000 ∧
    |Bridge.mean 2 (upper 2) - α - 12/10000| < 1/20000 ∧
    |Bridge.mean 2 (upper 3) - α - 2/100000| < 1/200000 := by
  have ho : Odd 3 := by decide
  have hl : 1259921/10^6 < α := ho.pow_lt_pow.mp (by rw [ha]; norm_num)
  have hu : α < 1259922/10^6 := ho.pow_lt_pow.mp (by rw [ha]; norm_num)
  rw [← (arithmetic_mean 2 _).1, ← (arithmetic_mean 2 _).1, ← (arithmetic_mean 2 _).1,
    four_means.1, four_means.2.1, four_means.2.2.1]
  norm_num [abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

section Nontermination

open Bridge

private theorem scale_one (t : Triple) : scale 1 t = t := by simp [scale]

private theorem assoc (n : ℤ) (x y z : Triple) :
    mul n (mul n x y) z = mul n x (mul n y z) := by
  ext <;> simp only [mul] <;> ring

private theorem primitive_times {n : ℤ} {x y : Triple} (hx : Primitive x)
    (hy : norm n y = 1) : Primitive (mul n x y) := by
  obtain ⟨i,hi⟩ := hx
  let z := adj n y
  let j : Triple := ⟨i.a*z.a + i.b*z.b + i.c*z.c, n*i.a*z.c + i.b*z.a + i.c*z.b,
    n*i.a*z.b + n*i.b*z.c + i.c*z.a⟩
  have hd (t : Triple) : dot j t = dot i (mul n t z) := by
    simp only [j, dot, mul]
    ring
  refine ⟨j, ?_⟩
  rw [hd, assoc, show mul n y z = const 1 by rw [show z = _ from rfl, mul_adj, hy]]
  simpa [mul,const] using hi

/-- Multiplication by a norm-one element preserves the content of
every input, and multiplying the adjoint by the inverse does likewise. -/
theorem content_unit {n : ℤ} {y : Triple} (hy : norm n y = 1) (t : Triple) :
    content (mul n t y) = content t ∧
    content (adj n (mul n t y)) = content (adj n t) := by
  have hc {v : Triple} (hv : norm n v = 1) (x : Triple) :
      content (mul n x v) = content x := by
    by_cases h : x = const 0
    · simp [h, const, mul]
    obtain ⟨hg,u,hu,hp⟩ := normalise h
    have he : mul n x v = scale (content x) (mul n u v) := by
      conv_lhs => rw [hu]
      ext <;> simp only [scale,mul] <;> ring
    rw [he, Ending.content_scale_pos hg (primitive_times hp hv)]
  have ha : norm n (adj n y) = 1 := by
    have h := congrArg (norm n) (mul_adj n y)
    rw [norm_mul, hy, one_mul] at h
    simpa [Descent.norm,const] using h
  exact ⟨hc hy t, by rw [adj_mul]; exact hc ha _⟩

/-- At the radicand 3 the centered multiplier is itself a unit. -/
def multiplier : Triple := ⟨-2,0,1⟩

/-- The j-th power of the unit times ν². -/
def walk (j : ℕ) := mul 3 ⟨0,0,1⟩ (row 3 multiplier j)

theorem walk_succ (j : ℕ) : walk (j+1) = mul 3 (walk j) multiplier := by
  rw [walk, row_succ, ← assoc]
  rfl

theorem walk_data (j : ℕ) :
    Primitive (walk j) ∧ norm 3 (walk j) = 9 ∧ content (adj 3 (walk j)) = 3 := by
  have hy : norm 3 (row 3 multiplier j) = 1 :=
    row_norm (by decide : norm 3 multiplier = 1) j
  refine ⟨primitive_times (by rw [primitive_iff_content]; decide) hy,?_,?_⟩
  · rw [walk, norm_mul, hy]
    decide
  · rw [walk, (content_unit hy _).2]
    decide

theorem walk_value {ν : ℝ} (hν : ν^3 = 3) (j : ℕ) :
    eval ν (walk j) = ν^2 * (ν^2 - 2)^j := by
  have h : ν^3 = ((3 : ℤ) : ℝ) := by exact_mod_cast hν
  rw [walk, eval_mul h, row_eval h]
  norm_num [eval,multiplier]
  simp [sub_eq_add_neg, add_comm]

private theorem three_irrational {ν : ℝ} (hν : ν^3 = 3) : Irrational ν := by
  refine irrational_root (n := 3) (by exact_mod_cast hν) ?_
  rintro ⟨k,hk⟩
  have ho : Odd 3 := by decide
  have hl : (1:ℤ) < k := ho.pow_lt_pow.mp (by rw [hk]; decide)
  have hu : k < (2:ℤ) := ho.pow_lt_pow.mp (by rw [hk]; decide)
  omega

private theorem multiplier_bounds {ν : ℝ} (hν : ν^3 = 3) :
    0 < ν^2 - 2 ∧ ν^2 - 2 < 1/2 := by
  have ho : Odd 3 := by decide
  have hl : 10/7 < ν := ho.pow_lt_pow.mp (by rw [hν]; norm_num)
  have hu : ν < 3/2 := ho.pow_lt_pow.mp (by rw [hν]; norm_num)
  constructor <;> nlinarith

theorem walk_nonunit {ν : ℝ} (hν : ν^3 = 3) (j : ℕ) :
    ¬ IsUnit (element ν (walk j)) := by
  have h : ν^3 = ((3 : ℤ) : ℝ) := by exact_mod_cast hν
  intro hu
  have H := hu.map (Algebra.norm ℤ)
  rw [order_norm h (three_irrational hν), (walk_data j).2.1, Int.isUnit_iff] at H
  omega

/-- With the extra centering of the middle coefficient, even the
next primitive output is forced, and it has unchanged norm. -/
theorem forced_walk {ν : ℝ} (hν : ν^3 = 3) (j : ℕ) {y : Triple}
    (hs : Step ν 3 (walk j) y) : y = walk (j+1) := by
  obtain ⟨g,ℓ,s,d,u,w,v,q,hp,_,hc,hb,hm,he,_,hd,_,hq⟩ := hs.data
  have hg := hp.gcd_eq.trans (walk_data j).2.2
  have ht := hp.norm_t
  rw [(walk_data j).2.1,hg] at ht
  have hl : ℓ = 1 := by linarith
  rw [hl] at hb hm he
  have hv : v.b = 0 := by
    norm_num at hb
    apply abs_eq_zero.mp
    have := abs_nonneg v.b
    omega
  norm_num [eval, hv, hc, abs_lt] at hm
  obtain ⟨h₁,h₂⟩ := multiplier_bounds hν
  have ha : v.a = -2 := by
    have h₃ : (-3 : ℝ) < v.a := by linarith
    have h₄ : (v.a : ℝ) < -1 := by linarith
    have : (-3 : ℤ) < v.a := by exact_mod_cast h₃
    have : v.a < (-1 : ℤ) := by exact_mod_cast h₄
    omega
  have hq' : walk (j+1) = q := by
    rw [walk_succ, ← (show v = multiplier from Triple.ext ha hv hc), he, scale_one]
  rw [← hq', primitive_iff_content.mp (walk_data _).1] at hd
  rw [hd, scale_one, ← hq'] at hq
  exact hq.symm

/-- A nonterminating descent, even with both coordinates centered.
It starts at ν² and every step has norm 9, content of the adjoint 3
and signed modulus 1. -/
theorem no_unit {ν : ℝ} (hν : ν^3 = 3) :
    walk 0 = ⟨0,0,1⟩ ∧ ∀ j, Step ν 3 (walk j) (walk (j+1)) ∧
      norm 3 (walk j) = 9 ∧ ¬ IsUnit (element ν (walk j)) := by
  refine ⟨by decide, fun j => ⟨?_,(walk_data j).2.1,walk_nonunit hν j⟩⟩
  have h : ν^3 = ((3 : ℤ) : ℝ) := by exact_mod_cast hν
  obtain ⟨y,hy⟩ := descent h (three_irrational hν) (walk_data j).1
  rwa [forced_walk hν j hy] at hy

/-- All data for the counterexample at n = 3. Here s = 0 is an
inverse modulo 1, every congruence is automatic, and no content
is discarded from the output. -/
theorem counterexample {ν : ℝ} (hν : ν^3 = 3) :
    eval ν multiplier = ν^2 - 2 ∧ IsUnit (element ν multiplier) ∧
    norm 3 multiplier = 1 ∧ 0 < ν^2 - 2 ∧ ν^2 - 2 < 1/2 ∧
    ∀ j, eval ν (walk j) = ν^2 * (ν^2 - 2)^j ∧ Primitive (walk j) ∧
      norm 3 (walk j) = 9 ∧ content (adj 3 (walk j)) = 3 ∧
      ¬ IsUnit (element ν (walk j)) ∧
      ∃ u, Reduction ν 3 (walk j) u 3 1 0 multiplier (walk (j+1)) := by
  have h : ν^3 = ((3 : ℤ) : ℝ) := by exact_mod_cast hν
  have hi := three_irrational hν
  have he : eval ν multiplier = ν^2 - 2 := by norm_num [eval,multiplier]; ring
  obtain ⟨hl,hu⟩ := multiplier_bounds hν
  refine ⟨he,(unit_iff h hi _).mpr (by decide),by decide,hl,hu,fun j => ?_⟩
  obtain ⟨ht,hn,hg⟩ := walk_data j
  obtain ⟨u,g,ℓ,hp⟩ := adjoint_pair ht (show norm 3 (walk j) ≠ 0 by omega)
  have eg := hp.gcd_eq.trans hg
  have st := hp.norm_t
  rw [hn,eg] at st
  have el : ℓ = 1 := by linarith
  subst g ℓ
  refine ⟨walk_value hν j,ht,hn,hg,walk_nonunit hν j,u,
    reduction_of_data h hi ht hp (w := multiplier) ?_ rfl ?_ ?_⟩
  · simp [scale,plus]
  · simpa only [he, abs_of_pos hl, Int.cast_one, abs_one] using hu
  · rw [walk_succ, scale_one]

end Nontermination

end
end Gauss.PaperOpening
