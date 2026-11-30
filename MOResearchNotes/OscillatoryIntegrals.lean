import Mathlib

/-! # Two positive oscillatory integrals

The polynomial inverse of `q ↦ q + q''/π²` gives a finite real primitive.
The endpoint functional is positive on products over distinct half-grid roots.
-/
noncomputable section
namespace MOResearchNotes.OscillatoryIntegrals
open Polynomial Finset Real MeasureTheory
open scoped Polynomial Interval

private abbrev c : ℝ := 1 / Real.pi^2

private def osc : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  LinearMap.id + c • (derivative ∘ₗ derivative)

private lemma osc_eval (p : ℝ[X]) : osc p = p + c • p.derivative.derivative := rfl

private lemma osc_bijective : Function.Bijective osc := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    rw [osc_eval] at hp
    by_cases h : p.natDegree = 0
    · simpa [derivative_of_natDegree_zero h] using hp
    · have hsmall := (natDegree_derivative_le p.derivative).trans
          (Nat.sub_le _ _)
      have hd := natDegree_derivative_lt h
      have heq : p = (-c) • p.derivative.derivative := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hp
      have hnd := natDegree_smul_le (-c) p.derivative.derivative
      rw [←heq] at hnd
      omega
  · suffices ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree ≤ n → ∃ q, osc q = p by
      exact fun p => this _ p le_rfl
    intro n
    induction n with
    | zero =>
      intro p hp
      exact ⟨p, by simp [osc_eval, derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hp)]⟩
    | succ n ih =>
      intro p hp
      have h1 := natDegree_derivative_le p
      have h2 := natDegree_derivative_le p.derivative
      obtain ⟨q,hq⟩ := ih p.derivative.derivative (by omega)
      exact ⟨p - c • q, by rw [map_sub,map_smul,hq,osc_eval]; abel⟩

private def inverseOp := (LinearEquiv.ofBijective osc osc_bijective).symm

private lemma osc_inverse (p : ℝ[X]) : osc (inverseOp p) = p :=
  (LinearEquiv.ofBijective osc osc_bijective).apply_symm_apply p

/-- The upper endpoint contribution to a cosine integral at the origin. -/
def endpoint : ℝ[X] →ₗ[ℝ] ℝ :=
  c • ((Polynomial.leval 0) ∘ₗ derivative ∘ₗ inverseOp.toLinearMap)

private lemma endpoint_apply (p : ℝ[X]) :
    endpoint p = c * (inverseOp p).derivative.eval 0 := rfl

private def primitive (q : ℝ[X]) (x : ℝ) : ℝ :=
  q.eval x * (Real.sin (Real.pi*x) / Real.pi) +
  q.derivative.eval x * (c * Real.cos (Real.pi*x))

private lemma primitive_deriv (q : ℝ[X]) (x : ℝ) :
    HasDerivAt (primitive q) ((osc q).eval x * Real.cos (Real.pi*x)) x := by
  have hp := q.hasDerivAt x
  have hd := q.derivative.hasDerivAt x
  have hpx := (hasDerivAt_id x).const_mul Real.pi
  have hsin := (Real.hasDerivAt_sin _).comp x hpx
  have hcos := (Real.hasDerivAt_cos _).comp x hpx
  convert (hp.mul (hsin.div_const Real.pi)).add (hd.mul (hcos.const_mul c)) using 1
  simp [osc_eval, eval_smul, smul_eq_mul, c]
  field_simp [Real.pi_ne_zero]
  ring

theorem cosine_primitive (p : ℝ[X]) (a b : ℝ) :
    (∫ x in a..b, p.eval x * Real.cos (Real.pi*x)) =
      primitive (inverseOp p) b - primitive (inverseOp p) a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    simpa [osc_inverse] using primitive_deriv (inverseOp p) x
  · exact (p.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

private def reflect (a : ℝ) (p : ℝ[X]) := p.comp (C a - X)

private lemma deriv_reflect (a : ℝ) (p : ℝ[X]) :
    (reflect a p).derivative = -reflect a p.derivative := by
  simp [reflect, derivative_comp]

private lemma osc_reflect (a : ℝ) (p : ℝ[X]) : osc (reflect a p) = reflect a (osc p) := by
  simp [osc_eval, reflect, smul_eq_C_mul, derivative_comp]

private lemma symmetry_inverse {a r : ℝ} {p : ℝ[X]} (hr : reflect a p = r • p) :
    reflect a (inverseOp p) = r • inverseOp p := by
  apply osc_bijective.injective
  simp [osc_reflect,osc_inverse,hr]

private lemma reflect_derivative_value {a r : ℝ} {q : ℝ[X]} (h : reflect a q = r • q) (x : ℝ) :
    q.derivative.eval (a-x) = -r * q.derivative.eval x := by
  have hh := congrArg (fun p : ℝ[X] => p.derivative.eval x) h
  simp [reflect, derivative_comp, eval_comp, smul_eq_mul] at hh
  linarith


private def factor (i : ℕ) : ℝ[X] := X + C ((i:ℝ) + 1/2)

/-- A finite collection of distinct negative half-integer roots. -/
def gridPoly (s : Finset ℕ) : ℝ[X] := ∏ i ∈ s, factor i

private abbrev base (d : ℕ) := gridPoly (range d)

private lemma base_step (a d : ℕ) :
    factor a * base d = base (d+1) + ((a:ℝ)-d) • base d := by
  simp only [base,gridPoly,prod_range_succ, factor, smul_eq_C_mul, map_sub, map_add]
  ring

/-- The consecutive roots minimize every functional nonnegative on the
lower-degree consecutive products. -/
theorem consecutive_minimizes (s : Finset ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (h : ∀ j < s.card, 0 ≤ L (base j)) : L (base s.card) ≤ L (gridPoly s) := by
  induction s using Finset.induction_on_max generalizing L with
  | h0 => simp [base,gridPoly]
  | step a s ha ih =>
    have hmem : a ∉ s := fun ha' => (Nat.lt_irrefl a) (ha _ ha')
    have hcard : s.card ≤ a := by
      simpa using Finset.card_le_card (show s ⊆ range a from fun j hj => mem_range.mpr (ha j hj))
    rw [card_insert_of_notMem hmem] at h ⊢
    let T : ℝ[X] →ₗ[ℝ] ℝ := L.comp (Algebra.lmul ℝ ℝ[X] (factor a))
    have evalT (j : ℕ) : T (base j) = L (base (j+1)) + ((a:ℝ)-j) * L (base j) := by
      change L (factor a * base j) = _
      rw [base_step,map_add,map_smul,smul_eq_mul]
    have hT (j : ℕ) (hj : j < s.card) : 0 ≤ T (base j) := by
      rw [evalT]
      exact add_nonneg (h _ (by omega)) (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
        (show j ≤ a by omega))) (h _ (by omega)))
    have hh := ih T hT
    change T (base s.card) ≤ L (factor a * gridPoly s) at hh
    rw [evalT] at hh
    have split : gridPoly (insert a s) = factor a * gridPoly s := by simp [gridPoly,hmem]
    rw [split]
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hcard))
      (h _ (by omega)))).trans hh

private lemma grid_eval (s : Finset ℕ) (x : ℝ) :
    (gridPoly s).eval x = ∏ j ∈ s, (x + (j:ℝ) + 1/2) := by
  simp [gridPoly, factor, eval_prod, add_assoc]

private lemma grid_pos (s : Finset ℕ) {x : ℝ} (hx : -(1/2) < x) :
    0 < (gridPoly s).eval x := by
  rw [grid_eval]
  apply prod_pos
  intro i _
  have hi : (0:ℝ) ≤ i := by positivity
  linarith

private lemma reflected_base (d : ℕ) :
    reflect (-(d:ℝ)) (base d) = ((-1:ℝ)^d) • base d := by
  apply Polynomial.funext
  intro x
  simp only [reflect, eval_comp, eval_sub, eval_C, eval_X,eval_smul,smul_eq_mul]
  rw [grid_eval,grid_eval]
  calc (∏ j ∈ range d, (-(d:ℝ) - x + j + 1/2)) =
        ∏ j ∈ range d, (-1:ℝ) * (x + (d - 1 - j : ℕ) + 1/2) := by
          apply prod_congr rfl
          intro j hj
          have hd : 1 ≤ d := by have := mem_range.mp hj; omega
          have hj' : j ≤ d - 1 := by have := mem_range.mp hj; omega
          push_cast [Nat.cast_sub hj', Nat.cast_sub hd]
          ring
       _ = _ := by rw [prod_mul_distrib,prod_range_reflect (fun j : ℕ => x + (j:ℝ) + 1/2) d]; simp

private lemma base_eval_succ (d : ℕ) (x : ℝ) :
    (base (d+1)).eval x = (x+1/2) * (base d).eval (x+1) := by
  rw [grid_eval,grid_eval,prod_range_succ']
  simp [add_assoc,add_comm,add_left_comm,mul_comm]

private lemma base_cos_nonneg (d : ℕ) (x : ℝ) (hx : -(d:ℝ) ≤ x) (hz : x ≤ 0) :
    0 ≤ (base d).eval x * Real.cos (Real.pi*x) := by
  induction d generalizing x with
  | zero =>
    have : x = 0 := by norm_num at hx; linarith
    simp [this,base,gridPoly]
  | succ d ih =>
    rw [base_eval_succ]
    have hpi := Real.pi_pos
    by_cases h : -1 ≤ x
    · have hp := grid_pos (range d) (x := x+1) (by linarith)
      rw [mul_right_comm]
      apply mul_nonneg _ hp.le
      by_cases hh : -(1/2) ≤ x
      · exact mul_nonneg (by linarith) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
          (by nlinarith [mul_le_mul_of_nonneg_left hh hpi.le])
          (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hpi.le hz]))
      · rw [← Real.cos_neg]
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        exact Real.cos_nonpos_of_pi_div_two_le_of_le
          (by nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge hh) hpi])
          (by nlinarith [mul_le_mul_of_nonneg_left h hpi.le])
    · have hh := ih (x+1) (by push_cast at hx; linarith) (by linarith)
      rw [mul_add,mul_one,Real.cos_add_pi] at hh
      nlinarith [mul_nonneg (show 0 ≤ -(x+1/2) by linarith) hh]

private lemma base_cos_integral_pos {d : ℕ} (hd : 0 < d) :
    0 < ∫ x in -(d:ℝ)..0, (base d).eval x * Real.cos (Real.pi*x) := by
  let f (x : ℝ) := (base d).eval x * Real.cos (Real.pi*x)
  have hc : Continuous f := (base d).continuous.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hleft : 0 ≤ ∫ x in -(d:ℝ).. -(1/4:ℝ), f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx =>
      base_cos_nonneg _ _ hx.1 (by linarith [hx.2])
  have hright : 0 < ∫ x in -(1/4:ℝ)..0, f x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    · intro x hx
      apply mul_pos (grid_pos _ (by linarith [hx.1]))
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_lt_mul_of_pos_left hx.1 Real.pi_pos,
        Real.pi_pos], by nlinarith [mul_neg_of_pos_of_neg Real.pi_pos hx.2,Real.pi_pos]⟩
    · norm_num
  change 0 < ∫ x in -(d:ℝ)..0, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-(d:ℝ)) (-(1/4:ℝ))) (hc.intervalIntegrable _ 0)]
  linarith


private lemma primitive_reflected {m : ℕ} {p : ℝ[X]}
    (h : reflect (-(m:ℝ)) p = ((-1:ℝ)^m) • p) (x : ℝ) :
    primitive (inverseOp p) (-(m:ℝ)-x) = -primitive (inverseOp p) x := by
  let q := inverseOp p
  have hq : reflect (-(m:ℝ)) q = ((-1:ℝ)^m) • q := symmetry_inverse h
  have he := congrArg (fun t : ℝ[X] => t.eval x) hq
  simp [reflect,eval_comp,smul_eq_mul] at he
  have hd := reflect_derivative_value hq x
  have hm : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [←mul_pow]; norm_num
  have ha : Real.pi * (-(m:ℝ)-x) = -(Real.pi*x + m*Real.pi) := by ring
  change primitive q _ = -primitive q x
  unfold primitive
  rw [ha,Real.sin_neg,Real.cos_neg,Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi,he,hd]
  linear_combination (-(q.eval x * Real.sin (Real.pi*x)/Real.pi +
      q.derivative.eval x * (c*Real.cos (Real.pi*x)))) * hm

private lemma primitive_zero (p : ℝ[X]) : primitive (inverseOp p) 0 = endpoint p := by
  simp [primitive,endpoint_apply,mul_comm]

private lemma endpoint_double {m : ℕ} {p : ℝ[X]}
    (h : reflect (-(m:ℝ)) p = ((-1:ℝ)^m) • p) :
    (∫ x in -(m:ℝ)..0, p.eval x * Real.cos (Real.pi*x)) = 2 * endpoint p := by
  have hh := primitive_reflected h 0
  rw [sub_zero,primitive_zero] at hh
  rw [cosine_primitive,primitive_zero,hh]
  ring

private lemma base_positive {d : ℕ} (h : 0 < d) : 0 < endpoint (base d) := by
  have hh := base_cos_integral_pos h
  rw [endpoint_double (reflected_base d)] at hh
  linarith

private lemma base_nonnegative (d : ℕ) : 0 ≤ endpoint (base d) := by
  cases d with
  | zero =>
    have hz := endpoint_double (reflected_base 0)
    simp at hz
    linarith
  | succ d => exact (base_positive (Nat.zero_lt_succ d)).le

/-- The endpoint sum is strictly positive on every nonconstant monic polynomial
whose roots are distinct negative half-integers. -/
theorem endpoint_positive (s : Finset ℕ) (hs : s.Nonempty) : 0 < endpoint (gridPoly s) :=
  (base_positive (card_pos.mpr hs)).trans_le
    (consecutive_minimizes s endpoint (fun j _ => base_nonnegative j))

private lemma grid_symmetric (m : ℕ) (s : Finset ℕ)
    (bound : ∀ i ∈ s, i < m) (mate : ∀ i ∈ s, m-1-i ∈ s) :
    reflect (-(m:ℝ)) (gridPoly s) = ((-1:ℝ)^s.card) • gridPoly s := by
  apply Polynomial.funext
  intro x
  simp only [reflect,eval_comp,eval_sub,eval_C,eval_X,eval_smul,smul_eq_mul]
  rw [grid_eval,grid_eval]
  have rev (i : ℕ) (hi : i ∈ s) : m-1-(m-1-i) = i := by have := bound i hi; omega
  calc (∏ i ∈ s, (-(m:ℝ)-x+i+1/2)) =
        ∏ i ∈ s, (-1:ℝ) * (x + (m-1-i : ℕ) + 1/2) := by
          apply prod_congr rfl
          intro i hi
          have hb := bound i hi
          push_cast [Nat.cast_sub (show i ≤ m-1 by omega),Nat.cast_sub (show 1 ≤ m by omega)]
          ring
       _ = _ := by
          rw [prod_mul_distrib]
          simp only [prod_const]
          congr 1
          exact prod_nbij' (fun i => m-1-i) (fun i => m-1-i) mate mate rev rev (fun _ _ => rfl)

/-- Positivity over both complete lobes and the final fraction of a lobe.
The indices describe roots at -(i+1/2), symmetric about -m/2. -/
theorem symmetric_grid_integral (m : ℕ) (s : Finset ℕ) (hs : s.Nonempty)
    (bound : ∀ i ∈ s, i < m) (mate : ∀ i ∈ s, m-1-i ∈ s)
    (parity : (-1:ℝ)^s.card = (-1:ℝ)^m) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) :
    0 < ∫ x in (-(m:ℝ)-b)..b, (gridPoly s).eval x * Real.cos (Real.pi*x) := by
  have h := grid_symmetric m s bound mate
  rw [parity] at h
  have hpos := endpoint_positive s hs
  have htail : 0 ≤ ∫ x in 0..b, (gridPoly s).eval x * Real.cos (Real.pi*x) := by
    apply intervalIntegral.integral_nonneg hb
    intro x hx
    apply mul_nonneg (grid_pos _ (by linarith [hx.1])).le
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith [mul_nonneg Real.pi_pos.le hx.1,Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_left (hx.2.trans hb') Real.pi_pos.le]
  rw [cosine_primitive,primitive_zero] at htail
  rw [cosine_primitive,primitive_reflected h]
  linarith


private def pairs (m n : ℕ) := range n ∪ (range n).image (fun i => m-1-i)
private def oddIndices (N n : ℕ) := insert N (pairs (2*N+1) n)

private lemma pairs_mem {m n i : ℕ} :
    i ∈ pairs m n ↔ i < n ∨ ∃ j < n, m-1-j = i := by
  simp [pairs]

private lemma pair_bound {m n : ℕ} (h : 2*n ≤ m) : ∀ i ∈ pairs m n, i < m := by
  intro i hi
  rcases pairs_mem.mp hi with h' | ⟨j,hj,rfl⟩ <;> omega

private lemma pair_mate {m n : ℕ} (_h : 2*n ≤ m) : ∀ i ∈ pairs m n, m-1-i ∈ pairs m n := by
  intro i hi
  apply pairs_mem.mpr
  rcases pairs_mem.mp hi with h' | ⟨j,hj,rfl⟩
  · exact Or.inr ⟨i,h',rfl⟩
  · left; omega

private lemma pair_inj {m n : ℕ} (h : 2*n ≤ m) :
    Set.InjOn (fun i => m-1-i) (range n : Set ℕ) := by
  intro i hi j hj hh
  simp only [mem_coe,mem_range] at hi hj
  change m-1-i = m-1-j at hh
  omega

private lemma pair_disjoint {m n : ℕ} (h : 2*n ≤ m) :
    Disjoint (range n) ((range n).image (fun i => m-1-i)) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
  simp only [mem_range] at hj hi
  omega

private lemma pair_card {m n : ℕ} (h : 2*n ≤ m) : (pairs m n).card = 2*n := by
  rw [pairs,card_union_of_disjoint (pair_disjoint h), card_image_of_injOn (pair_inj h),card_range]
  omega

private lemma center_not_pair {N n : ℕ} (h : n ≤ N) : N ∉ pairs (2*N+1) n := by
  intro H
  rcases pairs_mem.mp H with H|⟨j,hj,H⟩ <;> omega

private lemma pair_parity (N n : ℕ) : (-1:ℝ)^(2*n) = (-1:ℝ)^(2*N) := by
  simp [pow_mul]

/-- Product of paired linear factors, written in the coordinate centered at zero. -/
private lemma pair_eval {m n : ℕ} (h : 2*n ≤ m) (y : ℝ) :
    (gridPoly (pairs m n)).eval (y-m/2) =
    ∏ j ∈ range n, (y^2 - ((m:ℝ)/2 - 1/2 - j)^2) := by
  rw [grid_eval,pairs,prod_union (pair_disjoint h),prod_image (pair_inj h),←prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have hh := mem_range.mp hj
  push_cast [Nat.cast_sub (show j ≤ m-1 by omega),Nat.cast_sub (show 1 ≤ m by omega)]
  ring

private lemma odd_eval {N n : ℕ} (h : n ≤ N) (y : ℝ) :
    (gridPoly (oddIndices N n)).eval (y-((N:ℝ)+1/2)) =
    y * ∏ j ∈ range n, (y^2 - ((N:ℝ) - j)^2) := by
  have he := pair_eval (m := 2*N+1) (by omega : 2*n ≤ 2*N+1) y
  push_cast at he
  rw [show (2*(N:ℝ)+1)/2 = (N:ℝ)+1/2 by ring] at he
  rw [show (N:ℝ)+1/2-1/2 = N by ring] at he
  simp only [oddIndices,gridPoly,prod_insert (center_not_pair h),eval_mul]
  change ((factor N).eval _) * ((gridPoly (pairs (2*N+1) n)).eval _) = _
  rw [he]
  simp [factor]

private lemma even_eval {N n : ℕ} (h : n ≤ N) (y : ℝ) :
    (gridPoly (pairs (2*N) n)).eval (y-N) =
    ∏ j ∈ range n, (y^2 - ((N:ℝ)-1/2-j)^2) := by
  have hh := pair_eval (m := 2*N) (by omega : 2*n ≤ 2*N) y
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hh

private lemma rescale_product (n : ℕ) (X b t : ℝ) (hX : X ≠ 0) :
    (∏ j ∈ range n, ((X*t)^2-(b-j)^2)) =
      (X^2)^n * ∏ j ∈ range n, (t^2-((b-j)/X)^2) := by
  rw [←show ∏ _j ∈ range n, X^2 = (X^2)^n by simp,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  field_simp

private lemma transfer {X a K : ℝ} {g f : ℝ → ℝ} (hX : 0 < X) (hK : 0 < K)
    (h : 0 < ∫ x in (-X-a)..(X-a), f x) (eq : ∀ t, f (X*t-a) = K*g t) :
    0 < ∫ t in (-1:ℝ)..1, g t := by
  have hi := intervalIntegral.integral_comp_mul_sub (a := (-1:ℝ)) (b := 1) f hX.ne' a
  simp only [mul_neg,mul_one,smul_eq_mul] at hi
  simp_rw [eq] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  exact pos_of_mul_pos_right (hi.symm ▸ mul_pos (inv_pos.mpr hX) h) hK.le

/-- The cosine conjecture under the equivalent frequency condition
N < X < N+1/2, where the original frequency is πX. -/
theorem cosine_conjecture (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) {X : ℝ}
    (hlo : (N:ℝ) ≤ X) (hhi : X ≤ N+1/2) :
    0 < (-1:ℝ)^N * ∫ t in (-1:ℝ)..1,
      (∏ j ∈ range n, (t^2 - (((N:ℝ)-1/2-j)/X)^2)) * Real.cos (Real.pi*X*t) := by
  let s := pairs (2*N) n
  have hm : 2*n ≤ 2*N := by omega
  have hX : 0 < X := lt_of_lt_of_le (by exact_mod_cast (show 0<N by omega)) hlo
  have hset : s.Nonempty := ⟨0,pairs_mem.mpr (Or.inl hn)⟩
  have hpar : (-1:ℝ)^s.card = (-1:ℝ)^(2*N) := by rw [show s.card = 2*n from pair_card hm]; exact pair_parity _ _
  have hi := symmetric_grid_integral (2*N) s hset (pair_bound hm) (pair_mate hm) hpar
    (b := X-N) (by linarith) (by linarith)
  push_cast at hi
  rw [show -(2*(N:ℝ)) - (X-N) = -X-N by ring] at hi
  rw [← intervalIntegral.integral_const_mul]
  apply transfer (a := (N:ℝ)) hX (pow_pos (sq_pos_of_pos hX) n) hi
  intro t
  change (gridPoly (pairs (2*N) n)).eval (X*t-N) * _ = _
  rw [even_eval hnN,rescale_product _ _ _ _ hX.ne']
  rw [show Real.pi*(X*t-N) = Real.pi*X*t-N*Real.pi by ring,Real.cos_sub_nat_mul_pi]
  ring

/-- The sine conjecture under the equivalent frequency condition
N+1/2 < X < N+1, in its original unit-interval coordinates. -/
theorem sine_conjecture (N n : ℕ) (hnN : n ≤ N) {X : ℝ}
    (hlo : (N:ℝ)+1/2 ≤ X) (hhi : X ≤ N+1) :
    0 < (-1:ℝ)^N * ∫ t in (-1:ℝ)..1,
      t * (∏ j ∈ range n, (t^2 - (((N:ℝ)-j)/X)^2)) * Real.sin (Real.pi*X*t) := by
  let s := oddIndices N n
  have hm : 2*n ≤ 2*N+1 := by omega
  have hX : 0 < X := by
    have : (0:ℝ) ≤ N := by positivity
    linarith
  have hset : s.Nonempty := insert_nonempty _ _
  have bound : ∀ i ∈ s, i < 2*N+1 := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hs
    · omega
    · exact pair_bound hm _ hs
  have mate : ∀ i ∈ s, 2*N+1-1-i ∈ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hs
    · exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (pair_mate hm _ hs))
  have card : s.card = 2*n+1 := by
    change (insert N (pairs (2*N+1) n)).card = _
    rw [card_insert_of_notMem (center_not_pair hnN),pair_card hm]
  have hpar : (-1:ℝ)^s.card = (-1:ℝ)^(2*N+1) := by rw [card,pow_succ,pow_succ,pair_parity N n]
  have hi := symmetric_grid_integral (2*N+1) s hset bound mate hpar
    (b := X-((N:ℝ)+1/2)) (by linarith) (by linarith)
  push_cast at hi
  rw [show -(2*(N:ℝ)+1) - (X-(N+1/2)) = -X-(N+1/2) by ring] at hi
  rw [← intervalIntegral.integral_const_mul]
  apply transfer (a := (N:ℝ)+1/2) hX (mul_pos hX (pow_pos (sq_pos_of_pos hX) n)) hi
  intro t
  change (gridPoly (oddIndices N n)).eval (X*t-((N:ℝ)+1/2)) * _ = _
  rw [odd_eval hnN,rescale_product _ _ _ _ hX.ne']
  rw [show Real.pi*(X*t-((N:ℝ)+1/2)) = (Real.pi*X*t-Real.pi/2)-N*Real.pi by ring,
      Real.cos_sub_nat_mul_pi,Real.cos_sub_pi_div_two]
  ring


/-- The two sign conjectures in the original frequency variable. In each
product the index j starts at zero, so that the first sine root is Nπ/ξ
and the first cosine root is (N−1/2)π/ξ. -/
theorem oscillatory_integrals (ξ : ℝ) (hξ : 0 < ξ) (n : ℕ) (hn : 0 < n)
    (hnN : n ≤ ⌊ξ / Real.pi⌋₊) :
    let N := ⌊ξ / Real.pi⌋₊
    (Real.sin (2*ξ) < 0 → 0 < Real.sign (Real.sin ξ) * ∫ t in (-1:ℝ)..1,
      t * (∏ j ∈ range n, (t^2 - (((N:ℝ)-j)*Real.pi/ξ)^2)) * Real.sin (ξ*t)) ∧
    (0 < Real.sin (2*ξ) → 0 < Real.sign (Real.sin ξ) * ∫ t in (-1:ℝ)..1,
      (∏ j ∈ range n, (t^2 - (((N:ℝ)-1/2-j)*Real.pi/ξ)^2)) * Real.cos (ξ*t)) := by
  let scale := ξ / Real.pi
  let N := ⌊scale⌋₊
  let r := scale-(N:ℝ)
  have hX : 0 < scale := div_pos hξ Real.pi_pos
  have hf : (N:ℝ) ≤ scale := Nat.floor_le hX.le
  have hf' : scale < N+1 := Nat.lt_floor_add_one _
  have hr : 0 ≤ r := sub_nonneg.mpr hf
  have hr' : r < 1 := by dsimp [r]; linarith
  have hπ : Real.pi*scale = ξ := by dsimp [scale]; field_simp
  have hp : Real.pi*r + N*Real.pi = ξ := by dsimp [r]; linarith only [hπ]
  have hs : Real.sin ξ = (-1:ℝ)^N * Real.sin (Real.pi*r) := by
    conv_lhs => rw [←hp,Real.sin_add_nat_mul_pi]
  have hs2 : Real.sin (2*ξ) = Real.sin (2*Real.pi*r) := by
    rw [show 2*ξ = (2*Real.pi*r) + N*(2*Real.pi) by linarith only [hp],
      Real.sin_add_nat_mul_two_pi]
  have sgn (hne : Real.sin (2*ξ) ≠ 0) : Real.sign (Real.sin ξ) = (-1:ℝ)^N := by
    have hrpos : 0 < r := by
      apply lt_of_le_of_ne hr
      intro hr0
      apply hne
      rw [hs2,←hr0,mul_zero,Real.sin_zero]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hrpos)
      (by nlinarith [mul_lt_mul_of_pos_left hr' Real.pi_pos] : Real.pi*r < Real.pi)
    rw [hs]
    rcases neg_one_pow_eq_or ℝ N with H|H
    · simp [H,Real.sign_of_pos hsin]
    · simp [H,Real.sign_of_pos hsin,Real.sign_neg]
  have frac (a : ℝ) : a*Real.pi/ξ = a/scale := by dsimp [scale]; field_simp
  dsimp only
  constructor
  · intro h
    have hrhalf : 1/2 ≤ r := by
      by_contra! hsmall
      have hh := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity : 0 ≤ 2*Real.pi) hr)
        (by nlinarith [mul_lt_mul_of_pos_left hsmall Real.pi_pos] : 2*Real.pi*r ≤ Real.pi)
      linarith only [h,hh,hs2]
    have H := sine_conjecture N n hnN (X := scale) (by dsimp [r] at hrhalf; linarith) hf'.le
    rw [sgn h.ne]
    simpa only [frac,hπ] using H
  · intro h
    have hrhalf : r ≤ 1/2 := by
      by_contra! hlarge
      have hh := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [mul_lt_mul_of_pos_left hlarge Real.pi_pos] : 0 ≤ 2*Real.pi*r-Real.pi)
        (by nlinarith [mul_lt_mul_of_pos_left hr' Real.pi_pos] : 2*Real.pi*r-Real.pi ≤ Real.pi)
      have hs3 : Real.sin (2*Real.pi*r) = -Real.sin (2*Real.pi*r-Real.pi) := by
        conv_lhs => rw [show 2*Real.pi*r = (2*Real.pi*r-Real.pi)+Real.pi by ring,Real.sin_add_pi]
      linarith only [h,hh,hs2,hs3]
    have H := cosine_conjecture N n hn hnN (X := scale) hf (by dsimp [r] at hrhalf; linarith)
    rw [sgn h.ne']
    simpa only [frac,hπ] using H

end MOResearchNotes.OscillatoryIntegrals
