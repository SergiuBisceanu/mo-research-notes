import Gauss.Normalized
import Gauss.Descent

/-!
The small-row estimates with explicit constants. The condition on the
size of the real embedding is independent of the integer norm.
-/

namespace Gauss.SmallRows
open Real Descent Correction
noncomputable section

variable {ρ p q : ℝ}

theorem circle_bounds (hr : 0 < ρ) (hs : ρ ≤ 1/8) (he : R p q = ρ^2) :
    3/4 ≤ X p q ∧ 3/4 ≤ Y p q ∧ 3/4 ≤ Z p ∧ 1/3 ≤ P p q ∧
    |X p q - Z p| ≤ 4*ρ ∧ |X p q*Z p-1| ≤ 5*ρ ∧ |H p q| ≤ 4*ρ^3 := by
  have hh : |H p q| ≤ 4*ρ^3 := by
    have hu := H_bound p q
    rw [he] at hu
    nlinarith [sq_abs (H p q),pow_pos hr 3,sq_nonneg (ρ^3)]
  have h3 : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold R at he
  have hb (x y : ℝ) (h : x^2 + y^2 = 4*ρ^2) : |x| ≤ 2*ρ := by
    nlinarith [sq_nonneg y,sq_abs x]
  have hx : |X p q-1| ≤ 2*ρ := by
    apply hb _ (√3*p+q)
    unfold X
    linear_combination 4*he + (p^2+q^2)*h3
  have hy : |Y p q-1| ≤ 2*ρ := by
    apply hb _ (√3*p-q)
    unfold Y
    linear_combination 4*he + (p^2+q^2)*h3
  have hz : |Z p-1| ≤ 2*ρ := by
    apply hb _ (2*q)
    unfold Z
    linear_combination 4*he
  have hx' : 3/4 ≤ X p q := by linarith [(abs_le.mp hx).1]
  have hy' : 3/4 ≤ Y p q := by linarith [(abs_le.mp hy).1]
  have hz' : 3/4 ≤ Z p := by linarith [(abs_le.mp hz).1]
  have hx₀ : 0 ≤ X p q := by linarith
  have hy₀ : 0 ≤ Y p q := by linarith
  have hz₀ : 0 ≤ Z p := by linarith
  refine ⟨hx',hy',hz',?_,?_,?_,hh⟩
  · have hxy := mul_le_mul hx' hy' (by norm_num) hx₀
    exact (by norm_num : (1:ℝ)/3 ≤ 3/4*(3/4)*(3/4)).trans
      (mul_le_mul hxy hz' (by norm_num) (mul_nonneg hx₀ hy₀))
  · rw [show X p q-Z p = (X p q-1)-(Z p-1) by ring]
    exact (abs_sub _ _).trans (by linarith)
  · rw [show X p q * Z p-1 = (X p q-1)*Z p+(Z p-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hz₀]
    have hu : Z p ≤ 5/4 := by linarith [(abs_le.mp hz).2]
    linarith [mul_le_mul hx hu hz₀ (by positivity)]

/-- Direct estimates from the two cleared identities. -/
theorem error_bounds {u v : ℝ} (hr : 0 < ρ) (hs : ρ ≤ 1/8) (he : R p q = ρ^2)
    (hu : u*(3*ρ^2*(X p q*Z p)) = H p q - 3*ρ^2*(X p q*Z p-1))
    (hv : v*P p q = H p q + 3*ρ^2*(X p q-Z p)/X p q) :
    |u| ≤ 13*ρ ∧ |v| ≤ 60*ρ^3 := by
  obtain ⟨hx,_,hz,hp,hd,hm,hh⟩ := circle_bounds hr hs he
  have hx₀ : 0 < X p q := by linarith
  have hp₀ : 0 < P p q := by linarith
  have hxz : 1/2 ≤ X p q*Z p := by
    linarith [mul_le_mul hx hz (by norm_num) hx₀.le]
  constructor
  · have hw : 0 < X p q*Z p := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < 3*ρ^2*(X p q*Z p) by positivity)
    rw [← abs_of_pos (show 0 < 3*ρ^2*(X p q*Z p) by positivity),← abs_mul,hu,
      abs_of_pos (show 0 < 3*ρ^2*(X p q*Z p) by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (show 0 < 3*ρ^2 by positivity)]
    linarith only [hh,mul_le_mul_of_nonneg_left hm (show 0 ≤ 3*ρ^2 by positivity),
      mul_le_mul_of_nonneg_left hxz (show 0 ≤ 39*ρ^3 by positivity),pow_pos hr 3]
  · apply le_of_mul_le_mul_right _ hp₀
    rw [← abs_of_pos hp₀,← abs_mul,hv,abs_of_pos hp₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos hx₀,abs_mul,abs_of_pos (show 0 < 3*ρ^2 by positivity)]
    have hk : 3*ρ^2*|X p q - Z p|/X p q ≤ 16*ρ^3 := by
      apply (div_le_iff₀ hx₀).mpr
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*ρ^2 by positivity),
        mul_le_mul_of_nonneg_left hx (show 0 ≤ 16*ρ^3 by positivity)]
    linarith only [hh,hk,mul_le_mul_of_nonneg_left hp (show 0 ≤ 60*ρ^3 by positivity)]

variable {ν n A B C D L t : ℝ}

theorem plane_estimates (hν : ν^3 = n) (hv : ν ≠ 0)
    (hL : L ≠ 0) (htL : t*L = D)
    (hD : D^2 = C^3 + n*B^3 + n^2*A^3 - 3*n*A*B*C)
    (hc : Coordinates ν A B C (L/3) p q)
    (hr : 0 < ρ) (hs : ρ ≤ 1/8) (he : R p q = ρ^2) :
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
    |(G n A B C - ν)/(t^2/B)-1| ≤ 13*ρ ∧
    |(G n A B C - D^2/(9*B*C^2) - ν) / ν| ≤ 60*ρ^3 := by
  obtain ⟨hx,hy,hz,_⟩ := circle_bounds hr hs he
  have hx₀ : X p q ≠ 0 := by linarith
  have hy₀ : Y p q ≠ 0 := by linarith
  have hz₀ : Z p ≠ 0 := by linarith
  have ha : A ≠ 0 := by intro h0; apply hz₀; rw [hc.z,h0,mul_zero,zero_div]
  have hb : B ≠ 0 := by intro h0; apply hy₀; rw [hc.y,h0,mul_zero,zero_div]
  have hc' : C ≠ 0 := by intro h0; apply hx₀; rw [hc.x,h0,zero_div]
  have hk : L/3 ≠ 0 := by positivity
  have hR := hc.norm hk hν hD
  rw [← htL,he,show 3*(L/3) = L by ring] at hR
  have hT : t^2/B = 3*ν*ρ^2/Y p q := by
    rw [hc.y]
    field_simp
    apply mul_right_cancel₀ (pow_ne_zero 2 hL)
    linear_combination hR
  refine ⟨ha,hb,hc',error_bounds hr hs he ?_ ?_⟩
  · have h := uncorrected hx₀ hy₀ hz₀
    rw [← hc.mean hk hν hv ha hb hc',he,P] at h
    rw [hT]
    field_simp at h ⊢
    linear_combination h
  · rw [sub_div,div_self hv]
    simpa only [he] using hc.marginal hk hν hD hv ha hb hc'


def rad (n : ℤ) (ν : ℝ) (x : Triple) : ℝ :=
  √(|eval ν x|^3 / |(Descent.norm n x:ℝ)|)

/-- The polar coordinates exist for every nonzero row, independently
of its size. The positive real value of the adjoint fixes the sign. -/
theorem coordinate_data {n : ℤ} {x : Triple} (hν : ν^3 = n) (hi : Irrational ν)
    (hx : x ≠ const 0) :
    let t := eval ν x
    let D : ℝ := Descent.norm n x
    let ρ := rad n ν x
    let A : ℝ := (adj n x).c
    let B : ℝ := (adj n x).b
    let C : ℝ := (adj n x).a
    let L := eval ν (adj n x)
    0 < ρ ∧ ρ^2 ≤ |t|^3 ∧ 0 < L ∧ t*L = D ∧ ρ = |t|/√L ∧
    D^2 = C^3 + (n:ℝ)*B^3 + (n:ℝ)^2*A^3 - 3*(n:ℝ)*A*B*C ∧
    ∃ p q, Coordinates ν A B C (L/3) p q ∧ R p q = ρ^2 := by
  let t := eval ν x
  let D : ℝ := Descent.norm n x
  let ρ := rad n ν x
  let A : ℝ := (adj n x).c
  let B : ℝ := (adj n x).b
  let C : ℝ := (adj n x).a
  let L := eval ν (adj n x)
  have ht : t ≠ 0 := fun h => hx (eval_kernel hν hi x h)
  have hN := Descent.norm_ne_zero hν hi hx
  have hd : D ≠ 0 := by unfold D; exact_mod_cast hN
  have h1 : 1 ≤ |D| := by
    have hh : 1 ≤ |Descent.norm n x| := by
      have hh' := abs_pos.mpr hN
      omega
    unfold D
    exact_mod_cast hh
  have hD : D^2 = C^3 + (n:ℝ)*B^3 + (n:ℝ)^2*A^3 - 3*(n:ℝ)*A*B*C := by
    apply norm_adjoint (a := x.a) (b := x.b) (c := x.c)
    all_goals simp [A,B,C,D,adj,Descent.norm]
  have htL : t*L = D := by
    rw [show t*L = eval ν (mul n x (adj n x)) from (eval_mul hν x (adj n x)).symm,
      mul_adj]
    simp [eval,const,D]
  have hL : L ≠ 0 := (mul_ne_zero_iff.mp (htL ▸ hd : t*L ≠ 0)).2
  have hk : L/3 ≠ 0 := by positivity
  have hsum : 3*(L/3) = C+ν*B+ν^2*A := by
    unfold L A B C eval
    ring
  obtain ⟨p,q,hc⟩ := coordinates_exist hk hsum
  have hr : 0 < ρ := Real.sqrt_pos.mpr (by change 0 < |t|^3 / |D|; positivity)
  have hsq : ρ^2 = |t|^3 / |D| := Real.sq_sqrt (by positivity)
  have hsmall : ρ^2 ≤ |t|^3 := by
    rw [hsq]
    exact div_le_self (by positivity) h1
  have he : R p q = ρ^2 := by
    have hR := hc.norm hk hν hD
    rw [show 3*(L/3) = L by ring] at hR
    have ha := congrArg abs hR
    rw [abs_mul,abs_pow,abs_pow, abs_of_nonneg (show 0 ≤ R p q by unfold R; positivity)] at ha
    rw [hsq]
    apply mul_left_cancel₀ (show |L|^3 ≠ 0 by positivity)
    rw [← ha,← htL,abs_mul]
    field_simp
  have hn := hc.norm hk hν hD
  rw [show 3*(L/3) = L by ring, he] at hn
  have hp : 0 < L := by
    by_contra! h
    have hu : L^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h
    linarith [sq_pos_of_ne_zero hd, mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg ρ)]
  refine ⟨hr,hsmall,hp,htL,?_,hD,p,q,hc,he⟩
  apply (sq_eq_sq₀ hr.le (by positivity)).mp
  rw [hsq,div_pow, Real.sq_sqrt hp.le,← htL,abs_mul,abs_of_pos hp]
  field_simp
  rfl

/-- A relative estimate for the mean and an absolute estimate after correction.
The two relative errors of (3) are proved in PaperMean. -/
theorem integer_estimates {n : ℤ} {x : Triple} (hν : ν^3 = n) (hi : Irrational ν)
    (hx : x ≠ const 0) (hs : |eval ν x| ≤ 1/4) :
    let t := eval ν x
    let D : ℝ := Descent.norm n x
    let ρ := rad n ν x
    let A : ℝ := (adj n x).c
    let B : ℝ := (adj n x).b
    let C : ℝ := (adj n x).a
    0 < ρ ∧ ρ^2 ≤ |t|^3 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
    |(G n A B C - ν)/(t^2/B)-1| ≤ 13*ρ ∧
    |(G n A B C - D^2/(9*B*C^2) - ν) / ν| ≤ 60*ρ^3 := by
  obtain ⟨hr,hsmall,hL,htL,_,hD,p,q,hc,he⟩ := coordinate_data hν hi hx
  let t := eval ν x
  let ρ := rad n ν x
  have h8 : ρ ≤ 1/8 := by
    have h3 : |t|^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
    nlinarith
  exact ⟨hr,hsmall,plane_estimates hν hi.ne_zero hL.ne' htL hD hc hr h8 he⟩

end
end Gauss.SmallRows
