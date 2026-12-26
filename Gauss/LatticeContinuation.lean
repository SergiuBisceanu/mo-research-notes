import Gauss.Absolute

/-!
A finite difference continues both weighted lattice series to Re s > 1/2.
Translating by one in the weighted direction multiplies the weight by ζ.
We assign height one to the origin and remove its contribution afterwards.
-/

namespace Gauss.Continuation
open Real Filter Topology Products
noncomputable section

abbrev Point := ℤ × ℤ

def height (p : Point) : ℝ := max 1 ((p.1:ℝ)^2 + 3*(p.2:ℝ)^2)

theorem one_le_height (p : Point) : 1 ≤ height p := le_max_left _ _

theorem height_pos (p : Point) : 0 < height p := zero_lt_one.trans_le (one_le_height p)

theorem height_eq {p : Point} (hp : p ≠ 0) :
    height p = (p.1:ℝ)^2 + 3*(p.2:ℝ)^2 := by
  apply max_eq_right
  have he : 1 ≤ p.1^2 + 3*p.2^2 := by
    have hu : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra! h
      exact hp (Prod.ext h.1 h.2)
    rcases hu with h|h
    · have : 0 < p.1^2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg p.2]
    · have : 0 < p.2^2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg p.1]
  exact_mod_cast he

theorem summable_height {a : ℝ} (ha : 1 < a) :
    Summable (fun p => height p ^ (-a)) := by
  have h : Summable (fun p : Point => if p = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  apply ((mass_summable ha).add h).congr
  intro p
  by_cases hp : p = 0
  · subst p
    have hm : mass a 0 = 0 := mass_origin (by linarith)
    simp [hm,height]
  · rw [mass_as_rpow,if_neg hp,add_zero,height_eq hp]

/-- True selects the first coordinate, false the second. -/
def shift (i : Bool) : Point := if i then (1,0) else (0,1)
def coord (i : Bool) (p : Point) : ℤ := if i then p.1 else p.2

private theorem near_height (p : Point) (i : Bool) :
    |height (p + shift i) - height p| ≤ 9 * √(height p) ∧
    |height (p + shift i) - height p| ≤ 9 * √(height (p + shift i)) := by
  have bound (p : Point) :
      |(p.1:ℝ)| ≤ √(height p) ∧ |(p.2:ℝ)| ≤ √(height p) ∧ 1 ≤ √(height p) := by
    have h : (p.1:ℝ)^2 + 3*(p.2:ℝ)^2 ≤ height p := le_max_right _ _
    have hs := Real.sq_sqrt (height_pos p).le
    have hn := Real.sqrt_nonneg (height p)
    exact ⟨by nlinarith [sq_abs (p.1:ℝ),sq_nonneg (p.2:ℝ)],
      by nlinarith [sq_abs (p.2:ℝ),sq_nonneg (p.1:ℝ)],by nlinarith [one_le_height p]⟩
  have hm : |height (p + shift i) - height p| ≤
      |(((p + shift i).1:ℝ)^2 + 3*((p + shift i).2:ℝ)^2) -
        ((p.1:ℝ)^2 + 3*(p.2:ℝ)^2)| := by
    unfold height
    rw [max_comm (1:ℝ), max_comm (1:ℝ)]
    exact abs_max_sub_max_le_abs _ _ _
  obtain ⟨h₁,h₂,h₃⟩ := bound p
  obtain ⟨h₄,h₅,h₆⟩ := bound (p + shift i)
  apply And.intro <;> apply hm.trans <;> apply abs_le.mpr <;>
    cases i <;> simp [shift,abs_le] at h₁ h₂ h₄ h₅ ⊢ <;> simp only [shift, Bool.false_eq_true, if_false, if_true] at h₆ <;> constructor <;> linarith

variable {a b M σ : ℝ} {s z : ℂ}

private theorem estimate (ha : 1 ≤ a) (hab : a ≤ b) (hd : |b-a| ≤ 9 * √a)
    (hs : 1/2 < σ) (hre : σ ≤ s.re) (hM : ‖s‖ < M) :
    ‖(b : ℂ)^(-s) - (a : ℂ)^(-s)‖ ≤ 9*M * a^(-(σ+1/2)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have h0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h,Complex.zero_re] at hre; linarith)
  have h (x : ℝ) (hx : x ∈ Set.Ici a) :
      ‖-s * (x:ℂ)^(-s-1)‖ ≤ M * a^(-σ-1) := by
    have hx' : a ≤ x := hx
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (ha₀.trans_le hx'),
      Complex.sub_re,Complex.neg_re,Complex.one_re]
    apply mul_le_mul hM.le _ (Real.rpow_nonneg (ha₀.trans_le hx').le _) ((norm_nonneg _).trans hM.le)
    exact (Real.rpow_le_rpow_of_nonpos ha₀ hx' (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le ha (by linarith))
  have he := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hasDerivAt_ofReal_cpow_const (ha₀.trans_le hx).ne' h0).hasDerivWithinAt)
    h (Set.left_mem_Ici) hab
  rw [Real.norm_eq_abs] at he
  refine he.trans ((mul_le_mul_of_nonneg_left hd
    (mul_nonneg ((norm_nonneg _).trans hM.le) (Real.rpow_nonneg ha₀.le _))).trans_eq ?_)
  rw [Real.sqrt_eq_rpow,show -(σ+1/2) = -σ-1+1/2 by ring,Real.rpow_add ha₀]
  ring

def power (p : Point) (s : ℂ) := (height p : ℂ)^(-s)

def diff (i : Bool) (z : ℂ) (p : Point) (s : ℂ) :=
  z ^ (coord i p) * (power p s - power (p + shift i) s)

private theorem diff_bound (i : Bool) (hz : ‖z‖ = 1) (p : Point)
    (hs : 1/2 < σ) (hre : σ ≤ s.re) (hM : ‖s‖ < M) :
    ‖diff i z p s‖ ≤ 9*M * (height p^(-(σ+1/2)) + height (p + shift i)^(-(σ+1/2))) := by
  obtain ⟨hl,hr⟩ := near_height p i
  rw [diff,norm_mul,norm_zpow,hz,one_zpow,one_mul,mul_add]
  have hm := (norm_nonneg s).trans hM.le
  rcases le_total (height p) (height (p + shift i)) with h|h
  · rw [norm_sub_rev]
    exact (estimate (one_le_height _) h hl hs hre hM).trans
      (le_add_of_nonneg_right (by have := height_pos (p + shift i); positivity))
  · rw [abs_sub_comm] at hr
    exact (estimate (one_le_height _) h hr hs hre hM).trans
      (le_add_of_nonneg_left (by have := height_pos p; positivity))

/-- The estimate in §7, uniform on bounded subsets of Re s > 1/2.
Away from zero the height is m² + 3r². -/
theorem difference_bound (i : Bool) (hz : ‖z‖ = 1) (p : Point)
    (hs : 1/2 < s.re) (hM : ‖s‖ < M) :
    ‖diff i z p s‖ ≤ 9*M * (1 + 10^(M+1/2)) * height p^(-(s.re+1/2)) := by
  let b := height (p + shift i)
  have hb : 1 ≤ b := one_le_height _
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hh : height p ≤ 10*b := by
    have h : -(9 * √b) ≤ b - height p := (abs_le.mp (near_height p i).2).1
    have h' : √b ≤ b := by nlinarith [Real.sq_sqrt hb₀.le]
    linarith
  have hM₀ := (norm_nonneg s).trans hM.le
  have hm := s.re_le_norm.trans hM.le
  have h : b^(-(s.re+1/2)) ≤ (10:ℝ)^(M+1/2) * height p^(-(s.re+1/2)) := by
    calc
      _ = (10:ℝ)^(s.re+1/2) * (10*b)^(-(s.re+1/2)) := by
          rw [Real.mul_rpow (by norm_num) hb₀.le,← mul_assoc,← Real.rpow_add (by norm_num),
            add_neg_cancel,Real.rpow_zero,one_mul]
      _ ≤ _ := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_le_rpow_of_nonpos (height_pos p) hh (by linarith))
        (by positivity) (by positivity)
  refine (diff_bound i hz p hs le_rfl hM).trans ?_
  rw [mul_assoc (9*M),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)

theorem power_diff (p : Point) : Differentiable ℂ (power p) :=
  fun _ => differentiableAt_id.neg.const_cpow (Or.inl <|
    Complex.ofReal_ne_zero.mpr (height_pos p).ne')

def halfPlane (a : ℝ) := {s : ℂ | a < s.re}

theorem open_halfPlane (a : ℝ) : IsOpen (halfPlane a) :=
  isOpen_lt continuous_const Complex.continuous_re

theorem diff_analytic (i : Bool) (hz : ‖z‖ = 1) :
    AnalyticOnNhd ℂ (fun s => ∑' p, diff i z p s) (halfPlane (1/2)) := by
  apply DifferentiableOn.analyticOnNhd _ (open_halfPlane _)
  intro s hs
  obtain ⟨σ,hσ,hre⟩ := exists_between (show 1/2 < s.re from hs)
  let M := ‖s‖+1
  let U := halfPlane σ ∩ {w : ℂ | ‖w‖ < M}
  have ho : IsOpen U := (open_halfPlane σ).inter (isOpen_lt continuous_norm continuous_const)
  have hu : s ∈ U := ⟨hre,by change ‖s‖ < ‖s‖+1; linarith⟩
  have hg := summable_height (show 1 < σ+1/2 by linarith)
  have h' := hg.comp_injective (Equiv.addRight (shift i)).injective
  have hf (p : Point) : DifferentiableOn ℂ (diff i z p) U :=
    (((power_diff p).sub (power_diff (p+shift i))).const_mul _).differentiableOn
  exact ((Complex.differentiableOn_tsum_of_summable_norm
    ((hg.add h').mul_left (9*M)) hf ho (fun p _ h => diff_bound i hz p hσ (show σ < _ from h.1).le h.2)).differentiableAt
      (ho.mem_nhds hu)).differentiableWithinAt

/-- The absolutely convergent sum, before deleting the origin. -/
def term (i : Bool) (z : ℂ) (p : Point) (s : ℂ) := z ^ (coord i p) * power p s

def ordinary (i : Bool) (z s : ℂ) :=
  ∑' p : Point, if p = 0 then (0 : ℂ) else term i z p s

def continued (i : Bool) (z s : ℂ) :=
  (∑' p, diff i z p s) / (1 - z⁻¹) - 1

private theorem term_norm (i : Bool) (hz : ‖z‖ = 1) (p : Point) (s : ℂ) :
    ‖term i z p s‖ = height p ^ (-s.re) := by
  rw [term,norm_mul,norm_zpow,hz,one_zpow,one_mul,power,
    Complex.norm_cpow_eq_rpow_re_of_pos (height_pos p),Complex.neg_re]

theorem term_summable (i : Bool) (hz : ‖z‖ = 1) (hs : 1 < s.re) :
    Summable (fun p => term i z p s) :=
  (summable_height hs).of_norm_bounded fun p => (term_norm i hz p s).le

theorem ordinary_eq (i : Bool) (hz : ‖z‖ = 1) (hs : 1 < s.re) :
    ordinary i z s = (∑' p, term i z p s) - 1 := by
  let d : Point → ℂ := fun p => if p = 0 then 1 else 0
  have hd : HasSum d (1:ℂ) := by
    simpa [d] using (hasSum_single (f := d) 0 (by intro p hp; simp [d,hp]))
  rw [← hd.tsum_eq,← (term_summable i hz hs).tsum_sub hd.summable]
  apply tsum_congr
  intro p
  by_cases hp : p = 0
  · subst p
    have hc : coord i 0 = 0 := by cases i <;> rfl
    simp [term,hc,power,height,d]
  · simp [hp,d]

theorem ordinary_analytic (i : Bool) (hz : ‖z‖ = 1) :
    AnalyticOnNhd ℂ (ordinary i z) (halfPlane 1) := by
  have ha : AnalyticOnNhd ℂ (fun s => ∑' p, term i z p s) (halfPlane 1) := by
    apply DifferentiableOn.analyticOnNhd _ (open_halfPlane _)
    intro s hs
    obtain ⟨σ,hσ,hre⟩ := exists_between (show 1 < s.re from hs)
    have hf (p : Point) : DifferentiableOn ℂ (term i z p) (halfPlane σ) :=
      ((power_diff p).const_mul _).differentiableOn
    have hm (p : Point) (w : ℂ) (hw : w ∈ halfPlane σ) :
        ‖term i z p w‖ ≤ height p ^ (-σ) := by
      rw [term_norm i hz]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_height p)
        (neg_le_neg (show σ < w.re from hw).le)
    exact ((Complex.differentiableOn_tsum_of_summable_norm
      (summable_height hσ) hf (open_halfPlane _) hm).differentiableAt
        ((open_halfPlane σ).mem_nhds hre)).differentiableWithinAt
  intro s hs
  apply ((ha s hs).sub (analyticAt_const (v := (1:ℂ)))).congr
  filter_upwards [(open_halfPlane 1).mem_nhds hs] with w hw
  exact (ordinary_eq i hz hw).symm

theorem continued_analytic (i : Bool) (hz : IsPrimitiveRoot z 3) :
    AnalyticOnNhd ℂ (continued i z) (halfPlane (1/2)) := by
  unfold continued
  simp only [div_eq_mul_inv]
  exact ((diff_analytic i (hz.norm'_eq_one (by decide))).mul analyticOnNhd_const).sub
    analyticOnNhd_const

theorem continued_eq (i : Bool) (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    continued i z s = ordinary i z s := by
  have hn := hz.norm'_eq_one (by decide)
  have ht := term_summable i hn hs
  let e := Equiv.addRight (shift i)
  have h (p : Point) : diff i z p s = term i z p s - z⁻¹ * term i z (e p) s := by
    have hc : coord i (e p) = coord i p + 1 := by cases i <;> rfl
    rw [diff,term,term,hc,zpow_add₀ (hz.ne_zero (by decide)),zpow_one,mul_sub]
    change _ = _ - z⁻¹ * (_ * power (p + shift i) s)
    have hz0 := hz.ne_zero (by decide)
    field_simp
  have he : Summable (fun p => z⁻¹ * term i z (e p) s) := (ht.comp_injective e.injective).mul_left z⁻¹
  have h1 : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr (hz.ne_one (by decide))))
  rw [continued,ordinary_eq i hn hs,tsum_congr h,ht.tsum_sub he,tsum_mul_left,
    e.tsum_eq (fun p => term i z p s),← one_sub_mul, mul_div_cancel_left₀ _ h1]

/-- Before deleting the origin, the sum of differences is exactly
the original sum multiplied by the character factor. -/
theorem difference_sum (i : Bool) (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    HasSum (fun p => diff i z p s) ((1-z⁻¹) * (ordinary i z s + 1)) := by
  have hm := (hz.norm'_eq_one (by decide))
  have h₀ : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr (hz.ne_one (by decide))))
  have h := summable_height (show 1 < s.re + 1/2 by linarith)
  have he := h.comp_injective (Equiv.addRight (shift i)).injective
  have hd : Summable (fun p => diff i z p s) :=
    ((h.add he).mul_left (9*(‖s‖+1))).of_norm_bounded
      (fun p => diff_bound i hm p (by linarith) le_rfl (by linarith))
  rw [← continued_eq i hz hs,continued,sub_add_cancel,mul_div_cancel₀ _ h₀]
  exact hd.hasSum

/-- Remove the artificial contribution at the origin on the real axis. -/
theorem ordinary_real (i : Bool) (z : ℂ) {t : ℝ} (ht : 1 < t) :
    ordinary i z t = ∑' p, z ^ coord i p * (mass t p : ℂ) := by
  apply tsum_congr
  intro p
  by_cases hp : p = 0
  · subst p
    have hm : mass t 0 = 0 := mass_origin (by linarith)
    simp [hm]
  rw [if_neg hp,term,power,mass_as_rpow,← height_eq hp,
    Complex.ofReal_cpow (height_pos p).le,Complex.ofReal_neg]

def Z := ordinary false 1

theorem Z_real {t : ℝ} (ht : 1 < t) : Z t = ↑(unweighted t) := by
  rw [Z,ordinary_real false 1 ht,unweighted,Complex.ofReal_tsum]
  simp only [one_zpow,one_mul]

/-- Equality on the real interval suffices on the full half-plane of convergence. -/
theorem extend {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (halfPlane 1)) (hg : AnalyticOnNhd ℂ g (halfPlane 1))
    (h : ∀ t : ℝ, 1 < t → f t = g t) : Set.EqOn f g (halfPlane 1) := by
  have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 2) (𝓝[≠] (2:ℂ)) := by
    have hc' : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 2) (𝓝[≠] ((2:ℝ):ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun t ht => show (t:ℂ) ≠ ((2:ℝ):ℂ) from Complex.ofReal_injective.ne (show 2 < t from ht).ne')
    simpa using hc'
  apply hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_gt Complex.reCLM.isLinear 1).isPreconnected
    (show (2:ℂ) ∈ halfPlane 1 by change 1 < (2:ℂ).re; norm_num)
  apply hc.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t (one_lt_two.trans ht)

def columnFactor (s : ℂ) := (3:ℂ)^(1-s) - 1

theorem column_diff : Differentiable ℂ columnFactor :=
  fun _ => (((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow
    (Or.inl (by norm_num : (3:ℂ) ≠ 0))).sub_const _

theorem column_eq (hz : IsPrimitiveRoot z 3) (hs : 1 < s.re) :
    continued true z s = columnFactor s / 2 * Z s := by
  have h₁ : AnalyticOnNhd ℂ (continued true z) (halfPlane 1) :=
    fun w hw => continued_analytic true hz w (lt_trans (by norm_num : (1:ℝ)/2 < 1) hw)
  have h₂ : AnalyticOnNhd ℂ (fun w => columnFactor w / 2 * Z w) (halfPlane 1) := by
    simp only [div_eq_mul_inv]
    exact ((column_diff.differentiableOn.analyticOnNhd (open_halfPlane 1)).mul analyticOnNhd_const).mul
      (ordinary_analytic false (norm_one : ‖(1:ℂ)‖ = 1))
  refine extend h₁ h₂ ?_ hs
  intro t ht
  rw [continued_eq true hz (show 1 < (t:ℂ).re from ht),ordinary_real true _ ht,
    Z_real ht,columnFactor]
  change (∑' p, swapped z t p) = _
  rw [swapped_value hz ht,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_cpow (by norm_num)]
  push_cast
  rfl

end
end Gauss.Continuation
