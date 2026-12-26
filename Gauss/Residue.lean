import Gauss.Absolute

/-! The simple right-hand pole of the untwisted lattice sum, by
one-dimensional integral comparison and the real zeta residue. -/

namespace Gauss.Products
open Real MeasureTheory Filter Topology
noncomputable section

namespace Residue

def f (s x : ℝ) := (1+x^2)^(-s)
def J (s : ℝ) := ∫ x in Set.Ioi (0:ℝ), f s x
def factor (s : ℝ) := 2 * (√(3:ℝ))^(1-2*s) * J s
def line (s : ℝ) (r : ℤ) := ∑' m : ℤ, mass s (m,r)
def main (s : ℝ) (r : ℕ) := factor s * (1 / (r:ℝ)^(2*s-1))
def model (s : ℝ) := 2 * factor s * ∑' r : ℕ, 1 / (r:ℝ)^(2*s-1)
def K := ∑' m : ℤ, 1 / (m:ℝ)^2
def bound (r : ℕ) := (if r = 0 then K else 0) + 1 / (r:ℝ)^2

variable {s : ℝ}

theorem integrable_f (hs : 1 < s) : Integrable (f s) := by
  refine integrable_inv_one_add_sq.mono' (by apply Continuous.aestronglyMeasurable; unfold f; exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))) ?_
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f s x by unfold f; positivity), f,
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by linarith)

theorem J_limit : Tendsto J (𝓝[>] 1) (𝓝 (π/2)) := by
  have he : J 1 = π/2 := by simp [J,f,Real.rpow_neg_one,integral_Ioi_inv_one_add_sq]
  rw [← he]
  unfold J
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => (1+x^2)⁻¹)
  · exact Eventually.of_forall fun s => by apply Continuous.aestronglyMeasurable; unfold f; exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f s x by unfold f; positivity),f,
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by linarith)
  · exact integrable_inv_one_add_sq.integrableOn
  · apply ae_of_all
    intro x
    exact (show ContinuousAt (fun s => f s x) 1 by unfold f; fun_prop (disch := positivity)).continuousWithinAt

theorem even_sum {g : ℤ → ℝ} (hg : Summable g) (he : ∀ i : ℕ, g (-i) = g i) :
    ∑' i, g i = 2 * (∑' i : ℕ, g i) - g 0 := by
  have h := tsum_nat_add_neg hg
  simp only [he,← two_mul,tsum_mul_left] at h
  linarith

theorem compare {u : ℝ → ℝ} (hu : Integrable u) (ha : AntitoneOn u (Set.Ici 0))
    (hs : Summable (fun i : ℕ => u i)) :
    |2 * (∑' i : ℕ, u i) - u 0 - 2 * (∫ x in Set.Ioi (0:ℝ), u x)| ≤ u 0 := by
  have hi := intervalIntegral_tendsto_integral_Ioi 0 hu.integrableOn
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr (n : ℕ) : AntitoneOn u (Set.Icc 0 (0+n:ℝ)) := ha.mono Set.Icc_subset_Ici_self
  have h₁ := le_of_tendsto_of_tendsto' hi hs.tendsto_sum_tsum_nat
    (fun n => by simpa only [zero_add] using (hr n).integral_le_sum)
  have ht := (summable_nat_add_iff 1).mpr hs
  have h₂ := le_of_tendsto_of_tendsto' ht.tendsto_sum_tsum_nat hi
    (fun n => by simpa only [zero_add] using (hr n).sum_le_integral)
  have h₃ := hs.tsum_eq_zero_add
  rw [Nat.cast_zero] at h₃
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem scale_integral {r : ℕ} (hr : r ≠ 0) (s : ℝ) :
    2 * (∫ x : ℝ in Set.Ioi 0, (x^2 + 3*(r:ℝ)^2)^(-s)) = main s r := by
  let a := √3*(r:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hh (x : ℝ) : (x^2 + 3*(r:ℝ)^2)^(-s) = (a^2)^(-s) * f s (a⁻¹*x) := by
    rw [f,← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [mul_add,mul_one, ← mul_pow,← mul_assoc,mul_inv_cancel₀ ha.ne']
    unfold a
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  simp_rw [hh]
  rw [integral_const_mul,integral_comp_mul_left_Ioi (f s) 0 (inv_pos.mpr ha),inv_inv,mul_zero,
    smul_eq_mul,← J,main,factor]
  have hw : (a^2)^(-s) * a = (√(3:ℝ))^(1-2*s) * (1 / (r:ℝ)^(2*s-1)) := by
    rw [← Real.rpow_natCast_mul ha.le,← Real.rpow_add_one ha.ne']
    push_cast
    rw [show 2*(-s)+1 = 1-2*s by ring]
    unfold a
    rw [Real.mul_rpow (by positivity) (by positivity),one_div,← Real.rpow_neg (by positivity),
      show -(2*s-1) = 1-2*s by ring]
  linear_combination 2 * J s * hw

theorem comparison (hs : 1 < s) (r : ℕ) (hr : r ≠ 0) :
    |line s r - main s r| ≤ 1 / (r:ℝ)^2 := by
  let u := fun x : ℝ => (x^2+3*(r:ℝ)^2)^(-s)
  have hu : Integrable u := by
    refine integrable_inv_one_add_sq.mono' (by apply Continuous.aestronglyMeasurable; unfold u; exact Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))) ?_
    apply ae_of_all
    intro x
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ u x by unfold u; positivity)]
    unfold u
    rw [← Real.rpow_neg_one]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+x^2) (by nlinarith)
      (by linarith : -s ≤ 0)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by linarith)
  have ha : AntitoneOn u (Set.Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have hZ : Summable (fun m : ℤ => mass s (m,r)) := (mass_summable hs).prod_symm.prod_factor r
  have hh (m : ℕ) : mass s ((m:ℤ),r) = u m := by simp [mass_as_rpow,u]
  have hS : Summable (fun m : ℕ => u m) := (hZ.comp_injective Nat.cast_injective).congr hh
  have h₀ : u 0 ≤ 1/(r:ℝ)^2 := by
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    unfold u
    rw [one_div,← Real.rpow_neg_one]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (r:ℝ)^2) (by nlinarith)
      (by linarith : -s ≤ 0)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
  rw [line,even_sum hZ (by intro i; simp [mass]),tsum_congr hh,
    show mass s (0,r) = u 0 by simp [mass_as_rpow,u],← scale_integral hr]
  exact (compare hu ha hS).trans h₀


theorem line_zero (hs : 1 < s) : |line s 0| ≤ K := by
  have hh : Summable (fun m : ℤ => mass s (m,0)) := (mass_summable hs).prod_symm.prod_factor 0
  rw [line,abs_of_nonneg (tsum_nonneg (fun _ => mass_nonneg _ _))]
  refine hh.tsum_le_tsum ?_ (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  intro m
  by_cases hm : m = 0
  · rw [hm,mass_origin (by linarith)]
    norm_num
  have he : (1:ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ m^2 by rcases lt_or_gt_of_ne hm with h|h <;> nlinarith)
  rw [mass_as_rpow,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
    one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le he (by linarith)

theorem bound_sum : Summable bound := by
  have he : Summable (fun n : ℕ => if n = 0 then K else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro m hm
    simp at hm
    exact if_neg hm
  exact he.add (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem uniform (hs : 1 < s) :
    |unweighted s - model s| ≤ 2*(∑' r, bound r) + K := by
  have hZ : Summable (line s) := (mass_summable hs).prod_symm.prod
  have hF : Summable (fun r : ℕ => line s r) := hZ.comp_injective Nat.cast_injective
  have hM : Summable (main s) :=
    (Real.summable_one_div_nat_rpow.mpr (show 1 < 2*s-1 by linarith)).mul_left _
  have hb (r : ℕ) : ‖line s r - main s r‖ ≤ bound r := by
    rw [Real.norm_eq_abs]
    by_cases hr : r = 0
    · simpa [hr,main,bound,Real.zero_rpow (show 2*s-1 ≠ 0 by linarith)] using line_zero hs
    · simpa [bound,hr] using comparison hs r hr
  have hd := hF.sub hM
  have hh := (norm_tsum_le_tsum_norm hd.norm).trans (hd.norm.tsum_le_tsum hb bound_sum)
  rw [Real.norm_eq_abs,hF.tsum_sub hM] at hh
  have he : unweighted s = 2*(∑' r : ℕ, line s r) - line s 0 := by
    rw [unweighted,← (Equiv.prodComm ℤ ℤ).tsum_eq (mass s)]
    change (∑' x : ℤ × ℤ, mass s x.swap) = _
    rw [(mass_summable hs).prod_symm.tsum_prod]
    exact even_sum hZ (by intro i; simp [mass])
  have hm : model s = 2 * ∑' r, main s r := by
    rw [model,mul_assoc]
    simp only [main,tsum_mul_left]
  rw [he,hm,show ∀ a b c : ℝ, 2*a-b-2*c = 2*(a-c)-b by intros; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh,line_zero hs]

theorem model_limit : Tendsto (fun s => (s-1)*model s) (𝓝[>] 1) (𝓝 (π/√3)) := by
  have ht : Tendsto (fun s : ℝ => 2*s-1) (𝓝[>] 1) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun s : ℝ => 2*s-1) 1 := by fun_prop
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
      norm_num at h'
      exact h'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 1 < s at hs
      change 1 < 2*s-1
      linarith
  have h₁ : Tendsto factor (𝓝[>] 1) (𝓝 (π/√3)) := by
    have hc : ContinuousAt (fun s : ℝ => 2*(√(3:ℝ))^(1-2*s)) 1 := by
      fun_prop (disch := positivity)
    have h := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))).mul J_limit
    rw [show (1:ℝ)-2*1 = -1 by norm_num,rpow_neg_one,show 2*(√(3:ℝ))⁻¹*(π/2) = π/√3 by ring] at h
    exact h
  have H := h₁.mul (tendsto_sub_mul_tsum_nat_rpow.comp ht)
  rw [mul_one] at H
  apply H.congr
  intro s
  simp only [Function.comp_apply, model]
  ring

end Residue
open Residue

/-- The residue of Z at 1 for the original unweighted lattice sum. -/
theorem unweighted_residue :
    Tendsto (fun s => (s-1)*unweighted s) (𝓝[>] 1) (𝓝 (π/√3)) := by
  let c := 2*(∑' r, bound r) + K
  have ht : Tendsto (fun s : ℝ => (s-1)*c) (𝓝[>] 1) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => (s-1)*c) 1 := by fun_prop
    simpa using (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  have hlo := model_limit.sub ht
  have hhi := model_limit.add ht
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    have h : -c ≤ unweighted s-model s := (abs_le.mp (uniform hs)).1
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.le)]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    change 1 < s at hs
    have h : unweighted s-model s ≤ c := (abs_le.mp (uniform hs)).2
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.le)]

end
end Gauss.Products
