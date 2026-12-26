import Gauss.OrderBasis
import Gauss.PowerTable
import Gauss.WeightLimit

/-!
For any unit of the actual order ℤ[ν] which exceeds 1 at the real
embedding, taking the adjoint of the coefficients of η⁻ʲ recovers
the integer coefficients of ηʲ. Every coefficient in these latter
rows is nonzero for positive j. All estimates below use the original
adjoint and norm, including the factor D² in the corrections.
-/

namespace Gauss.PaperPowers

open Real Filter Topology Descent Bridge WeightLimit Optimal
noncomputable section

abbrev cubicOrder := PaperOpening.Order
abbrev unitValue {ν : ℝ} (η : (cubicOrder ν)ˣ) : ℝ := (η.val : ℝ)

variable {ν : ℝ} {n : ℤ}

variable {η : (cubicOrder ν)ˣ} {t : Triple}

theorem unit_coefficients (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η) :
    ∃ t : Triple, eval ν t = unitValue η ∧ Descent.norm n t = 1 := by
  obtain ⟨t,ht⟩ := (PaperOpening.mem_order_iff hν).mp η.val.property
  obtain ⟨u,hu⟩ := (PaperOpening.mem_order_iff hν).mp η.inv.property
  have he : mul n t u = const 1 := by
    apply PaperOpening.eval_injective hν hi
    rw [eval_mul hν,ht,hu,← Subalgebra.coe_mul,η.val_inv]
    simp [const,eval]
  have hn := congrArg (Descent.norm n) he
  rw [norm_mul,show Descent.norm n (const 1) = 1 by simp [Descent.norm,const]] at hn
  refine ⟨t,ht,?_⟩
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨Descent.norm n u,hn.symm⟩) with h|h
  · exact h
  obtain ⟨ζ,hζ,_⟩ := upper_root
  have hp : 0 < eval ν t := ht.symm ▸ (zero_lt_one.trans hη)
  have hc : eval ν t * ‖Phase.value ((ν:ℂ)*ζ) t.a t.b t.c‖^2 = (Descent.norm n t : ℝ) :=
    Phase.norm_identity hν hζ t.a t.b t.c
  rw [h] at hc
  have hl := mul_nonneg hp.le (sq_nonneg ‖Phase.value ((ν:ℂ)*ζ) t.a t.b t.c‖)
  rw [hc] at hl
  norm_num at hl

/-- An arbitrary table of integer coefficients for the inverse powers. -/
def InverseTable (ν e : ℝ) (T : ℕ → Triple) :=
  ∀ j : ℕ, eval ν (T j) = e ^ (-(j:ℤ))

theorem inverse_table (hν : ν^3 = n)
    (hu : Descent.norm n t = 1) :
    InverseTable ν (eval ν t) (fun j => adj n (row n t j)) := by
  intro j
  have he := congrArg (eval ν) (mul_adj n (row n t j))
  rw [eval_mul hν,row_eval hν,row_norm hu,show eval ν (const 1) = 1 by simp [eval,const]] at he
  rw [zpow_neg,zpow_natCast]
  exact (eq_inv_of_mul_eq_one_right he)

theorem table_exists (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η) :
    ∃! T, InverseTable ν (unitValue η) T := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  rw [← ht]
  have hh := inverse_table hν hu
  exact ⟨_,hh,fun _ h => funext fun j => PaperOpening.eval_injective hν hi ((h j).trans (hh j).symm)⟩

variable {T : ℕ → Triple}

theorem inverse_transfer (hν : ν^3 = n) (hi : Irrational ν)
    (hu : Descent.norm n t = 1) (hT : InverseTable ν (eval ν t) T) (j : ℕ) :
    T j = adj n (row n t j) ∧ Descent.norm n (T j) = 1 ∧
    adj n (T j) = row n t j ∧ eval ν (adj n (T j)) = eval ν t ^ j := by
  have he : T j = adj n (row n t j) := PaperOpening.eval_injective hν hi ((hT j).trans (inverse_table hν hu j).symm)
  have ha : adj n (T j) = row n t j := by
    rw [he,adj_adj,row_norm hu]
    ext <;> simp [scale]
  refine ⟨he,?_,ha,by rw [ha,row_eval hν]⟩
  have hn := congrArg (Descent.norm n) (mul_adj n (row n t j))
  rw [norm_mul,row_norm hu,one_mul,← he] at hn
  simpa [Descent.norm,const] using hn

theorem root_ge_one (hν : ν^3 = n) (hn : 0 < n) : 1 ≤ ν := by
  apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
  rw [hν,one_pow]
  exact_mod_cast (show (1:ℤ) ≤ n by omega)

private theorem component_pos {m : ℤ} {b y z : ℝ} (hm : m ≠ 0)
    (hb : 1 ≤ b) (hs : 1 < m*b+y+z)
    (hq : (m*b)^2 + y^2 + z^2 - m*b*y - y*z - z*(m*b) < 1) : 0 < m := by
  by_contra hn
  have hm' : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
  have he : (m:ℝ)*b ≤ -1 := by nlinarith
  have hv : 2*(m:ℝ)*b-y-z < -4 := by linarith
  nlinarith only [hq,sq_nonneg (y-z),hv,sq_nonneg (2*(m:ℝ)*b-y-z+4)]

/-- In fact all three coefficients are positive. Their weighted
pairwise squared differences sum to less than two. -/
theorem coefficients_pos (hν : ν^3 = n) (hv : 1 ≤ ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) :
    0 < t.a ∧ 0 < t.b ∧ 0 < t.c := by
  obtain ⟨ha,hb,hc⟩ := Bridge.unit_coefficients hν hv hη hu
  let x := (t.a:ℝ)*1
  let y := (t.b:ℝ)*ν
  let z := (t.c:ℝ)*ν^2
  have hs : 1 < x+y+z := by simpa only [x,y,z,mul_one] using hη
  have hq : x^2+y^2+z^2-x*y-y*z-z*x < 1 := by
    have H := congrArg (Int.cast : ℤ → ℝ) hu
    unfold Descent.norm at H
    push_cast at H
    rw [← hν] at H
    have he : (x+y+z)*(x^2+y^2+z^2-x*y-y*z-z*x) = 1 := by
      unfold x y z
      linear_combination H
    by_contra! h
    nlinarith
  exact ⟨component_pos ha (b := 1) le_rfl hs hq,
    component_pos hb hv (y := z) (z := x) (by linarith) (by linarith),
    component_pos hc (one_le_pow₀ hv (n := 2)) (y := x) (z := y) (by linarith) (by linarith)⟩

theorem positive_powers (hν : ν^3 = n) (hv : 1 ≤ ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) {j : ℕ} (hj : 0 < j) :
    let x := row n t j
    0 < x.a ∧ 0 < x.b ∧ 0 < x.c := by
  apply coefficients_pos hν hv _ (row_norm hu j)
  rw [row_eval hν]
  exact one_lt_pow₀ hη hj.ne'

theorem all_rows (hν : ν^3 = n) (hi : Irrational ν) (hv : 1 ≤ ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) {j : ℕ} (hj : 0 < j) :
    let x := adj n (T j)
    Descent.norm n (T j) = 1 ∧ eval ν x = unitValue η ^ j ∧
      0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 1 + ν + ν^2 ≤ unitValue η ^ j := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  rw [← ht] at hη hT ⊢
  obtain ⟨_,hd,ha,he⟩ := inverse_transfer hν hi hu hT j
  refine ⟨hd,he,?_⟩
  dsimp only
  rw [ha]
  obtain ⟨hx,hy,hz⟩ := positive_powers hν hv hη hu hj
  refine ⟨hx,hy,hz,?_⟩
  rw [← row_eval hν,eval]
  have h₁ : ∀ a : ℤ, 0 < a → (1:ℝ) ≤ a := by
    intro a h; exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hν' := zero_le_one.trans hv
  linarith only [h₁ _ hx,mul_le_mul_of_nonneg_right (h₁ _ hy) hν',
    mul_le_mul_of_nonneg_right (h₁ _ hz) (sq_nonneg ν)]

/-- G minus a fixed weighted sum of the three corrections, computed
from the actual input triple, in ascending powers of ν. -/
def corrected (n : ℤ) (x : Triple) (u v w : ℝ) : ℝ :=
  let y := adj n x
  let A : ℝ := y.c
  let B : ℝ := y.b
  let C : ℝ := y.a
  let D : ℝ := Descent.norm n x
  (B/A + C/B + n*A/C) / 3 -
    (u*(D^2/(9*B*C^2)) + v*(D^2/(9*n*A*B^2)) + w*(D^2/(9*n*C*A^2)))

def scaled (ν e : ℝ) (n : ℤ) (T : ℕ → Triple) (u v w : ℝ) (j : ℕ) :=
  e ^ (9*(j:ℝ)/2) / ν * (corrected n (T j) u v w - ν)

theorem corrected_eq (hν : ν^3 = n) (hi : Irrational ν)
    (hu : Descent.norm n t = 1) (hT : InverseTable ν (eval ν t) T) (u v w : ℝ) (j : ℕ) :
    corrected n (T j) u v w = estimate u v w n (row n t j) := by
  obtain ⟨_,hd,ha,_⟩ := inverse_transfer hν hi hu hT j
  simp only [corrected,hd,ha,Int.cast_one,one_pow]
  rfl

theorem normalization {e : ℝ} (he : 0 < e) (j : ℕ) (Q : ℝ) :
    e ^ (9*(j:ℝ)/2) / ν * (Q - ν) = error ν (radius e j) Q := by
  rw [error,radius,← Real.rpow_mul_natCast he.le,
    show -3*(j:ℝ)/2 * (↑(3:ℕ):ℝ) = -(9*(j:ℝ)/2) by push_cast; ring,Real.rpow_neg he.le]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem scaled_eq (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < eval ν t)
    (hu : Descent.norm n t = 1) (hT : InverseTable ν (eval ν t) T) (u v w : ℝ) (j : ℕ) :
    scaled ν (eval ν t) n T u v w j =
      error ν (radius (eval ν t) j) (estimate u v w n (row n t j)) := by
  rw [scaled,corrected_eq hν hi hu hT,normalization (zero_lt_one.trans hη)]

theorem estimate_first (n : ℤ) (x : Triple) : estimate 1 0 0 n x = marginal n x := by
  simp [estimate,mix,marginal]

theorem estimate_equal {x : Triple} (hn : (n:ℝ) ≠ 0)
    (hx : x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.c ≠ 0) :
    estimate (1/3) (1/3) (1/3) n x = averaged n x := by
  obtain ⟨ha,hb,hc⟩ := hx
  have hm : (d₁ x + d₂ n x + d₃ n x)/3 = mean n x * lambda n x := by
    simpa only [one_pow] using (Correction.mean_correction hn
      (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr ha) 1)
  unfold estimate mix averaged
  linear_combination -hm

end
end Gauss.PaperPowers
