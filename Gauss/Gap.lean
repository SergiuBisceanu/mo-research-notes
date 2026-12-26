import Gauss.Phase
import Gauss.FortyOne

/-!
Rigidity of the missing portion of a calculation at n = 41. No
congruence choices, intermediate norms or specific intermediate triples
are needed. The endpoint is determined up to sign by upper bounds at
the two archimedean places and the requirement that it be a unit.
-/

namespace Gauss.Gap

open Gauss.Descent Gauss.FortyOne

noncomputable section

def start : Triple := ⟨74070, -385140, 105463⟩

def embed (ν : ℝ) (ζ : ℂ) (t : Triple) : ℂ :=
  Phase.value ((ν:ℂ)*ζ) t.a t.b t.c

variable {ν : ℝ} {ζ : ℂ} {t v y : Triple} {d : ℤ}

theorem norm_factor (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3) (t : Triple) :
    eval ν t * ‖embed ν ζ t‖^2 = (norm 41 t:ℝ) :=
  Phase.norm_identity (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ)) hζ t.a t.b t.c

theorem embed_mul (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3) (t v : Triple) :
    embed ν ζ (mul 41 t v) = embed ν ζ t * embed ν ζ v := by
  have hh : ((ν:ℂ)*ζ)^3 = ((41:ℤ):ℂ) := by
    rw [mul_pow, hζ.pow_eq_one, mul_one]
    exact_mod_cast hν
  exact (Phase.value_mul hh t.a t.b t.c v.a v.b v.c).symm

theorem embed_scale (ν : ℝ) (ζ : ℂ) (d : ℤ) (t : Triple) :
    embed ν ζ (scale d t) = d * embed ν ζ t := by
  simp only [embed, scale, Phase.value]
  push_cast
  ring

theorem root_interval (hν : ν^3 = 41) :
    34482172/10000000 < ν ∧ ν < 34482173/10000000 := by
  have ho : Odd 3 := by decide
  constructor <;> apply ho.pow_lt_pow.mp <;> rw [hν] <;> norm_num

theorem start_bounds (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3) :
    |eval ν start| < 1 ∧ ‖embed ν ζ start‖ < 3000000 := by
  obtain ⟨hl,hu⟩ := root_interval hν
  have hn : 0 < ν := by linarith
  constructor
  · norm_num [eval,start,abs_lt]
    constructor <;> nlinarith
  · have h : ‖embed ν ζ start‖ ≤
        |(start.a:ℝ)| + |(start.b:ℝ)| * ν + |(start.c:ℝ)| * ν^2 := by
      unfold embed Phase.value
      refine (norm_add_le _ _).trans ?_
      refine le_trans (add_le_add_right (norm_add_le _ _) _) ?_
      simp only [_root_.norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hn,hζ.norm'_eq_one (by decide),mul_one, Complex.norm_intCast, le_refl]
    refine lt_of_le_of_lt h ?_
    norm_num [start]
    nlinarith

theorem root_distances (hζ : IsPrimitiveRoot ζ 3) :
    ‖ζ-1‖ < 26/15 ∧ ‖ζ^2-1‖ < 26/15 := by
  obtain ⟨_,hr,hi⟩ := Phase.zeta_coordinates hζ
  have h : ‖ζ-1‖^2 = 3 ∧ ‖ζ^2-1‖^2 = 3 := by
    rw [Phase.zeta_quadratic hζ]
    simp [Complex.sq_norm, Complex.normSq_apply, hr]
    constructor <;> nlinarith
  constructor <;> nlinarith [h.1,h.2]

/-- Independently of the residue conditions, a monic multiplier with
centered middle coordinate has controlled nonreal size. -/
theorem multiplier_bound (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3)
    (hc : v.c = 1) (hb : 2*|v.b| ≤ |d|) (hv : |eval ν v| < |(d:ℝ)|) :
    ‖embed ν ζ v‖ < 4*|(d:ℝ)|+21 := by
  have hn : 0 < ν := by linarith [(root_bounds hν).1]
  have hu : ν < 69/20 := by linarith [(root_interval hν).2]
  have he : embed ν ζ v = (eval ν v:ℂ) + (v.b:ℂ)*ν*(ζ-1) + (ν:ℂ)^2*(ζ^2-1) := by
    simp only [embed, Phase.value, eval, hc]
    push_cast
    ring
  have h₁ : ν * ‖ζ-1‖ < 6 := by nlinarith [(root_distances hζ).1]
  have h₂ : ν^2 * ‖ζ^2-1‖ < 21 := by
    have hh : ν^2 < (69/20)^2 := by nlinarith
    nlinarith [(root_distances hζ).2]
  have hb' : 2*|(v.b:ℝ)| ≤ |(d:ℝ)| := by exact_mod_cast hb
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add_right (norm_add_le _ _) _) ?_
  simp only [_root_.norm_mul, norm_pow, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
    abs_of_pos hn]
  linarith [mul_le_mul_of_nonneg_left h₁.le (abs_nonneg (v.b:ℝ))]

def rate (i : ℕ) : ℝ := if i = 29 then 15 else 11

/-- Both signs of the denominator are allowed. -/
def Link (ν : ℝ) (i : ℕ) (t y : Triple) : Prop :=
  ∃ (d : ℤ) (v : Triple), (if i = 29 then 2 else 3) ≤ |d| ∧
    v.c = 1 ∧ 2*|v.b| ≤ |d| ∧ |eval ν v| < |(d:ℝ)| ∧
    mul 41 t v = scale d y

theorem growth (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3)
    {i : ℕ} (h : Link ν i t y) :
    |eval ν y| ≤ |eval ν t| ∧ ‖embed ν ζ y‖ ≤ ‖embed ν ζ t‖ * rate i := by
  obtain ⟨d,v,hd,hc,hb,hv,he⟩ := h
  have hp := lt_of_le_of_lt (abs_nonneg _) hv
  have h₁ := congrArg (eval ν) he
  rw [eval_mul (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ)), eval_scale] at h₁
  have h₂ := congrArg (embed ν ζ) he
  rw [embed_mul hν hζ, embed_scale] at h₂
  have hg : ‖embed ν ζ v‖ ≤ rate i * |(d:ℝ)| := by
    refine le_trans (multiplier_bound hν hζ hc hb hv).le ?_
    unfold rate
    by_cases hi : i = 29
    · rw [if_pos hi] at hd ⊢
      have hh : 2 ≤ |(d:ℝ)| := by exact_mod_cast hd
      linarith
    · rw [if_neg hi] at hd ⊢
      have hh : 3 ≤ |(d:ℝ)| := by exact_mod_cast hd
      linarith
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [← abs_mul, ← h₁, abs_mul, mul_comm |(d:ℝ)|]
    exact mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
  · apply le_of_mul_le_mul_left _ hp
    have hh := congrArg (fun z : ℂ => ‖z‖) h₂
    dsimp only at hh
    rw [_root_.norm_mul, _root_.norm_mul, Complex.norm_intCast] at hh
    rw [← hh]
    convert mul_le_mul_of_nonneg_left hg (norm_nonneg (embed ν ζ t)) using 1
    ring

/-- The gap between the first two powers is already larger than the
available growth in the nonreal embedding. -/
theorem rigidity (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3)
    (ht : |norm 41 t| = 1) (hr : |eval ν t| < 1)
    (hc : ‖embed ν ζ t‖ < eval ν U) :
    t = w ∨ t = scale (-1) w := by
  let s := norm 41 t
  have hs : s = 1 ∨ s = -1 := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ht
  have hN : norm 41 (scale s t) = 1 := by
    rw [norm_scale]
    change s^3 * s = 1
    rcases hs with h | h <;> rw [h] <;> norm_num
  have he : |(s:ℝ)| = 1 := by exact_mod_cast ht
  obtain ⟨j,hj,_⟩ := (classification hν _).mp hN
  have hv : eval ν (scale s t) < 1 := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [eval_scale, abs_mul, he, one_mul]
    exact hr
  have hh := norm_factor hν hζ (scale s t)
  rw [hN, Int.cast_one, hj, embed_scale, _root_.norm_mul, Complex.norm_intCast, he, one_mul] at hh
  have hu := U_large hν
  have hp : 0 < eval ν U := by linarith
  have hj₁ : j < 0 := by
    rw [hj] at hv
    exact (zpow_right_strictMono₀ hu).lt_iff_lt.mp (by simpa using hv : eval ν U^j < eval ν U^(0:ℤ))
  have hj₂ : -j < 2 := by
    have hq : eval ν U ^ (-j) = ‖embed ν ζ t‖^2 := by
      rw [zpow_neg]
      apply mul_left_cancel₀ (zpow_pos hp j).ne'
      rw [hh,mul_inv_cancel₀ (zpow_pos hp j).ne']
    apply (zpow_right_strictMono₀ hu).lt_iff_lt.mp
    change eval ν U ^ (-j) < eval ν U ^ (2:ℤ)
    rw [hq, show (2:ℤ) = ↑(2:ℕ) by decide, zpow_natCast]
    exact pow_lt_pow_left₀ hc (norm_nonneg _) (by decide)
  have hs' : scale s t = w := by
    apply eval_inj hν
    rw [hj, show j = -1 by omega, zpow_neg_one]
    apply mul_right_cancel₀ hp.ne'
    rw [inv_mul_cancel₀ hp.ne', ← eval_mul (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ)),
      certificate.2.2.2]
    simp [eval,const]
  rcases hs with h | h
  · left
    rw [← hs',h]
    ext <;> simp [scale]
  · right
    rw [← hs',h]
    ext <;> simp [scale]

/-- The enlarged growth allowance can be used at any one of the
seventeen steps. -/
theorem rigidity_of_growth (hν : ν^3 = 41) (hζ : IsPrimitiveRoot ζ 3)
    (T : ℕ → Triple) (j : ℕ) (hj : 14 ≤ j)
    (hs : T 14 = start) (hu : |norm 41 (T 31)| = 1)
    (hstep : ∀ i, 14 ≤ i → i < 31 →
      |eval ν (T (i+1))| ≤ |eval ν (T i)| ∧
      ‖embed ν ζ (T (i+1))‖ ≤ ‖embed ν ζ (T i)‖ * (if i = j then 15 else 11)) :
    T 31 = w ∨ T 31 = scale (-1) w := by
  let B (i : ℕ) : ℝ := 3000000 * 11^(i-14) * (if j < i then 15/11 else 1)
  have he (i : ℕ) (hi : 14 ≤ i) :
      B (i+1) = B i * (if i = j then 15 else 11) := by
    unfold B
    rw [show i+1-14 = i-14+1 by omega, pow_succ]
    split_ifs <;> first | omega | ring
  have H (i : ℕ) (hi : 14 ≤ i) (hi' : i ≤ 31) :
      |eval ν (T i)| < 1 ∧ ‖embed ν ζ (T i)‖ < B i := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [hs]
      simpa [B, not_lt.mpr hj] using start_bounds hν hζ
    | succ i hi ih =>
      obtain ⟨hl,hu'⟩ := ih (by omega)
      obtain ⟨hr,hc⟩ := hstep i hi hi'
      refine ⟨hr.trans_lt hl, hc.trans_lt ?_⟩
      rw [he i hi]
      exact mul_lt_mul_of_pos_right hu' (by split_ifs <;> norm_num)
  obtain ⟨hr,hc⟩ := H 31 (by decide) le_rfl
  refine rigidity hν hζ hu hr (hc.trans ?_)
  refine lt_trans ?_ (U_bounds hν).1
  unfold B
  split_ifs <;> norm_num

/-- Rigidity using only integer multiplication and bounds on the
individual multipliers. -/
theorem endpoint (hν : ν^3 = 41) (T : ℕ → Triple)
    (hs : T 14 = start) (hu : |norm 41 (T 31)| = 1)
    (hstep : ∀ i, 14 ≤ i → i < 31 → Link ν i (T i) (T (i+1))) :
    T 31 = w ∨ T 31 = scale (-1) w := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  exact rigidity_of_growth hν hζ T 29 (by decide) hs hu
    (fun i hl hh => growth hν hζ (hstep i hl hh))

end
end Gauss.Gap
