import Gauss.Bridge
import Gauss.Harmonic

/-!
For a single fixed placement of the three weights, the limsup is the
maximum of a continuous function on the circle. Three rotations already
force the claimed penalty for departure from uniform weights.
-/

namespace Gauss.WeightLimit
open Real Filter Topology Descent Limit Bridge Optimal Harmonic
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))

/-- Compactness controls possible excursions as well as finite limits. -/
theorem circle_maximum {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {φ : ℕ → Real.Angle}
    (hφ : ∀ a, MapClusterPt a atTop φ) (G : ℝ × Real.Angle → ℝ)
    (hG : ∀ a, ContinuousAt G (0,a)) (h0 : ∀ t, 0 ≤ G t) :
    IsGreatest (Set.range (fun a => G (0,a)))
      (limsup (fun k => G (ρ k,φ k)) atTop) := by
  let u := fun k => G (ρ k,φ k)
  have hc : Continuous (fun a => G (0,a)) :=
    continuous_iff_continuousAt.mpr fun a => (hG a).comp
      (show ContinuousAt (fun b : Real.Angle => ((0:ℝ),b)) a by fun_prop)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hm (b : Real.Angle) : G (0,b) ≤ G (0,a) := ha (Set.mem_univ b)
  have hev (y : ℝ) (hy : G (0,a) < y) : ∀ᶠ k in atTop, u k ≤ y :=
    eventually_circle hρ φ (p := fun s => G s ≤ y)
      (fun b => ((hG b).tendsto.eventually_lt_const ((hm b).trans_lt hy)).mono
        fun _ h => h.le)
  have hb : IsBoundedUnder (· ≤ ·) atTop u := ⟨G (0,a)+1, hev _ (by linarith)⟩
  have hl : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop fun k => h0 (ρ k,φ k)
  have he : limsup u atTop = G (0,a) := by
    refine le_antisymm ((limsup_le_iff' hl hb).mpr hev) ((le_limsup_iff' hl hb).mpr ?_)
    intro y hy
    obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp (hφ a)
    have ht := (hG a).tendsto.comp ((hρ.mono_left hU).prodMk_nhds hu)
    have hh : ∀ᶠ k in (U : Filter ℕ), y ≤ u k :=
      (ht.eventually_const_lt hy).mono fun _ h => h.le
    exact hh.frequently.filter_mono hU
  change IsGreatest _ (limsup u atTop)
  rw [he]
  refine ⟨⟨a,rfl⟩,?_⟩
  rintro _ ⟨b,rfl⟩
  exact hm b

/-- The order of the weights remains fixed throughout the table. -/
def estimate (p q r : ℝ) (n : ℤ) (x : Triple) :=
  Bridge.mean n x - mix p q r (d₁ x) (d₂ n x) (d₃ n x)

def profile (p q r : ℝ) (a : Real.Angle) :=
  mix p q r (e1 a.cos a.sin) (e2 a.cos a.sin) (e3 a.cos a.sin)

def w₂ (ρ : ℝ) (a : Real.Angle) := (h a + 3*(2*√3*a.sin)/Y ρ a) / P ρ a
def w₃ (ρ : ℝ) (a : Real.Angle) := (h a + 3*(-3*a.cos-√3*a.sin)/Z ρ a) / P ρ a

def response (p q r : ℝ) (s : ℝ × Real.Angle) :=
  mix p q r (E s.1 s.2) (w₂ s.1 s.2) (w₃ s.1 s.2)

theorem response_zero (p q r : ℝ) (a : Real.Angle) :
    response p q r (0,a) = profile p q r a := by
  simp [response,profile,g,e1,e2,e3,w₂,w₃,Y,Z,circle_H]

attribute [local fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin

theorem response_cont (p q r : ℝ) (a : Real.Angle) :
    ContinuousAt (response p q r) (0,a) := by
  have he := E_cont a
  unfold response mix w₂ w₃ Y Z
  fun_prop (disch := simp)

variable {ν ρ p q r : ℝ} {a : Real.Angle} {n : ℤ} {x t : Triple}

theorem exact_response (hr : Regular n ν ρ a x) (hw : p+q+r = 1) :
    error ν ρ (estimate p q r n x) = response p q r (ρ,a) := by
  have he₂ : error ν ρ (Bridge.mean n x - d₂ n x) = w₂ ρ a :=
    hr.subtract hr.two hr.hy (by unfold Y X; ring)
  have he₃ : error ν ρ (Bridge.mean n x - d₃ n x) = w₃ ρ a :=
    hr.subtract hr.three hr.hz (by unfold Z Y; ring)
  simp only [response, ← hr.errors.1, ← he₂, ← he₃, estimate, mix, error, marginal]
  simp only [div_eq_mul_inv]
  linear_combination -(Bridge.mean n x - ν) * (ν*ρ^3)⁻¹ * hw


def powerLimsup (ν : ℝ) (n : ℤ) (t : Triple) (m N : ℕ) (p q r : ℝ) :=
  limsup (fun k : ℕ => |error ν (radius (eval ν t) (m*k+N))
    (estimate p q r n (row n t (m*k+N)))|^2) atTop

/-- Exact limiting maximum for an arbitrary affine combination, even
with negative weights and even on a prescribed progression. -/
theorem maximum (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) (hw : p+q+r = 1) :
    IsGreatest (Set.range (fun b => profile p q r b ^ 2))
      (powerLimsup ν n t m N p q r) := by
  obtain ⟨hr,φ,hφ,ht⟩ := progression_data hν hi hη hu m N hm
  let G := fun s => response p q r s ^ 2
  have hc := circle_maximum hr hφ G (fun b => (response_cont p q r b).pow 2)
    (fun _ => sq_nonneg _)
  have he : powerLimsup ν n t m N p q r =
      limsup (fun k => G (radius (eval ν t) (m*k+N),φ k)) atTop := by
    apply limsup_congr
    filter_upwards [ht] with k hk
    simp only [sq_abs,exact_response hk hw,G]
  rw [he]
  simpa only [G,response_zero] using hc

def turn (a : Real.Angle) := a - ((2*π/3:ℝ):Real.Angle)

theorem turn_h (a : Real.Angle) : h (turn a) = h a := by
  have he : (3:ℕ) • ((2*π/3:ℝ):Real.Angle) = 0 := by
    rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
    push_cast
    rw [show 3*(2*π/3) = 2*π by ring,Real.Angle.coe_two_pi]
  rw [h,turn,smul_sub,he,sub_zero]
  rfl

theorem turn_errors (a : Real.Angle) :
    e1 (turn a).cos (turn a).sin = e2 a.cos a.sin ∧
    e2 (turn a).cos (turn a).sin = e3 a.cos a.sin ∧
    e3 (turn a).cos (turn a).sin = e1 a.cos a.sin := by
  have hC : cos (2*π/3) = -1/2 := by
    rw [show 2*π/3 = π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have hS : sin (2*π/3) = √3/2 := by
    rw [show 2*π/3 = π-π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  simp only [e1,e2,e3,circle_H,turn_h]
  simp only [turn,sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.sin_add,
    Real.Angle.sin_neg,Real.Angle.cos_neg,Real.Angle.cos_coe,
    Real.Angle.sin_coe,hC,hS]
  have hr : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · linear_combination 3*a.cos/2 * hr
  constructor
  · linear_combination -3*a.cos * hr
  · linear_combination 3*a.cos/2 * hr

theorem spread_bound {M : ℝ} (hw : p+q+r = 1)
    (hM : ∀ a, profile p q r a ^ 2 ≤ M) :
    12 + 27*spread p q r ≤ M := by
  let a : Real.Angle := ((π/18:ℝ):Real.Angle)
  have he : Correction.H a.cos a.sin = 2*√3 := by
    rw [circle_H]
    change h ((π/18:ℝ):Real.Angle) = _
    rw [h_cos, show 3*(π/18)-π/6 = 0 by ring,Real.cos_zero,mul_one]
  have hb := phase_bound (c := a.cos) (s := a.sin) a.cos_sq_add_sin_sq hw
  rw [he,show (2*√(3:ℝ))^2 = 12 by rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num] at hb
  refine hb.trans ?_
  have h₁ := hM a
  have h₂ := hM (turn a)
  have h₃ := hM (turn (turn a))
  unfold profile at h₁ h₂ h₃
  obtain ⟨t₁,t₂,t₃⟩ := turn_errors a
  obtain ⟨u₁,u₂,u₃⟩ := turn_errors (turn a)
  rw [t₁,t₂,t₃] at h₂
  rw [u₁,u₂,u₃,t₁,t₂,t₃] at h₃
  simp only [worst,sub_zero]
  rcases max_choice |mix p q r (e1 a.cos a.sin) (e2 a.cos a.sin) (e3 a.cos a.sin)|
    (max |mix p q r (e2 a.cos a.sin) (e3 a.cos a.sin) (e1 a.cos a.sin)|
      |mix p q r (e3 a.cos a.sin) (e1 a.cos a.sin) (e2 a.cos a.sin)|) with j|j
  · rw [j,sq_abs]
    exact h₁
  rw [j]
  rcases max_choice |mix p q r (e2 a.cos a.sin) (e3 a.cos a.sin) (e1 a.cos a.sin)|
      |mix p q r (e3 a.cos a.sin) (e1 a.cos a.sin) (e2 a.cos a.sin)| with k|k
  · rw [k,sq_abs]
    exact h₂
  · rw [k,sq_abs]
    exact h₃

theorem uniform (a : Real.Angle) : profile (1/3) (1/3) (1/3) a ^ 2 ≤ 12 := by
  have he : profile (1/3) (1/3) (1/3) a = Correction.H a.cos a.sin := by
    rw [← Harmonic.mean]
    unfold profile mix
    ring
  rw [he]
  exact (Correction.circle_bounds (p := a.cos) (q := a.sin) a.cos_sq_add_sin_sq).2

/-- The lower bound, its attainment, and uniqueness for fixed weights.
No cyclic maximization over placements is taken in the limsup. -/
theorem optimal_weights (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) (hw : p+q+r = 1) :
    let M := powerLimsup ν n t m N p q r
    12 + 27*spread p q r ≤ M ∧ (M = 12 ↔ p = 1/3 ∧ q = 1/3 ∧ r = 1/3) := by
  have hm' := maximum hν hi hη hu m N hm hw
  have hb := spread_bound hw (M := powerLimsup ν n t m N p q r)
    (fun a => hm'.2 ⟨a,rfl⟩)
  dsimp only
  refine ⟨hb,?_⟩
  constructor
  · intro he
    have hz : spread p q r = 0 := by linarith only [hb,he,spread_nonneg p q r]
    obtain ⟨hp,hq⟩ := spread_zero.mp hz
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨a,ha⟩ := hm'.1
    rintro ⟨rfl,rfl,rfl⟩
    exact le_antisymm (ha ▸ uniform a) (by linarith [spread_nonneg (1/3) (1/3) (1/3)])

/-- For three numbers with mean b, the largest exceeds b by at least
the square root of one eighteenth of their pairwise squared spread. -/
theorem three_peak {x y z b M : ℝ} (hb : 0 ≤ b) (hs : x+y+z = 3*b)
    (hx : x^2 ≤ M) (hy : y^2 ≤ M) (hz : z^2 ≤ M) :
    (b + √(spread x y z / 18))^2 ≤ M := by
  let m := max x (max y z)
  have hu : x ≤ m := le_max_left _ _
  have hv : y ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hw : z ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : b ≤ m := by linarith only [hu,hv,hw,hs]
  have hid : 18*(m-b)^2 - spread x y z =
      6*((m-x)*(m-y) + (m-y)*(m-z) + (m-z)*(m-x)) := by
    unfold spread
    linear_combination (12*m-2*(x+y+z+3*b))*hs
  have hp : spread x y z / 18 ≤ (m-b)^2 := by
    have hu' := sub_nonneg.mpr hu
    have hv' := sub_nonneg.mpr hv
    have hw' := sub_nonneg.mpr hw
    linarith only [hid,mul_nonneg hu' hv',mul_nonneg hv' hw',mul_nonneg hw' hu']
  have hroot := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hm,hp⟩
  have he : b + √(spread x y z / 18) ≤ m := by linarith only [hroot]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  unfold m
  rcases max_choice x (max y z) with h|h
  · rwa [h]
  rw [h]
  rcases max_choice y z with k|k
  · rwa [k]
  · rwa [k]

/-- At the positive crest of the third harmonic, simultaneous cycling
of the three entries gives a one-sided gain over their common mean. -/
theorem peak_bound {M : ℝ} (hw : p+q+r = 1)
    (hM : ∀ a, profile p q r a ^ 2 ≤ M) :
    (2*√3 + √(27*spread p q r/2))^2 ≤ M := by
  let a : Real.Angle := ((π/18:ℝ):Real.Angle)
  let x := e1 a.cos a.sin
  let y := e2 a.cos a.sin
  let z := e3 a.cos a.sin
  let u := mix p q r x y z
  let v := mix p q r y z x
  let w := mix p q r z x y
  have hc : Correction.H a.cos a.sin = 2*√3 := by
    rw [circle_H]
    change h ((π/18:ℝ):Real.Angle) = _
    rw [h_cos, show 3*(π/18)-π/6 = 0 by ring,Real.cos_zero,mul_one]
  have he : (x+y+z)/3 = 2*√3 := (Harmonic.mean a.cos a.sin).trans hc
  have hs : u+v+w = 3*(2*√3) := by
    unfold u v w mix
    linear_combination (x+y+z)*hw + 3*he
  have hd : spread u v w / 18 = 27*spread p q r/2 := by
    have h₀ := spread_mix p q r x y z
    have h₁ : spread x y z = 486 := constant_spread a.cos_sq_add_sin_sq
    rw [h₁] at h₀
    unfold u v w
    linear_combination h₀/36
  have h₂ := hM (turn a)
  have h₃ := hM (turn (turn a))
  unfold profile at h₂ h₃
  obtain ⟨t₁,t₂,t₃⟩ := turn_errors a
  obtain ⟨u₁,u₂,u₃⟩ := turn_errors (turn a)
  rw [t₁,t₂,t₃] at h₂
  rw [u₁,u₂,u₃,t₁,t₂,t₃] at h₃
  rw [← hd]
  exact three_peak (by positivity) hs (hM a) h₂ h₃

/-- Two complementary lower bounds for the same fixed-weight limsup on
any infinite arithmetic progression of integer powers. -/
theorem stronger_weights (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) (hw : p+q+r = 1) :
    let M := powerLimsup ν n t m N p q r
    12 + 27*spread p q r ≤ M ∧ (2*√3 + √(27*spread p q r/2))^2 ≤ M := by
  have hm' := maximum hν hi hη hu m N hm hw
  exact ⟨(optimal_weights hν hi hη hu m N hm hw).1,
    peak_bound hw (fun a => hm'.2 ⟨a,rfl⟩)⟩

end
end Gauss.WeightLimit
