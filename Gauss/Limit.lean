import Gauss.Phase

/-!
Cluster sets of the two normalized errors. The angular variable lies on
the actual quotient circle. A compactness argument treats both errors
at once and keeps track of which limits can occur simultaneously.
-/

namespace Gauss.Limit

open Real Filter Topology

noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))

def clusters {B : Type} [TopologicalSpace B] (u : ℕ → B) : Set B :=
  {b | MapClusterPt b atTop u}

/-- Every phase occurs as a limit along a tail of an irrational rotation. -/
theorem rotation {θ : ℝ} (hθ : Irrational (θ/(2*π))) (δ x : Real.Angle) :
    MapClusterPt x atTop (fun k : ℕ => k • (θ:Real.Angle) - δ) := by
  have hd : DenseRange (fun k : ℤ => k • (θ:Real.Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hθ
  have hm : MapClusterPt (x+δ) atTop (fun k : ℕ => k • (θ:Real.Angle)) :=
    ((mapClusterPt_atTop_nsmul_tfae (x+δ) (θ:Real.Angle)).out 0 3).mpr (hd _)
  have hc : ContinuousAt (fun z : Real.Angle => z - δ) (x+δ) := by fun_prop
  simpa only [Function.comp_def, add_sub_cancel_right] using hm.continuousAt_comp hc

/-- A parameter tends to zero while the phase comes arbitrarily close
to every point of the circle. Only continuity at radius zero is used. -/
theorem compact_image {B : Type} [TopologicalSpace B] [T2Space B]
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {φ : ℕ → Real.Angle}
    (hφ : ∀ a, MapClusterPt a atTop φ) (G : ℝ × Real.Angle → B)
    (hG : ∀ a, ContinuousAt G (0,a)) :
    clusters (fun k => G (ρ k, φ k)) = Set.range (fun a => G (0,a)) := by
  ext b
  constructor
  · intro hb
    obtain ⟨U,hU,hb'⟩ := mapClusterPt_iff_ultrafilter.mp hb
    let a := (U.map φ).lim
    have ha : Tendsto φ U (𝓝 a) := (U.map φ).le_nhds_lim
    have ht := (hG a).tendsto.comp ((hρ.mono_left hU).prodMk_nhds ha)
    exact ⟨a,tendsto_nhds_unique ht hb'⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨U,hU,ha⟩ := mapClusterPt_iff_ultrafilter.mp (hφ a)
    exact mapClusterPt_iff_ultrafilter.mpr
      ⟨U,hU,(hG a).tendsto.comp ((hρ.mono_left hU).prodMk_nhds ha)⟩

def X (ρ : ℝ) (φ : Real.Angle) := 1 + ρ * φ.cos - √3 * (ρ * φ.sin)
def Y (ρ : ℝ) (φ : Real.Angle) := 1 + ρ * φ.cos + √3 * (ρ * φ.sin)
def Z (ρ : ℝ) (φ : Real.Angle) := 1 - 2 * (ρ * φ.cos)
def P (ρ : ℝ) (φ : Real.Angle) := X ρ φ * Y ρ φ * Z ρ φ
def h (φ : Real.Angle) := 3 * ((3:ℕ) • φ).cos + √3 * ((3:ℕ) • φ).sin
def g (φ : Real.Angle) := h φ + 3 * (3 * φ.cos - √3 * φ.sin)

def E (ρ : ℝ) (φ : Real.Angle) :=
  (h φ + 3 * (3 * φ.cos - √3 * φ.sin) / X ρ φ) / P ρ φ
def F (ρ : ℝ) (φ : Real.Angle) :=
  (h φ - 3 * ρ * (3 + ρ * h φ) / P ρ φ) / P ρ φ

@[simp] theorem X_zero (φ : Real.Angle) : X 0 φ = 1 := by simp [X]
@[simp] theorem P_zero (φ : Real.Angle) : P 0 φ = 1 := by simp [P,Y,Z]
@[simp] theorem E_zero (φ : Real.Angle) : E 0 φ = g φ := by simp [E,g]
@[simp] theorem F_zero (φ : Real.Angle) : F 0 φ = h φ := by simp [F]

attribute [local fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin

@[fun_prop] theorem continuous_h : Continuous h := by
  unfold h
  fun_prop

@[fun_prop] theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

@[fun_prop] theorem continuous_X : Continuous (fun t : ℝ × Real.Angle => X t.1 t.2) := by
  unfold X
  fun_prop

@[fun_prop] theorem continuous_P : Continuous (fun t : ℝ × Real.Angle => P t.1 t.2) := by
  unfold P X Y Z
  fun_prop

theorem E_cont (a : Real.Angle) :
    ContinuousAt (fun t : ℝ × Real.Angle => E t.1 t.2) (0,a) := by
  unfold E
  fun_prop (disch := simp)

theorem F_cont (a : Real.Angle) :
    ContinuousAt (fun t : ℝ × Real.Angle => F t.1 t.2) (0,a) := by
  unfold F
  fun_prop (disch := simp)

theorem h_cos (x : ℝ) : h x = 2*√3 * cos (3*x - π/6) := by
  have he : (3:ℕ) • (x : Real.Angle) = ((3*x:ℝ):Real.Angle) := by
    rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
    norm_num
  rw [h,he,Real.Angle.cos_coe, Real.Angle.sin_coe,Real.cos_sub,Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  linear_combination -cos (3*x) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem g_cubic (x : ℝ) : g x = 12*cos x^3 - 4*√3*sin x^3 := by
  have he : (3:ℕ) • (x : Real.Angle) = ((3*x:ℝ):Real.Angle) := by
    rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
    norm_num
  rw [g,h,he,Real.Angle.cos_coe,Real.Angle.sin_coe, Real.Angle.cos_coe, Real.Angle.sin_coe,
    Real.cos_three_mul,Real.sin_three_mul]
  ring

theorem h_bound (x : ℝ) : |h x| ≤ 2*√3 := by
  rw [h_cos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*√(3:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

theorem g_bound (x : ℝ) : |g x| ≤ 12 := by
  rw [g_cubic]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<12),
    abs_of_pos (by positivity : (0:ℝ)<4*√3), abs_pow,abs_pow]
  have hc : |cos x|^3 ≤ cos x^2 := by
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hs : |sin x|^3 ≤ sin x^2 := by
    rw [pow_succ, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
  have hr : 4*√(3:ℝ) ≤ 12 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [Real.sin_sq_add_cos_sq x, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ |sin x|^3)]

theorem full_range {f : Real.Angle → ℝ} (hf : Continuous f) {B : ℝ} (a b : ℝ)
    (hb : ∀ x : ℝ, |f x| ≤ B) (ha : f a = -B) (hc : f b = B) :
    Set.range f = Set.Icc (-B) B := by
  apply Set.Subset.antisymm
  · rintro _ ⟨φ, rfl⟩
    induction φ using Real.Angle.induction_on with
    | _ x => exact abs_le.mp (hb x)
  · have H := intermediate_value_univ a b (hf.comp Real.Angle.continuous_coe)
    simp only [Function.comp_apply,ha,hc] at H
    exact H.trans (Set.range_comp_subset_range ..)

theorem range_g : Set.range g = Set.Icc (-12) 12 := by
  apply full_range continuous_g π 0 g_bound
  · rw [g_cubic]
    norm_num
  · rw [g_cubic]
    norm_num

theorem range_h : Set.range h = Set.Icc (-(2*√3)) (2*√3) := by
  apply full_range continuous_h (7*π/18) (π/18) h_bound
  · rw [h_cos, show 3*(7*π/18)-π/6 = π by ring,Real.cos_pi]
    ring
  · rw [h_cos, show 3*(π/18)-π/6 = 0 by ring,Real.cos_zero,mul_one]

/-- The arithmetic progression m*k+N includes every tail (m=1).
The initial shift δ is arbitrary, in particular π/3. -/
def orbit (θ : ℝ) (δ : Real.Angle) (k : ℕ) : Real.Angle := k • (θ:Real.Angle) - δ

theorem progression {θ : ℝ} (hθ : Irrational (θ/(2*π))) (δ : Real.Angle)
    (m N : ℕ) (hm : m ≠ 0) (a : Real.Angle) :
    MapClusterPt a atTop (fun k : ℕ => orbit θ δ (m*k+N)) := by
  have hi : Irrational ((m*θ)/(2*π)) := by
    rw [mul_div_assoc]
    exact hθ.natCast_mul hm
  have hh := rotation hi (δ - N • (θ:Real.Angle)) a
  have he : (fun k : ℕ => orbit θ δ (m*k+N)) =
      (fun k : ℕ => k • ((m*θ:ℝ):Real.Angle) - (δ - N • (θ:Real.Angle))) := by
    funext k
    unfold orbit
    rw [Real.Angle.natCast_mul_eq_nsmul,add_smul,←mul_smul,mul_comm m]
    abel
  rw [he]
  exact hh

variable {ρ : ℕ → ℝ} {φ : ℕ → Real.Angle}

theorem E_clusters (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ a, MapClusterPt a atTop φ) :
    clusters (fun k => E (ρ k) (φ k)) = Set.Icc (-12) 12 := by
  simpa only [E_zero,range_g] using compact_image hρ hφ
    (fun t => E t.1 t.2) E_cont

theorem F_clusters (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ a, MapClusterPt a atTop φ) :
    clusters (fun k => F (ρ k) (φ k)) = Set.Icc (-(2*√3)) (2*√3) := by
  simpa only [F_zero,range_h] using compact_image hρ hφ
    (fun t => F t.1 t.2) F_cont

theorem joint_clusters (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ a, MapClusterPt a atTop φ) :
    clusters (fun k => (E (ρ k) (φ k), F (ρ k) (φ k))) =
      Set.range (fun a : Real.Angle => (g a,h a)) := by
  simpa only [E_zero,F_zero] using compact_image hρ hφ
    (fun t => (E t.1 t.2,F t.1 t.2)) (fun a => (E_cont a).prodMk_nhds (F_cont a))

/-- The joint limit curve and its two projections on every infinite
arithmetic progression. -/
theorem error_limits {θ : ℝ} (hθ : Irrational (θ/(2*π))) (δ : Real.Angle)
    (hρ : Tendsto ρ atTop (𝓝 0)) (m N : ℕ) (hm : m ≠ 0) :
    let i := fun k : ℕ => m*k+N
    let u := fun k => E (ρ (i k)) (orbit θ δ (i k))
    let v := fun k => F (ρ (i k)) (orbit θ δ (i k))
    clusters u = Set.Icc (-12) 12 ∧
    clusters v = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (fun k => (u k,v k)) = Set.range (fun a : Real.Angle => (g a,h a)) := by
  have hs : StrictMono (fun k : ℕ => m*k+N) := by
    intro k j h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hm)) _
  have hr := hρ.comp hs.tendsto_atTop
  have hp := progression hθ δ m N hm
  exact ⟨E_clusters hr hp,F_clusters hr hp,joint_clusters hr hp⟩

/-- Direct specialization to the nonreal conjugate of a cubic unit
and the phase shift in the correction formula. -/
theorem unit_limits {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < Phase.value ν a b c) (hu : Phase.norm n a b c = 1)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    let θ := (Phase.value ((ν:ℂ)*ζ) a b c).arg
    let φ := orbit θ ((π/3:ℝ):Real.Angle)
    clusters (fun k => E (ρ k) (φ k)) = Set.Icc (-12) 12 ∧
    clusters (fun k => F (ρ k) (φ k)) = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (fun k => (E (ρ k) (φ k),F (ρ k) (φ k))) =
      Set.range (fun a : Real.Angle => (g a,h a)) := by
  have hp := rotation (Phase.irrational_phase hν hi hζ hη hu) ((π/3:ℝ):Real.Angle)
  exact ⟨E_clusters hρ hp,F_clusters hρ hp,joint_clusters hρ hp⟩

/-- The rescaled estimator has the same limit as the averaged one
along each convergent phase sequence. -/
def S (ρ : ℝ) (φ : Real.Angle) := h φ / (P ρ φ + 3*ρ^2)

@[simp] theorem S_zero (φ : Real.Angle) : S 0 φ = h φ := by simp [S]

theorem S_cont (a : Real.Angle) :
    ContinuousAt (fun t : ℝ × Real.Angle => S t.1 t.2) (0,a) := by
  unfold S
  fun_prop (disch := simp)

theorem S_clusters (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ a, MapClusterPt a atTop φ) :
    clusters (fun k => S (ρ k) (φ k)) = Set.Icc (-(2*√3)) (2*√3) := by
  simpa only [S_zero,range_h] using compact_image hρ hφ
    (fun t => S t.1 t.2) S_cont

theorem triple_clusters (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ a, MapClusterPt a atTop φ) :
    clusters (fun k => (E (ρ k) (φ k), F (ρ k) (φ k), S (ρ k) (φ k))) =
      Set.range (fun a : Real.Angle => (g a,h a,h a)) := by
  simpa only [E_zero,F_zero,S_zero] using compact_image hρ hφ
    (fun t => (E t.1 t.2,F t.1 t.2,S t.1 t.2))
    (fun a => (E_cont a).prodMk_nhds ((F_cont a).prodMk_nhds (S_cont a)))

/-- The ratio of the two archimedean sizes along the powers tends to zero. -/
theorem radial_decay {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < Phase.value ν a b c) (hu : Phase.norm n a b c = 1) :
    Tendsto (fun k : ℕ =>
      ‖Phase.value ((ν:ℂ)*ζ) a b c ^ k‖ / Phase.value ν a b c ^ k) atTop (𝓝 0) := by
  have H := Phase.norm_identity hν hζ a b c
  rw [hu, Int.cast_one] at H
  have hs : ‖Phase.value ((ν:ℂ)*ζ) a b c‖ < 1 := by
    by_contra! h
    have hh := one_le_pow₀ h (n:=2)
    nlinarith
  have hp := zero_lt_one.trans hη
  simp_rw [norm_pow,← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (norm_nonneg _) hp.le) ((div_lt_one hp).mpr (hs.trans hη))

/-- The three simultaneous limits for units, with the actual radial
sequence and every positive-step arithmetic progression. -/
theorem along_powers {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hi : Irrational ν) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < Phase.value ν a b c) (hu : Phase.norm n a b c = 1)
    (m N : ℕ) (hm : m ≠ 0) :
    let η := Phase.value ν a b c
    let z := Phase.value ((ν:ℂ)*ζ) a b c
    let φ := fun k : ℕ => orbit z.arg ((π/3:ℝ):Real.Angle) (m*k+N)
    let ρ := fun k : ℕ => ‖z^(m*k+N)‖ / η^(m*k+N)
    clusters (fun k => E (ρ k) (φ k)) = Set.Icc (-12) 12 ∧
    clusters (fun k => F (ρ k) (φ k)) = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (fun k => S (ρ k) (φ k)) = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (fun k => (E (ρ k) (φ k),F (ρ k) (φ k),S (ρ k) (φ k))) =
      Set.range (fun a : Real.Angle => (g a,h a,h a)) := by
  have hs : StrictMono (fun k : ℕ => m*k+N) := by
    intro k j h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hm)) _
  have hr := (radial_decay hν hζ hη hu).comp hs.tendsto_atTop
  have hp := progression (Phase.irrational_phase hν hi hζ hη hu)
    ((π/3:ℝ):Real.Angle) m N hm
  exact ⟨E_clusters hr hp,F_clusters hr hp,S_clusters hr hp,triple_clusters hr hp⟩

/-- Rotation by π/3 inverts the three embeddings in the order X,Y,Z. -/
theorem inverse_polar {V : ℝ} (hV : V ≠ 0) (z : ℂ) :
    let ρ := ‖z‖ / V
    let φ := (z.arg:Real.Angle) - ((π/3:ℝ):Real.Angle)
    V * X ρ φ = V + 2*z.re ∧
    V * Y ρ φ = V - z.re + √3*z.im ∧
    V * Z ρ φ = V - z.re - √3*z.im := by
  dsimp only [X,Y,Z]
  rw [← Real.Angle.coe_sub,Real.Angle.cos_coe,Real.Angle.sin_coe,
    Real.cos_sub,Real.sin_sub,Real.cos_pi_div_three, Real.sin_pi_div_three,
    ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · field_simp
    ring_nf
    rw [hs]
    ring
  constructor
  · field_simp
    ring_nf
    rw [hs]
    ring
  · field_simp
    ring

/-- At the upper nonreal embedding, X,Y,Z are the normalized integer
coefficients of the very same power, in the real power basis. -/
theorem power_coordinates {ν : ℝ} {ζ : ℂ} {n a b c : ℤ}
    (hν : ν^3 = n) (hζ : IsPrimitiveRoot ζ 3) (hz : 0 < ζ.im)
    (hη : 1 < Phase.value ν a b c) (k : ℕ) :
    let η := Phase.value ν a b c
    let z := Phase.value ((ν:ℂ)*ζ) a b c
    let φ := orbit z.arg ((π/3:ℝ):Real.Angle) k
    let ρ := ‖z^k‖ / η^k
    ∃ d e f : ℤ, η^k = Phase.value ν d e f ∧
      z^k = Phase.value ((ν:ℂ)*ζ) d e f ∧
      η^k * X ρ φ = 3*d ∧ η^k * Y ρ φ = 3*e*ν ∧ η^k * Z ρ φ = 3*f*ν^2 := by
  let η := Phase.value ν a b c
  let z := Phase.value ((ν:ℂ)*ζ) a b c
  have hh : ((ν:ℂ)*ζ)^3 = n := by
    rw [mul_pow, hζ.pow_eq_one, mul_one]
    exact_mod_cast hν
  obtain ⟨d,e,f,hr,hc⟩ := Phase.power_basis hν hh a b c k
  refine ⟨d,e,f,hr,hc,?_⟩
  have H := inverse_polar (V := η^k) (pow_ne_zero _ (zero_lt_one.trans hη).ne') (z^k)
  dsimp only at H
  rw [Complex.arg_pow_coe_angle] at H
  obtain ⟨hX,hY,hZ⟩ := H
  have hs : ζ.im = √3/2 := by
    nlinarith [(Phase.zeta_coordinates hζ).2.2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_nonneg 3]
  have he : z^k = Phase.value ((ν:ℂ)*ζ) d e f := hc
  have he' : η^k = Phase.value ν d e f := hr
  have h₁ := (Phase.coordinates hζ ν d e f).1
  have h₂ := (Phase.coordinates hζ ν d e f).2
  rw [← he] at h₁ h₂
  rw [hs] at h₂
  dsimp only [Phase.value] at he'
  have him : √3 * (z^k).im = 3/2*(e*ν-f*ν^2) := by
    rw [h₂]
    linear_combination ((e:ℝ)*ν-f*ν^2)/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  exact ⟨hX.trans (by linarith only [he',h₁]), hY.trans (by linarith only [he',h₁,him]),
    hZ.trans (by linarith only [he',h₁,him])⟩

end
end Gauss.Limit
