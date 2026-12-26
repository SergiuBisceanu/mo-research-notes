import Gauss.WeightLimit
import Gauss.Reversal

/-!
The explicit trigonometric curve and the penalty on a fixed placement
of weights. Rotation is through minus one third of a turn, so that
the coordinates X,Y,Z become Y,Z,X in this order.
-/

namespace Gauss.PaperPowers

open Real Filter Topology Bridge Limit WeightLimit Harmonic Optimal
noncomputable section

def J (φ : ℝ) := 12 * cos φ ^ 3 - 4 * √3 * sin φ ^ 3
def H (φ : ℝ) := 3 * cos (3*φ) + √3 * sin (3*φ)

theorem H_eq (φ : ℝ) : H φ = h φ := by
  have he : (3:ℕ) • (φ:Real.Angle) = ((3*φ:ℝ):Real.Angle) := by
    rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
    norm_num
  rw [h,he,Real.Angle.cos_coe,Real.Angle.sin_coe]
  rfl

theorem J_eq (φ : ℝ) : J φ = g φ := (g_cubic φ).symm

theorem diagonal (φ : ℝ) (he : J φ = H φ) :
    sin φ = √3 * cos φ ∧ J φ = -24 * cos φ ^ 3 ∧ J φ ≠ 0 := by
  have h0 := he
  rw [J_eq,H_eq,g,Real.Angle.sin_coe,Real.Angle.cos_coe] at h0
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs : sin φ = √3 * cos φ := by
    apply mul_left_cancel₀ (by positivity : √(3:ℝ) ≠ 0)
    linear_combination -h0/3 - cos φ * hr
  refine ⟨hs,?_,?_⟩
  · rw [J,hs]
    linear_combination -4 * cos φ ^ 3 * ((√3)^2 + 3) * hr
  · exact fun h0 => no_common_zero φ ((J_eq φ).symm.trans h0)
      ((H_eq φ).symm.trans (he.symm.trans h0))

private theorem cosine_third : cos (2*π/3) = -1/2 := by
  rw [show 2*π/3 = π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  ring

private theorem sine_third : sin (2*π/3) = √3/2 := by
  rw [show 2*π/3 = π-π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]

theorem cycle (ρ : ℝ) (a : Real.Angle) :
    X ρ (turn a) = Y ρ a ∧ Y ρ (turn a) = Z ρ a ∧ Z ρ (turn a) = X ρ a := by
  simp only [X,Y,Z,turn,sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.sin_add,
    Real.Angle.sin_neg,Real.Angle.cos_neg,Real.Angle.cos_coe,
    Real.Angle.sin_coe,cosine_third,sine_third]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · linear_combination ρ*a.cos/2 * hr
  constructor
  · linear_combination -ρ*a.cos/2 * hr
  · ring

def phasor (ζ : ℂ) (u v w : ℝ) : ℂ := u + v*ζ + w*ζ^2
def cosineCoeff (u w : ℝ) := 9*(u-w)
def sineCoeff (u v w : ℝ) := 3*√3*(-u+2*v-w)
def firstHarmonic (u v w : ℝ) (a : Real.Angle) :=
  cosineCoeff u w * a.cos + sineCoeff u v w * a.sin
def curve (u v w : ℝ) (φ : ℝ) := H φ + 9*(u-w)*cos φ + 3*√3*(-u+2*v-w)*sin φ

variable {ζ : ℂ} {u v w : ℝ}

theorem phasor_sq (hζ : IsPrimitiveRoot ζ 3) (u v w : ℝ) :
    ‖phasor ζ u v w‖^2 = spread u v w / 2 := by
  obtain ⟨_,hr,hi⟩ := Phase.zeta_coordinates hζ
  rw [phasor,Phase.zeta_quadratic hζ,Complex.sq_norm,Complex.normSq_apply]
  simp [hr,spread]
  linear_combination (v-w)^2*hi

theorem amplitude (hζ : IsPrimitiveRoot ζ 3) (u v w : ℝ) :
    √(cosineCoeff u w ^ 2 + sineCoeff u v w ^ 2) = 6 * √3 * ‖phasor ζ u v w‖ := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  simp only [cosineCoeff,sineCoeff,mul_pow,phasor_sq hζ,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    spread]
  ring

theorem profile_eq (hs : u+v+w = 1) (a : Real.Angle) :
    profile u v w a = h a + firstHarmonic u v w a := by
  simp only [profile,mix,e1,e2,e3,circle_H,firstHarmonic,cosineCoeff,sineCoeff]
  linear_combination h a * hs

theorem curve_eq (hs : u+v+w = 1) (φ : ℝ) :
    curve u v w φ = profile u v w φ := by
  rw [profile_eq hs,curve,H_eq,firstHarmonic,Real.Angle.cos_coe,Real.Angle.sin_coe,
    cosineCoeff,sineCoeff,add_assoc]

theorem curve_first (φ : ℝ) : curve 1 0 0 φ = J φ := by
  rw [curve,J_eq,H_eq,g,Real.Angle.cos_coe,Real.Angle.sin_coe]
  ring

theorem curve_equal (φ : ℝ) : curve (1/3) (1/3) (1/3) φ = H φ := by
  rw [curve]
  ring

/-- The moment identities hold on every orbit of the three rotations,
in particular on the orbit of the maximum at π/18. -/
theorem first_moments (hζ : IsPrimitiveRoot ζ 3) (u v w : ℝ) (a : Real.Angle) :
    let l := firstHarmonic u v w
    (l a + l (turn a) + l (turn (turn a)))/3 = 0 ∧
    (l a ^ 2 + l (turn a) ^ 2 + l (turn (turn a)) ^ 2)/3 =
      (6 * √3 * ‖phasor ζ u v w‖)^2 / 2 := by
  dsimp only
  rw [← amplitude hζ,Real.sq_sqrt (by positivity)]
  unfold firstHarmonic
  generalize cosineCoeff u w = C
  generalize sineCoeff u v w = S
  simp only [turn,sub_eq_add_neg,Real.Angle.cos_add,Real.Angle.sin_add,
    Real.Angle.sin_neg,Real.Angle.cos_neg,Real.Angle.cos_coe,
    Real.Angle.sin_coe,cosine_third,sine_third]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · linear_combination -(C * a.cos + S * a.sin)/12 * hr
  · ring_nf
    rw [show (√(3:ℝ))^4 = 9 by rw [show 4 = 2*2 by decide,pow_mul,hr]; norm_num,
      show (√(3:ℝ))^3 = 3*√3 by rw [pow_succ,hr],hr]
    linear_combination (C^2+S^2)/2*a.cos_sq_add_sin_sq

theorem three_maxima :
    let a : Real.Angle := ((π/18:ℝ):Real.Angle)
    h a = 2*√3 ∧ h (turn a) = 2*√3 ∧ h (turn (turn a)) = 2*√3 ∧
      ∀ φ : ℝ, |H φ| ≤ 2*√3 := by
  dsimp only
  rw [turn_h,turn_h,turn_h,h_cos,show 3*(π/18)-π/6 = 0 by ring,Real.cos_zero,mul_one]
  exact ⟨rfl,rfl,rfl,fun φ => by rw [H_eq]; exact h_bound φ⟩

theorem peak_mean_square (hζ : IsPrimitiveRoot ζ 3) (hs : u+v+w = 1) :
    let a : Real.Angle := ((π/18:ℝ):Real.Angle)
    let f := profile u v w
    (f a ^ 2 + f (turn a) ^ 2 + f (turn (turn a)) ^ 2)/3 =
      12 + 54*‖phasor ζ u v w‖^2 := by
  let a : Real.Angle := ((π/18:ℝ):Real.Angle)
  obtain ⟨h₀,h₁,h₂,_⟩ := three_maxima
  obtain ⟨hl,hsq⟩ := first_moments hζ u v w a
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [mul_pow,mul_pow,hr] at hsq
  dsimp only
  simp only [profile_eq hs,h₀,h₁,h₂]
  unfold a at hl hsq
  linear_combination 4*√3*hl + hsq + 4*hr

/-- The locations of the positive maxima, modulo a full turn. -/
theorem peaks_exact (a : Real.Angle) :
    let b : Real.Angle := ((π/18:ℝ):Real.Angle)
    h a = 2*√3 ↔ a = b ∨ a = turn b ∨ a = turn (turn b) := by
  obtain ⟨h₀,h₁,h₂,_⟩ := three_maxima
  constructor
  · induction a using Real.Angle.induction_on with
    | _ x =>
      rw [h_cos]
      intro he
      have hc : cos (3*x-π/6) = 1 := by
        apply mul_left_cancel₀ (by positivity : 2*√(3:ℝ) ≠ 0)
        rwa [mul_one]
      obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc
      obtain ⟨k,hk⟩ : ∃ k : ℤ, n = 3*k ∨ n = 3*k-1 ∨ n = 3*k-2 :=
        ⟨(n+2)/3,by omega⟩
      have hz : (((k:ℝ)*(2*π):ℝ):Real.Angle) = 0 :=
        Real.Angle.coe_eq_zero_iff.mpr ⟨k,zsmul_eq_mul _ _⟩
      rcases hk with rfl|rfl|rfl <;> push_cast at hn
      · left
        rw [show x = π/18+(k:ℝ)*(2*π) by linarith,Real.Angle.coe_add,hz,add_zero]
      · right; left
        rw [show x = π/18-2*π/3+(k:ℝ)*(2*π) by linarith,Real.Angle.coe_add,hz,add_zero,
          Real.Angle.coe_sub]
        rfl
      · right; right
        rw [show x = π/18-2*π/3-2*π/3+(k:ℝ)*(2*π) by linarith,Real.Angle.coe_add,hz,
          add_zero,Real.Angle.coe_sub,Real.Angle.coe_sub]
        rfl
  · rintro (rfl|rfl|rfl)
    · exact h₀
    · exact h₁
    · exact h₂

private theorem peak_half {x y z A : ℝ} (hm : (x+y+z)/3 = 0)
    (hs : (x^2+y^2+z^2)/3 = A^2/2) : A/2 ≤ x ∨ A/2 ≤ y ∨ A/2 ≤ z := by
  by_contra! h
  obtain ⟨hx,hy,hz⟩ := h
  have he : (A/2-x)*(A/2-y)+(A/2-y)*(A/2-z)+(A/2-z)*(A/2-x) = 0 := by
    linear_combination 3*((x+y+z)/2-A)*hm - 3/2*hs
  have hp := sub_pos.mpr hx
  have hq := sub_pos.mpr hy
  have hr := sub_pos.mpr hz
  exact (ne_of_gt (by positivity)) he

/-- At one of the three maxima, the first harmonic gains at least
half its amplitude. No choice of placement is made after fixing a. -/
theorem peak_gain (hζ : IsPrimitiveRoot ζ 3) (u v w : ℝ) :
    ∃ a : Real.Angle, h a = 2*√3 ∧
      (6*√3*‖phasor ζ u v w‖)/2 ≤ firstHarmonic u v w a := by
  let a : Real.Angle := ((π/18:ℝ):Real.Angle)
  obtain ⟨h₀,h₁,h₂,_⟩ := three_maxima
  obtain ⟨hl,hsq⟩ := first_moments hζ u v w a
  rcases peak_half hl hsq with h|h|h
  · exact ⟨a,h₀,h⟩
  · exact ⟨turn a,h₁,h⟩
  · exact ⟨turn (turn a),h₂,h⟩

end
end Gauss.PaperPowers
