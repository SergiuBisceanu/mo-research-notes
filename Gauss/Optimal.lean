import Gauss.Descent

/-!
Two lemmas on cyclic estimates and on the lattice of integral multipliers.
All weights are real and are allowed to be negative.
-/

namespace Gauss.Optimal

noncomputable section

def mix (p q r x y z : ℝ) : ℝ := p*x + q*y + r*z

def spread (x y z : ℝ) : ℝ := (x-y)^2 + (y-z)^2 + (z-x)^2

/-- Worst absolute error over the three cyclic placements of the data. -/
def worst (p q r x y z T : ℝ) : ℝ :=
  max |mix p q r x y z - T|
    (max |mix p q r y z x - T| |mix p q r z x y - T|)

theorem spread_nonneg (x y z : ℝ) : 0 ≤ spread x y z := by
  unfold spread
  positivity

theorem spread_zero {x y z : ℝ} : spread x y z = 0 ↔ x = y ∧ y = z := by
  unfold spread
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  · rintro ⟨rfl,rfl⟩
    simp

/-- The nonconstant components multiply under cyclic convolution. -/
theorem spread_mix (p q r x y z : ℝ) :
    2 * spread (mix p q r x y z) (mix p q r y z x) (mix p q r z x y)
      = spread p q r * spread x y z := by
  unfold spread mix
  ring

private theorem mean_square (a b c T : ℝ) :
    ((a+b+c)/3-T)^2 + spread a b c/9 ≤
      (max |a-T| (max |b-T| |c-T|))^2 := by
  let m := max |a-T| (max |b-T| |c-T|)
  have h {u : ℝ} (hu : |u-T| ≤ m) : (u-T)^2 ≤ m^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have ha := h (u:=a) (le_max_left _ _)
  have hb := h (u:=b) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc := h (u:=c) (le_trans (le_max_right _ _) (le_max_right _ _))
  change _ ≤ m^2
  unfold spread
  linarith

/-- A lower bound including a penalty for departures from equal weights. -/
theorem quantitative {p q r : ℝ} (hs : p+q+r = 1) (x y z T : ℝ) :
    ((x+y+z)/3-T)^2 + spread p q r * spread x y z / 18 ≤
      worst p q r x y z T ^ 2 := by
  have h := mean_square (mix p q r x y z) (mix p q r y z x) (mix p q r z x y) T
  have hsum : mix p q r x y z + mix p q r y z x + mix p q r z x y = x+y+z := by
    unfold mix
    linear_combination (x+y+z) * hs
  rw [hsum] at h
  unfold worst
  linarith only [h, spread_mix p q r x y z]

theorem equal_weights (x y z T : ℝ) :
    worst (1/3) (1/3) (1/3) x y z T = |(x+y+z)/3-T| := by
  unfold worst mix
  ring_nf
  simp

theorem minimax {p q r : ℝ} (hs : p+q+r = 1) (x y z T : ℝ) :
    worst (1/3) (1/3) (1/3) x y z T ≤ worst p q r x y z T := by
  rw [equal_weights]
  have hw : 0 ≤ worst p q r x y z T := le_trans (abs_nonneg _) (le_max_left _ _)
  have h := quantitative hs x y z T
  have hpos := mul_nonneg (spread_nonneg p q r) (spread_nonneg x y z)
  nlinarith [sq_abs ((x+y+z)/3-T)]

/-- Equality is possible only for uniform weights or constant data. -/
theorem minimax_eq {p q r : ℝ} (hs : p+q+r = 1) (x y z T : ℝ) :
    worst p q r x y z T = worst (1/3) (1/3) (1/3) x y z T ↔
      (p = 1/3 ∧ q = 1/3 ∧ r = 1/3) ∨ (x = y ∧ y = z) := by
  constructor
  · intro he
    have h := quantitative hs x y z T
    rw [he, equal_weights, sq_abs] at h
    have hz : spread p q r * spread x y z = 0 := by
      linarith [mul_nonneg (spread_nonneg p q r) (spread_nonneg x y z)]
    rw [mul_eq_zero, spread_zero, spread_zero] at hz
    rcases hz with ⟨rfl,rfl⟩ | heq
    · left
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr heq
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · rw [equal_weights]
      have h : mix p q r x x x = (x+x+x)/3 := by
        unfold mix
        linear_combination x*hs
      simp only [worst, h, max_self]

end

open Gauss.Descent

/-- If t u = d, multiplication by t identifies the multiples of u with
the elements whose product with t is divisible by d. -/
theorem multiplier_iff {n d : ℤ} {t u : Triple} (hd : d ≠ 0)
    (hu : mul n t u = const d) (v w : Triple) :
    mul n t v = scale d w ↔ v = mul n u w := by
  constructor
  · intro hv
    apply scale_inj hd
    calc
      scale d v = mul n (const d) v := by ext <;> simp [mul, scale, const]
      _ = mul n u (mul n t v) := by
        rw [← hu]
        ext <;> simp only [mul] <;> ring
      _ = scale d (mul n u w) := by
        rw [hv]
        ext <;> simp only [mul, scale] <;> ring
  · rintro rfl
    calc
      _ = mul n (mul n t u) w := by ext <;> simp only [mul] <;> ring
      _ = _ := by rw [hu]; ext <;> simp [mul, scale, const]

/-- Monic multipliers correspond to the integral points of one affine
plane. Its defining linear functional witnesses that w is primitive. -/
theorem monic_multiplier {n d : ℤ} {t u v w : Triple} (hd : d ≠ 0)
    (hu : mul n t u = const d) (hv : mul n t v = scale d w) (hc : v.c = 1) :
    v = mul n u w ∧ dot ⟨u.c,u.b,u.a⟩ w = 1 ∧ Primitive w := by
  have he := (multiplier_iff hd hu v w).mp hv
  rw [he] at hc
  have h : dot ⟨u.c,u.b,u.a⟩ w = 1 := by
    simp only [dot, mul] at hc ⊢
    linarith
  exact ⟨he,h,⟨_,h⟩⟩

variable {n g ℓ : ℤ} {t u v v₀ : Triple}

/-- For the smaller denominator ℓ, the content of the quotient divides g. -/
theorem content_dvd (hp : Pair n t u g ℓ) {q : Triple}
    (hv : mul n t v = scale ℓ q) (hc : v.c = 1) : content q ∣ g := by
  have hd := mul_ne_zero hp.gpos.ne' hp.lne
  have he : mul n t (scale g v) = scale (g*ℓ) q := by
    calc
      _ = scale g (mul n t v) := by ext <;> simp only [scale, mul] <;> ring
      _ = _ := by rw [hv]; ext <;> simp only [scale] <;> ring
  have hm := (multiplier_iff hd hp.product _ _).mp he
  obtain ⟨y, hy⟩ := content_divides q
  refine ⟨(mul n u y).c, ?_⟩
  have h := congrArg Triple.c hm
  rw [hy] at h
  simp only [mul, scale, hc, mul_one] at h ⊢
  linear_combination h

/-- Monic members of the principal ideal uR. -/
def MonicIn (n : ℤ) (u v : Triple) : Prop := v.c = 1 ∧ ∃ w, v = mul n u w

theorem monic_exists (n : ℤ) (hu : Primitive u) : ∃ v, MonicIn n u v := by
  obtain ⟨i,hi⟩ := hu
  let w : Triple := ⟨i.c,i.b,i.a⟩
  refine ⟨mul n u w, ?_, w, rfl⟩
  simp only [mul,w,dot] at hi ⊢
  linear_combination hi

/-- The last two coordinates are dependent modulo ℓ. -/
theorem slope (hp : Pair n t u g ℓ) (hv : MonicIn n u v) : ℓ ∣ u.c*v.b-u.b := by
  obtain ⟨hc,w,rfl⟩ := hv
  refine ⟨t.b*w.c-t.c*w.b, ?_⟩
  have hb := congrArg Triple.b hp.adj_u
  have hd := congrArg Triple.c hp.adj_u
  simp only [adj, mul, scale] at hb hd hc ⊢
  linear_combination w.c*hb - w.b*hd + u.b*hc

/-- All admissible linear coefficients lie in one residue class modulo ℓ. -/
theorem slope_dvd (hp : Pair n t u g ℓ) (h₀ : MonicIn n u v₀)
    (hv : MonicIn n u v) : ℓ ∣ v.b-v₀.b := by
  obtain ⟨i,j,hij⟩ := inverse_of_last hp.prim hp.adj_u
  obtain ⟨k,hk⟩ := slope hp hv
  obtain ⟨k₀,hk₀⟩ := slope hp h₀
  refine ⟨i*(k-k₀)+j*(v.b-v₀.b), ?_⟩
  linear_combination i*hk - i*hk₀ - (v.b-v₀.b)*hij

/-- In R/gR, multiplying t by ν is scalar multiplication by h. -/
theorem shear (hp : Pair n t u g ℓ) (ht : Primitive t) :
    ∃ (h : ℤ) (r : Triple), mul n t ⟨-h,1,0⟩ = scale g r := by
  obtain ⟨i,j,hij⟩ := inverse_of_last ht hp.adj_t
  refine ⟨i*t.b, ⟨i*u.b+j*n*t.c, -i*u.c+j*t.a, j*t.b⟩, ?_⟩
  have hb := congrArg Triple.b hp.adj_t
  have hc := congrArg Triple.c hp.adj_t
  simp only [adj, scale] at hb hc
  ext <;> simp only [mul, scale]
  · linear_combination i*hb - n*t.c*hij
  · linear_combination -i*hc - t.a*hij
  · linear_combination -t.b*hij

/-- Translation by jℓ(ν−h) + kgℓ. -/
def shift (v₀ : Triple) (g ℓ h j k : ℤ) : Triple :=
  ⟨v₀.a-ℓ*h*j+g*ℓ*k, v₀.b+ℓ*j, 1⟩

theorem shift_monic (hp : Pair n t u g ℓ) (h₀ : MonicIn n u v₀)
    {h : ℤ} {r : Triple} (hr : mul n t ⟨-h,1,0⟩ = scale g r) (j k : ℤ) :
    MonicIn n u (shift v₀ g ℓ h j k) := by
  obtain ⟨hc,w,hw⟩ := h₀
  have hm := multiplier_iff (mul_ne_zero hp.gpos.ne' hp.lne) hp.product
  refine ⟨rfl,plus w (plus (scale j r) (scale k t)), (hm _ _).mp ?_⟩
  calc
    _ = plus (mul n t v₀)
          (plus (scale (ℓ*j) (mul n t ⟨-h,1,0⟩)) (scale (g*ℓ*k) t)) := by
      ext <;> simp only [shift, plus, scale, mul, hc] <;> ring
    _ = _ := by
      rw [hr,(hm _ _).mpr hw]
      ext <;> simp only [scale, plus] <;> ring

/-- Two monic multipliers with the same slope differ by a multiple of gℓ. -/
theorem intercept_dvd (hp : Pair n t u g ℓ) (ht : Primitive t)
    (h₀ : MonicIn n u v₀) (hv : MonicIn n u v) (hb : v.b = v₀.b) :
    g*ℓ ∣ v.a-v₀.a := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨hc₀,w₀,hw₀⟩ := h₀
  obtain ⟨hc,w,hw⟩ := hv
  have hm := multiplier_iff (mul_ne_zero hp.gpos.ne' hp.lne) hp.product
  have h := congrArg (dot i) ((hm _ _).mpr hw)
  have h₀ := congrArg (dot i) ((hm _ _).mpr hw₀)
  rw [dot_scale] at h h₀
  refine ⟨dot i w-dot i w₀, ?_⟩
  simp only [dot, mul, hc, hc₀, hb] at h h₀ hi ⊢
  linear_combination h-h₀-(v.a-v₀.a)*hi

/-- The full monic multiplier lattice in (constant, linear) coordinates
is a translate of the lattice with basis (gℓ,0), (−ℓh,ℓ). -/
theorem affine_lattice (hp : Pair n t u g ℓ) (ht : Primitive t)
    (h₀ : MonicIn n u v₀) {h : ℤ} {r : Triple}
    (hr : mul n t ⟨-h,1,0⟩ = scale g r) (v : Triple) :
    MonicIn n u v ↔ ∃ j k : ℤ, v = shift v₀ g ℓ h j k := by
  constructor
  · intro hv
    obtain ⟨j,hj⟩ := slope_dvd hp h₀ hv
    have hb : v.b = (shift v₀ g ℓ h j 0).b := by simp only [shift]; linarith
    obtain ⟨k,hk⟩ := intercept_dvd hp ht (shift_monic hp h₀ hr j 0) hv hb
    refine ⟨j,k,Triple.ext ?_ hb hv.1⟩
    simp only [shift] at hk ⊢
    linarith
  · rintro ⟨j,k,rfl⟩
    exact shift_monic hp h₀ hr j k

end Gauss.Optimal
