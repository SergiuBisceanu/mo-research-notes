import Gauss.Descent
import Gauss.Limit
import Gauss.Normalized

/-!
Pass from integer rows to the simultaneous cluster sets. Entries of a
row are stored in the order (C,B,A). Every estimate is evaluated on the
same recursively computed integer power.
-/

namespace Gauss.Bridge

open Real Filter Topology Descent Limit
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))

/-- An actual power table, starting with the identity row. -/
def row (n : ℤ) (t : Triple) (j : ℕ) : Triple :=
  (fun x => mul n x t)^[j] (const 1)

theorem row_succ (n : ℤ) (t : Triple) (j : ℕ) :
    row n t (j+1) = mul n (row n t j) t :=
  Function.iterate_succ_apply' _ _ _

variable {ν : ℝ} {n : ℤ} {t : Triple}

theorem row_eval (hν : ν^3 = n) (t : Triple) (j : ℕ) :
    eval ν (row n t j) = eval ν t ^ j := by
  induction j with
  | zero => simp [row, eval, const]
  | succ j ih => rw [row_succ, eval_mul hν, ih, pow_succ]

theorem row_norm (hu : Descent.norm n t = 1) (j : ℕ) :
    Descent.norm n (row n t j) = 1 := by
  induction j with
  | zero => simp [row, Descent.norm, const]
  | succ j ih => rw [row_succ, Descent.norm_mul, ih, hu, mul_one]

theorem row_unique (hν : ν^3 = n) (hi : Irrational ν) (t : Triple) (j : ℕ)
    (x : Triple) (hx : eval ν x = eval ν t ^ j) : row n t j = x := by
  have hh : eval ν (plus (row n t j) (scale (-1) x)) = 0 := by
    rw [eval_plus, eval_scale, row_eval hν, hx]
    simp
  have h0 := eval_kernel hν hi _ hh
  ext
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.a h0
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.b h0
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.c h0

theorem upper_root : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ 0 < ζ.im := by
  refine ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide), ?_⟩
  rw [Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · norm_num
    positivity
  · norm_num
    linarith [Real.pi_pos]

def radius (η : ℝ) (j : ℕ) : ℝ := η ^ (-3 * (j:ℝ) / 2)

def phase (ν : ℝ) (ζ : ℂ) (t : Triple) (j : ℕ) : Real.Angle :=
  orbit (Phase.value ((ν:ℂ)*ζ) t.a t.b t.c).arg ((π/3:ℝ):Real.Angle) j

theorem radius_eq {ζ : ℂ} (hν : ν^3 = n) (hζ : IsPrimitiveRoot ζ 3)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) (j : ℕ) :
    radius (eval ν t) j = ‖Phase.value ((ν:ℂ)*ζ) t.a t.b t.c ^ j‖ / eval ν t ^ j := by
  let η := eval ν t
  let z := Phase.value ((ν:ℂ)*ζ) t.a t.b t.c
  have h0 : 0 < η := zero_lt_one.trans hη
  have h1 : η * ‖z‖^2 = (Descent.norm n t : ℝ) := Phase.norm_identity hν hζ t.a t.b t.c
  rw [hu, Int.cast_one] at h1
  have hh : η^j * ‖z^j‖^2 = 1 := by
    rw [norm_pow, pow_right_comm, ← mul_pow, h1, one_pow]
  change η ^ (-3*(j:ℝ)/2) = ‖z^j‖ / η^j
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← Real.rpow_mul_natCast h0.le, show -3*(j:ℝ)/2 * (↑(2:ℕ):ℝ) = -((j:ℝ)*↑(3:ℕ)) by
    push_cast; ring, Real.rpow_neg h0.le, Real.rpow_natCast_mul h0.le, Real.rpow_natCast]
  field_simp
  linear_combination -hh

theorem row_coordinates {ζ : ℂ} (hν : ν^3 = n) (hi : Irrational ν)
    (hζ : IsPrimitiveRoot ζ 3) (hz : 0 < ζ.im)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1) (j : ℕ) :
    let T := row n t j
    let ρ := radius (eval ν t) j
    let φ := phase ν ζ t j
    Correction.Coordinates ν T.c T.b T.a (eval ν t ^ j / 3) (ρ*φ.cos) (ρ*φ.sin) := by
  obtain ⟨a,b,c,he,_,hX,hY,hZ⟩ := power_coordinates (a := t.a) (b := t.b) (c := t.c)
    hν hζ hz hη j
  have hx := row_unique hν hi t j ⟨a,b,c⟩ he.symm
  have h0 : 0 < eval ν t := zero_lt_one.trans hη
  have hk : eval ν t^j / 3 ≠ 0 := by positivity
  dsimp only
  rw [hx, radius_eq hν hζ hη hu]
  let η := eval ν t
  let ρ := ‖Phase.value ((ν:ℂ)*ζ) t.a t.b t.c ^ j‖ / η^j
  let φ := phase ν ζ t j
  change η^j * X ρ φ = 3*a at hX
  change η^j * Y ρ φ = 3*b*ν at hY
  change η^j * Z ρ φ = 3*c*ν^2 at hZ
  constructor
  · change X ρ φ = (a:ℝ) / (η^j / 3)
    apply (eq_div_iff hk).mpr
    linarith only [hX]
  · change Y ρ φ = ν*b / (η^j / 3)
    apply (eq_div_iff hk).mpr
    linarith only [hY]
  · change Z ρ φ = ν^2*c / (η^j / 3)
    apply (eq_div_iff hk).mpr
    linarith only [hZ]

/-- Compactness makes a statement valid near each point of the zero
circle valid eventually along every sequence with vanishing radius. -/
theorem eventually_circle {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (φ : ℕ → Real.Angle)
    {p : ℝ × Real.Angle → Prop} (hp : ∀ a, ∀ᶠ x in 𝓝 ((0:ℝ),a), p x) :
    ∀ᶠ j in atTop, p (ρ j, φ j) := by
  by_contra hn
  have hf := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {j | ¬ p (ρ j, φ j)})
  let a := (U.map φ).lim
  have ha : Tendsto φ U (𝓝 a) := (U.map φ).le_nhds_lim
  have ht := ((hρ.mono_left (hU.trans inf_le_left)).prodMk_nhds ha).eventually (hp a)
  have he : ∀ᶠ j in (U : Filter ℕ), ¬ p (ρ j, φ j) :=
    (hU.trans inf_le_right) (show {j | ¬ p (ρ j, φ j)} ∈ 𝓟 _ from mem_principal.mpr Set.Subset.rfl)
  obtain ⟨_,h,h'⟩ := (ht.and he).exists
  exact h' h

theorem circle_H (φ : Real.Angle) : Correction.H φ.cos φ.sin = h φ := by
  have he := Correction.cubic_remainder φ.cos φ.sin
  rw [Correction.R,φ.cos_sq_add_sin_sq,Correction.J] at he
  have hg : g φ = 12*φ.cos^3-4*√3*φ.sin^3 := by
    induction φ using Real.Angle.induction_on with
    | _ x => exact g_cubic x
  rw [g] at hg
  linarith only [he,hg]

theorem polar_H (ρ : ℝ) (φ : Real.Angle) :
    Correction.H (ρ*φ.cos) (ρ*φ.sin) = ρ^3 * h φ := by
  rw [← circle_H, Correction.H, Correction.H]
  ring

theorem polar_R (ρ : ℝ) (φ : Real.Angle) :
    Correction.R (ρ*φ.cos) (ρ*φ.sin) = ρ^2 := by
  unfold Correction.R
  linear_combination ρ^2*φ.cos_sq_add_sin_sq


def mean (n : ℤ) (x : Triple) := Correction.G n x.c x.b x.a
def lambda (n : ℤ) (x : Triple) := Correction.L n x.c x.b x.a 1
def d₁ (x : Triple) : ℝ := 1 / (9 * (x.b:ℝ) * (x.a:ℝ)^2)
def d₂ (n : ℤ) (x : Triple) : ℝ := 1 / (9 * (n:ℝ) * x.c * (x.b:ℝ)^2)
def d₃ (n : ℤ) (x : Triple) : ℝ := 1 / (9 * (n:ℝ) * x.a * (x.c:ℝ)^2)
def marginal (n : ℤ) (x : Triple) := mean n x - d₁ x
def averaged (n : ℤ) (x : Triple) := mean n x * (1 - lambda n x)
def divided (n : ℤ) (x : Triple) := mean n x / (1 + lambda n x)
def error (ν ρ Q : ℝ) := (Q - ν) / (ν * ρ^3)

/-- Nonzero denominators and exact algebraic identities shared by all
three estimates and the real linear combinations of subtractions. -/
structure Regular (n : ℤ) (ν ρ : ℝ) (φ : Real.Angle) (x : Triple) : Prop where
  hv : ν ≠ 0
  hr : ρ ≠ 0
  hx : X ρ φ ≠ 0
  hy : Y ρ φ ≠ 0
  hz : Z ρ φ ≠ 0
  hp : P ρ φ ≠ 0
  hd : P ρ φ + 3*ρ^2 ≠ 0
  coeff : x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.c ≠ 0
  base : (mean n x / ν - 1) * P ρ φ = 3*ρ^2 + ρ^3*h φ
  rel : lambda n x = 3*ρ^2 / P ρ φ
  one : d₁ x / ν = lambda n x * (Z ρ φ / X ρ φ)
  two : d₂ n x / ν = lambda n x * (X ρ φ / Y ρ φ)
  three : d₃ n x / ν = lambda n x * (Y ρ φ / Z ρ φ)

variable {ρ : ℝ} {φ : Real.Angle} {x : Triple}

theorem regular_of_coordinates {k : ℝ}
    (hν : ν^3 = n) (hv : ν ≠ 0) (hk : k ≠ 0)
    (hu : Descent.norm n x = 1)
    (hc : Correction.Coordinates ν x.c x.b x.a k (ρ*φ.cos) (ρ*φ.sin))
    (hr : ρ ≠ 0) (hp : 0 < P ρ φ) : Regular n ν ρ φ x := by
  have hn : (n:ℝ) ≠ 0 := hν ▸ pow_ne_zero 3 hv
  obtain ⟨hxy,hz⟩ := mul_ne_zero_iff.mp (show X ρ φ * Y ρ φ * Z ρ φ ≠ 0 from hp.ne')
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  have ex : X ρ φ = (x.a:ℝ) / k := hc.x
  have ey : Y ρ φ = ν*x.b / k := hc.y
  have ez : Z ρ φ = ν^2*x.c / k := hc.z
  have ha : (x.a:ℝ) ≠ 0 := by intro h0; apply hx; rw [ex,h0,zero_div]
  have hb : (x.b:ℝ) ≠ 0 := by intro h0; apply hy; rw [ey,h0,mul_zero,zero_div]
  have hC : (x.c:ℝ) ≠ 0 := by intro h0; apply hz; rw [ez,h0,mul_zero,zero_div]
  have hD : (1:ℝ)^2 = (x.a:ℝ)^3 + (n:ℝ)*(x.b:ℝ)^3 + (n:ℝ)^2*(x.c:ℝ)^3 -
      3*(n:ℝ)*x.c*x.b*x.a := by
    have H := congrArg (Int.cast : ℤ → ℝ) hu
    unfold Descent.norm at H
    push_cast at H
    linear_combination -H
  refine ⟨hv,hr,hx,hy,hz,hp.ne',by positivity,
    ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hC⟩,?_,?_,?_,?_,?_⟩
  · rw [mean,hc.mean hk hν hv hC hb ha,← polar_R ρ φ,← polar_H ρ φ]
    exact Correction.uncorrected hx hy hz
  · rw [lambda,hc.relative hk hν hD,polar_R]
    rfl
  · rw [ex,ez,d₁,lambda,Correction.L,← hν]
    field_simp
  · rw [ex,ey,d₂,lambda,Correction.L]
    field_simp
  · rw [ey,ez,d₃,lambda,Correction.L]
    field_simp


theorem Regular.denominator (r : Regular n ν ρ φ x) : 1 + lambda n x ≠ 0 := by
  rw [r.rel, ← div_self r.hp, ← add_div]
  exact div_ne_zero r.hd r.hp

theorem error_eq (hv : ν ≠ 0) (ρ Q : ℝ) :
    error ν ρ Q = (Q / ν - 1) / ρ^3 := by
  rw [error,← div_div,sub_div Q ν,div_self hv]

theorem Regular.subtract (r : Regular n ν ρ φ x) {d X₀ Y₀ v : ℝ}
    (hd : d / ν = lambda n x * (Y₀ / X₀)) (hx : X₀ ≠ 0) (he : X₀ - Y₀ = ρ*v) :
    error ν ρ (mean n x - d) = (h φ + 3*v/X₀) / P ρ φ := by
  have hp := r.hp
  have hr := r.hr
  have hm := (eq_div_iff hp).mpr r.base
  rw [error_eq r.hv, sub_div (mean n x) d, sub_right_comm,hm,hd,r.rel]
  field_simp
  linear_combination 3*he

theorem Regular.errors (r : Regular n ν ρ φ x) :
    error ν ρ (marginal n x) = E ρ φ ∧
    error ν ρ (averaged n x) = F ρ φ ∧
    error ν ρ (divided n x) = S ρ φ := by
  have hp := r.hp
  have hr := r.hr
  have hd := r.hd
  have hm := sub_eq_iff_eq_add.mp ((eq_div_iff hp).mpr r.base)
  refine ⟨r.subtract r.one r.hx (by unfold X Z; ring),?_,?_⟩
  · rw [error_eq r.hv, averaged,mul_div_right_comm,hm,r.rel,F]
    field_simp
    ring
  · rw [error_eq r.hv, divided,div_right_comm,hm,r.rel,S,
      show 1+3*ρ^2/P ρ φ = (P ρ φ+3*ρ^2)/P ρ φ by rw [add_div,div_self hp]]
    field_simp
    ring

/-- An arithmetic progression of integer rows has vanishing radii,
dense angles on every tail, and eventually satisfies all exact formulas. -/
theorem progression_data (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) :
    let i := fun k : ℕ => m*k+N
    let r := fun k => radius (eval ν t) (i k)
    Tendsto r atTop (𝓝 0) ∧
    ∃ φ : ℕ → Real.Angle, (∀ a, MapClusterPt a atTop φ) ∧
      ∀ᶠ k in atTop, Regular n ν (r k) (φ k) (row n t (i k)) := by
  obtain ⟨ζ,hζ,hz⟩ := upper_root
  let i := fun k : ℕ => m*k+N
  let r := fun k => radius (eval ν t) (i k)
  let φ := fun k => phase ν ζ t (i k)
  have hs : StrictMono i := by
    intro k j h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hm)) _
  have hr : Tendsto r atTop (𝓝 0) := by
    simp only [r, radius_eq hν hζ hη hu]
    exact (radial_decay (a := t.a) (b := t.b) (c := t.c) hν hζ hη hu).comp hs.tendsto_atTop
  have ht := Phase.irrational_phase (a := t.a) (b := t.b) (c := t.c) hν hi hζ hη hu
  refine ⟨hr,φ,progression ht ((π/3:ℝ):Real.Angle) m N hm,?_⟩
  have hp : ∀ᶠ k in atTop, 0 < P (r k) (φ k) :=
    eventually_circle hr φ (p := fun s => 0 < P s.1 s.2)
      (fun a => continuous_P.continuousAt.eventually_const_lt (by simp))
  filter_upwards [hp] with k hk
  have h0 := zero_lt_one.trans hη
  refine regular_of_coordinates hν hi.ne_zero ?_ (row_norm hu (i k))
    (row_coordinates hν hi hζ hz hη hu (i k)) ?_ hk
  · positivity
  · unfold radius
    positivity

theorem clusters_congr {B : Type} [TopologicalSpace B] {u v : ℕ → B}
    (he : u =ᶠ[atTop] v) : clusters u = clusters v :=
  Set.ext fun _ => he.mapClusterPt_iff

/-- All three normalized errors, on the integer power table itself,
with their separate and simultaneous subsequential limits. -/
theorem integer_limits (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) :
    let i := fun k : ℕ => m*k+N
    let err := fun (Q : ℤ → Triple → ℝ) k =>
      error ν (radius (eval ν t) (i k)) (Q n (row n t (i k)))
    (∀ᶠ k in atTop, let x := row n t (i k)
      x.a ≠ 0 ∧ x.b ≠ 0 ∧ x.c ≠ 0 ∧ 1 + lambda n x ≠ 0) ∧
    clusters (err marginal) = Set.Icc (-12) 12 ∧
    clusters (err averaged) = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (err divided) = Set.Icc (-(2*√3)) (2*√3) ∧
    clusters (fun k => (err marginal k,err averaged k,err divided k)) =
      Set.range (fun a : Real.Angle => (g a,h a,h a)) := by
  obtain ⟨hr,φ,hφ,ht⟩ := progression_data hν hi hη hu m N hm
  have he := ht.mono fun _ hk => hk.errors.1
  have hf := ht.mono fun _ hk => hk.errors.2.1
  have hs := ht.mono fun _ hk => hk.errors.2.2
  exact ⟨ht.mono (fun _ hk => ⟨hk.coeff.1,hk.coeff.2.1,hk.coeff.2.2,hk.denominator⟩),
    (clusters_congr he).trans (E_clusters hr hφ),
    (clusters_congr hf).trans (F_clusters hr hφ),
    (clusters_congr hs).trans (S_clusters hr hφ),
    (clusters_congr (EventuallyEq.prodMk he (EventuallyEq.prodMk hf hs))).trans
      (triple_clusters hr hφ)⟩

end
end Gauss.Bridge
