import Gauss.PaperRows
import Gauss.PaperUniform

/-!
The specified nonreal embedding of ℤ[ν] and the exact identities on
every positive row. The remainder bounds have a common constant over
all phases, hence also on every table of inverse powers.
-/

namespace Gauss.PaperPowers

open Real Filter Topology Descent Bridge Limit WeightLimit
noncomputable section

def zeta : ℂ := Complex.exp (2 * π * Complex.I / 3)

theorem zeta_primitive : IsPrimitiveRoot zeta 3 := by
  simpa only [zeta,Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 3 (by decide)

theorem zeta_upper : 0 < zeta.im := by
  rw [zeta,Complex.exp_im]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · norm_num; positivity
  · norm_num; linarith [Real.pi_pos]

variable {n : ℤ} {ν : ℝ} {η : (cubicOrder ν)ˣ} {T : ℕ → Triple}

private def atZeta (ν : ℝ) (x : Triple) : ℂ :=
  Phase.value ((ν:ℂ)*zeta) x.a x.b x.c

private def sigmaAux (hν : ν^3 = n) (x : cubicOrder ν) : ℂ :=
  atZeta ν ((PaperOpening.mem_order_iff hν).mp x.property).choose

private theorem sigmaAux_eq (hν : ν^3 = n) (hi : Irrational ν) {x : cubicOrder ν}
    {t : Triple} (he : eval ν t = x.val) : sigmaAux hν x = atZeta ν t :=
  congrArg _ (PaperOpening.eval_injective hν hi
    (((PaperOpening.mem_order_iff hν).mp x.property).choose_spec.trans he.symm))

/-- The nonreal embedding sending ν to exp(2πi/3) times ν. -/
def sigma (hν : ν^3 = n) (hi : Irrational ν) : cubicOrder ν →+* ℂ where
  toFun := sigmaAux hν
  map_zero' := by
    rw [sigmaAux_eq hν hi (t := const 0) (by simp [eval,const])]
    simp [atZeta,const,Phase.value]
  map_one' := by
    rw [sigmaAux_eq hν hi (t := const 1) (by simp [eval,const])]
    simp [atZeta,const,Phase.value]
  map_add' x y := by
    obtain ⟨t,ht⟩ := (PaperOpening.mem_order_iff hν).mp x.property
    obtain ⟨u,hu⟩ := (PaperOpening.mem_order_iff hν).mp y.property
    rw [sigmaAux_eq hν hi (t := plus t u) (by rw [eval_plus,ht,hu]; rfl),
      sigmaAux_eq hν hi ht,sigmaAux_eq hν hi hu]
    simp only [atZeta,Phase.value,plus,Int.cast_add]
    ring
  map_mul' x y := by
    obtain ⟨t,ht⟩ := (PaperOpening.mem_order_iff hν).mp x.property
    obtain ⟨u,hu⟩ := (PaperOpening.mem_order_iff hν).mp y.property
    rw [sigmaAux_eq hν hi (t := mul n t u) (by rw [eval_mul hν,ht,hu]; rfl),
      sigmaAux_eq hν hi ht,sigmaAux_eq hν hi hu]
    have hc : ((ν:ℂ)*zeta)^3 = n := by
      rw [mul_pow,zeta_primitive.pow_eq_one,mul_one]
      exact_mod_cast hν
    exact (Phase.value_mul hc t.a t.b t.c u.a u.b u.c).symm

theorem sigma_root (hν : ν^3 = n) (hi : Irrational ν) :
    sigma hν hi ⟨ν,Algebra.self_mem_adjoin_singleton ℤ ν⟩ = zeta * (ν:ℂ) := by
  change sigmaAux hν _ = _
  rw [sigmaAux_eq hν hi (t := ⟨0,1,0⟩) (by simp [eval])]
  simp [atZeta,Phase.value,mul_comm]

theorem sigma_injective (hν : ν^3 = n) (hi : Irrational ν) :
    Function.Injective (sigma hν hi) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨t,ht⟩ := (PaperOpening.mem_order_iff hν).mp x.property
  change sigmaAux hν x = 0 at hx
  rw [sigmaAux_eq hν hi ht] at hx
  have hn := Phase.norm_identity hν zeta_primitive t.a t.b t.c
  unfold atZeta at hx
  rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
  have hz : t = const 0 := by
    by_contra ht'
    exact norm_ne_zero hν hi ht' (by exact_mod_cast hn.symm)
  apply Subtype.ext
  rw [← ht,hz]
  simp [eval,const]

def argument (z : ℂ) (j : ℕ) := (j:ℝ)*z.arg - π/3

theorem argument_angle (z : ℂ) (j : ℕ) :
    (argument z j : Real.Angle) = orbit z.arg ((π/3:ℝ):Real.Angle) j := by
  rw [argument,Real.Angle.coe_sub,← nsmul_eq_mul,Real.Angle.coe_nsmul]
  rfl

theorem polar_identity (e : ℝ) (z : ℂ) (j : ℕ) :
    Complex.exp (-Complex.I*π/3) * z^j / (e:ℂ)^j =
      ↑(‖z^j‖ / e^j) * Complex.exp (↑(argument z j)*Complex.I) := by
  rw [norm_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,argument]
  push_cast
  rw [show ((j:ℂ)*z.arg-π/3)*Complex.I =
    -Complex.I*π/3+(j:ℂ)*(z.arg*Complex.I) by ring,Complex.exp_add,Complex.exp_nat_mul]
  rw [show z^j = (‖z‖:ℂ)^j*Complex.exp (z.arg*Complex.I)^j by
    rw [← mul_pow,Complex.norm_mul_exp_arg_mul_I]]
  ring

/-- The arguments, including the fixed shift, fill every angle on
every progression. This is a cluster statement on every tail. -/
theorem angle_clusters (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (m N : ℕ) (hm : m ≠ 0) (a : Real.Angle) :
    MapClusterPt a atTop (fun k : ℕ =>
      (argument (sigma hν hi η.val) (m*k+N) : Real.Angle)) := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  have hz : sigma hν hi η.val = atZeta ν t := sigmaAux_eq hν hi ht
  rw [← ht] at hη
  simp only [argument_angle,hz,atZeta]
  exact progression (Phase.irrational_phase (a := t.a) (b := t.b) (c := t.c)
    hν hi zeta_primitive hη hu) _ m N hm a

theorem polar_coordinates (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (j : ℕ) :
    let x := adj n (T j)
    let e := unitValue η
    let ρ := radius e j
    let φ := argument (sigma hν hi η.val) j
    Complex.exp (-Complex.I*π/3) * sigma hν hi (η.val^j) / (e:ℂ)^j =
      (ρ:ℂ) * Complex.exp ((φ:ℂ)*Complex.I) ∧
    Correction.Coordinates ν x.c x.b x.a (e^j/3) (ρ*cos φ) (ρ*sin φ) := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  have hz : sigma hν hi η.val = atZeta ν t := sigmaAux_eq hν hi ht
  rw [← ht] at hη hT ⊢
  dsimp only
  constructor
  · rw [map_pow,polar_identity,hz,radius_eq hν zeta_primitive hη hu]
    rfl
  · rw [(inverse_transfer hν hi hu hT j).2.2.1,hz,← Real.Angle.cos_coe,← Real.Angle.sin_coe,
      argument_angle]
    exact row_coordinates hν hi zeta_primitive zeta_upper hη hu j

theorem positive_regular (hν : ν^3 = n) (hi : Irrational ν) (hv : 1 ≤ ν)
    (hη : 1 < unitValue η) (hT : InverseTable ν (unitValue η) T) {j : ℕ} (hj : 0 < j) :
    Regular n ν (radius (unitValue η) j) (argument (sigma hν hi η.val) j) (adj n (T j)) := by
  let e := unitValue η
  let ρ := radius e j
  let a := (argument (sigma hν hi η.val) j : Real.Angle)
  let x := adj n (T j)
  have he : 0 < e := zero_lt_one.trans hη
  have hp := zero_lt_one.trans_le hv
  obtain ⟨_,_,ha,hb,hc,_⟩ := all_rows hν hi hv hη hT hj
  have hr : Correction.Coordinates ν x.c x.b x.a (e^j/3) (ρ*a.cos) (ρ*a.sin) := by
    unfold a
    rw [Real.Angle.cos_coe,Real.Angle.sin_coe]
    exact (polar_coordinates hν hi hη hT j).2
  have hx : 0 < X ρ a := by
    rw [show X ρ a = (x.a:ℝ)/(e^j/3) from hr.x]
    exact div_pos (by exact_mod_cast ha) (by positivity)
  have hy : 0 < Y ρ a := by
    rw [show Y ρ a = ν*(x.b:ℝ)/(e^j/3) from hr.y]
    exact div_pos (mul_pos hp (by exact_mod_cast hb)) (by positivity)
  have hz : 0 < Z ρ a := by
    rw [show Z ρ a = ν^2*(x.c:ℝ)/(e^j/3) from hr.z]
    exact div_pos (mul_pos (by positivity) (by exact_mod_cast hc)) (by positivity)
  have hn : Descent.norm n x = 1 := by
    obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
    rw [← ht] at hT
    rw [show x = row n t j from (inverse_transfer hν hi hu hT j).2.2.1]
    exact row_norm hu j
  exact regular_of_coordinates hν hi.ne_zero (by positivity) hn hr
    (by unfold radius; positivity) (mul_pos (mul_pos hx hy) hz)

/-- The three identities before expansion. In the actual unit row
D = 1, so that d₁, d₂, d₃ are the unweighted corrections. -/
theorem identities (hν : ν^3 = n) (hi : Irrational ν) (hv : 1 ≤ ν)
    (hη : 1 < unitValue η) (hT : InverseTable ν (unitValue η) T) {j : ℕ} (hj : 0 < j) :
    let x := adj n (T j)
    let ρ := radius (unitValue η) j
    let a := (argument (sigma hν hi η.val) j : Real.Angle)
    let G := mean n x
    let d := (d₁ x + d₂ n x + d₃ n x)/3
    d = G * lambda n x ∧
    P ρ a * (G/ν - 1) = 3*ρ^2 + ρ^3*h a ∧
    P ρ a * (d₁ x/ν) = 3*ρ^2 * (Z ρ a/X ρ a) ∧
    P ρ a * (d/ν) = 3*ρ^2 * (G/ν) := by
  let x := adj n (T j)
  have r := positive_regular hν hi hv hη hT hj
  have hn : (n:ℝ) ≠ 0 := hν ▸ pow_ne_zero 3 hi.ne_zero
  have hm : (d₁ x + d₂ n x + d₃ n x)/3 = mean n x * lambda n x := by
    obtain ⟨ha,hb,hc⟩ := r.coeff
    simpa only [one_pow] using (Correction.mean_correction hn
      (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr ha) 1)
  refine ⟨hm,by rw [mul_comm]; exact r.base,?_,?_⟩
  · rw [r.one,r.rel,← mul_assoc,mul_div_cancel₀ _ r.hp]
  · rw [hm,r.rel]
    have hp := r.hp
    field_simp
    exact mul_comm _ _

theorem normalized_errors (hν : ν^3 = n) (hi : Irrational ν) (hv : 1 ≤ ν)
    (hη : 1 < unitValue η) (hT : InverseTable ν (unitValue η) T) {j : ℕ} (hj : 0 < j) :
    let ρ := radius (unitValue η) j
    let a := (argument (sigma hν hi η.val) j : Real.Angle)
    scaled ν (unitValue η) n T 1 0 0 j = E ρ a ∧
    scaled ν (unitValue η) n T (1/3) (1/3) (1/3) j = F ρ a ∧
    ∀ u v w : ℝ, u+v+w = 1 → scaled ν (unitValue η) n T u v w j = response u v w (ρ,a) := by
  have r := positive_regular hν hi hv hη hT hj
  have hn : (n:ℝ) ≠ 0 := hν ▸ pow_ne_zero 3 hi.ne_zero
  have hs (u v w : ℝ) : scaled ν (unitValue η) n T u v w j =
      error ν (radius (unitValue η) j) (estimate u v w n (adj n (T j))) := by
    obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
    rw [← ht] at hη hT ⊢
    rw [(inverse_transfer hν hi hu hT j).2.2.1,scaled_eq hν hi hη hu hT]
  refine ⟨?_,?_,fun u v w he => (hs u v w).trans (exact_response r he)⟩
  · rw [hs,estimate_first]
    exact r.errors.1
  · rw [hs,estimate_equal hn r.coeff]
    exact r.errors.2.1

theorem radius_zero (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η) :
    Tendsto (radius (unitValue η)) atTop (𝓝 0) := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  rw [← ht] at hη ⊢
  have he := funext (radius_eq hν zeta_primitive hη hu)
  rw [he]
  exact radial_decay (a := t.a) (b := t.b) (c := t.c) hν zeta_primitive hη hu

/-- Uniform first-order remainders on the actual rows, with a single
constant independent of the order, unit and phase. -/
theorem uniform_powers :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℤ} {ν : ℝ} (hν : ν^3 = n) (hi : Irrational ν), 1 ≤ ν →
    ∀ {η : (cubicOrder ν)ˣ} {T : ℕ → Triple}, 1 < unitValue η →
    InverseTable ν (unitValue η) T →
    ∀ᶠ j in atTop,
      let ρ := radius (unitValue η) j
      let φ := argument (sigma hν hi η.val) j
      |scaled ν (unitValue η) n T 1 0 0 j - J φ| ≤ C * ρ ∧
      |scaled ν (unitValue η) n T (1/3) (1/3) (1/3) j - H φ| ≤ C * ρ := by
  obtain ⟨C,hC,h⟩ := uniform_errors
  refine ⟨C,hC,?_⟩
  intro n ν hν hi hv η T hη hT
  filter_upwards [(radius_zero hν hi hη).eventually h,eventually_gt_atTop 0] with j hj hj'
  obtain ⟨hE,hF,_⟩ := normalized_errors hν hi hv hη hT hj'
  have hp := zero_lt_one.trans hη
  have hρ : 0 ≤ radius (unitValue η) j := by unfold radius; positivity
  have hb := (hj (argument (sigma hν hi η.val) j)).2.2
  rw [abs_of_nonneg hρ] at hb
  dsimp only
  rw [hE,hF,H_eq,J_eq]
  exact hb

end
end Gauss.PaperPowers
