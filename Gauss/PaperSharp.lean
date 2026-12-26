import Gauss.PaperPowers

/-!
Sharpness of the linear penalty. At every unequal placement the
inequality is strict. Nevertheless, its slope cannot be increased
uniformly, even infinitesimally near the equal placement.
-/

namespace Gauss.PaperPowers
open Real Filter Topology Limit
noncomputable section

variable {ζ : ℂ} {u v w L : ℝ}

theorem phasor_zero_iff (hζ : IsPrimitiveRoot ζ 3) (hs : u+v+w = 1) :
    phasor ζ u v w = 0 ↔ u = 1/3 ∧ v = 1/3 ∧ w = 1/3 := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,phasor_sq hζ,div_eq_zero_iff,
    or_iff_left (by norm_num : (2:ℝ) ≠ 0),Optimal.spread_zero]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩

private theorem peak_close (θ : ℝ) :
    ∃ b : ℝ, H b = 2*√3 ∧ |b-θ| ≤ π/3 := by
  let t := (θ-π/18+π/3)/(2*π/3)
  let k := ⌊t⌋
  have hp : (0:ℝ) < 2*π/3 := by positivity
  have hl := (le_div_iff₀ hp).mp (show (k:ℝ) ≤ (θ-π/18+π/3)/(2*π/3) from Int.floor_le t)
  have hu := (div_lt_iff₀ hp).mp (show (θ-π/18+π/3)/(2*π/3) < (k:ℝ)+1 from Int.lt_floor_add_one t)
  refine ⟨π/18+k*(2*π/3),?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [H_eq,h_cos,(Real.cos_eq_one_iff _).mpr ⟨k,by ring⟩,mul_one]

/-- At least one of the three maxima lies within π/3 of the crest of
the first harmonic, including the case of zero amplitude. -/
theorem nearest_peak (hζ : IsPrimitiveRoot ζ 3) (u v w : ℝ) :
    let A := 6*√3*‖phasor ζ u v w‖
    ∃ θ b : ℝ, (∀ φ : ℝ, firstHarmonic u v w φ = A*cos (φ-θ)) ∧
      H b = 2*√3 ∧ |b-θ| ≤ π/3 ∧ A/2 ≤ firstHarmonic u v w b := by
  let z : ℂ := ⟨cosineCoeff u w,sineCoeff u v w⟩
  have hz : ‖z‖ = 6*√3*‖phasor ζ u v w‖ := by
    rw [← amplitude hζ,← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm,Complex.normSq_apply]
    simp [z,sq]
  have hf (φ : ℝ) : firstHarmonic u v w φ = 6*√3*‖phasor ζ u v w‖ * cos (φ-z.arg) := by
    rw [firstHarmonic,Real.Angle.cos_coe,Real.Angle.sin_coe,← hz,Real.cos_sub,mul_add,
      mul_left_comm ‖z‖,mul_left_comm ‖z‖,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  obtain ⟨b,hb,hd⟩ := peak_close z.arg
  refine ⟨z.arg,b,hf,hb,hd,?_⟩
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hd
  rw [Real.cos_abs,Real.cos_pi_div_three] at h
  rw [hf]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 6*√3*‖phasor ζ u v w‖)

private theorem first_deriv {x C S : ℝ} {D : ℝ → ℝ} (hd : DifferentiableAt ℝ D x)
    (h₁ : ∀ t, D t ≤ D x)
    (h₂ : ∀ t, D t + C*cos t + S*sin t ≤ D x + C*cos x + S*sin x) :
    (C*cos x + S*sin x)^2 = C^2 + S^2 := by
  have hm : IsLocalMax D x := Eventually.of_forall h₁
  have hf : IsLocalMax (fun t => D t + C*cos t + S*sin t) x := Eventually.of_forall h₂
  have h₀ := hm.hasDerivAt_eq_zero hd.hasDerivAt
  have h := hf.hasDerivAt_eq_zero
    ((hd.hasDerivAt.add ((Real.hasDerivAt_cos x).const_mul C)).add
      ((Real.hasDerivAt_sin x).const_mul S))
  rw [h₀,zero_add] at h
  linear_combination (C^2+S^2)*Real.sin_sq_add_cos_sq x - (C*(-sin x)+S*cos x)*h

/-- The linear bound is strict for every nonzero harmonic. Otherwise
a maximum of h would also be a critical point of the first harmonic
at only half its amplitude. -/
theorem strict_penalty (hζ : IsPrimitiveRoot ζ 3)
    (hL : ∀ φ : ℝ, |curve u v w φ| ≤ L) (hp : phasor ζ u v w ≠ 0) :
    2*√3 + 3*√3*‖phasor ζ u v w‖ < L := by
  obtain ⟨a,ha,hg⟩ := peak_gain hζ u v w
  let x := a.toReal
  let C := cosineCoeff u w
  let S := sineCoeff u v w
  have hx : H x = 2*√3 := by rw [H_eq,show (x:Real.Angle) = a from a.coe_toReal,ha]
  have hx' : C*cos x + S*sin x = firstHarmonic u v w a := by
    rw [← Real.Angle.cos_coe,← Real.Angle.sin_coe,show (x:Real.Angle) = a from a.coe_toReal]
    rfl
  have hmax (t : ℝ) : H t ≤ H x := by rw [hx,H_eq]; exact (le_abs_self _).trans (h_bound t)
  have hc (t : ℝ) : H t + C*cos t + S*sin t ≤ L := (le_abs_self _).trans (hL t)
  by_contra! h
  have hq : C*cos x + S*sin x = 3*√3*‖phasor ζ u v w‖ := by
    rw [← hx'] at hg
    linarith only [hg,h,hx,hc x]
  have hmax' (t : ℝ) : H t + C*cos t + S*sin t ≤ H x + C*cos x + S*sin x := by
    linarith only [hc t,h,hx,hq]
  have he := first_deriv (by unfold H; fun_prop) hmax hmax'
  have he' : C^2+S^2 = (6*√3*‖phasor ζ u v w‖)^2 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mp (amplitude hζ u v w)
  rw [hq,he'] at he
  have hpos : 0 < 3*√3*‖phasor ζ u v w‖ := by positivity
  rw [show 6*√3*‖phasor ζ u v w‖ = 2*(3*√3*‖phasor ζ u v w‖) by ring] at he
  nlinarith only [he,hpos]

private theorem cubic_upper {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ 1) :
    4*x^3-3*x-3*r*x ≤ 1+3*r/2+3*r^2/8 := by
  apply sub_nonneg.mp
  by_cases h : 0 ≤ 2*x+1
  · rw [show 1+3*r/2+3*r^2/8-(4*x^3-3*x-3*r*x) =
      (1-x)*(2*x+1)^2+3*r/2*(2*x+1)+3*r^2/8 by ring]
    have := sub_nonneg.mpr hx
    positivity
  · rw [show 1+3*r/2+3*r^2/8-(4*x^3-3*x-3*r*x) =
      (-x-1/2)*(2*x+1)^2+3/2*(2*x+1+r/2)^2 by ring]
    have : 0 ≤ -x-1/2 := by linarith
    positivity

private theorem cubic_abs {r x : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ 1) :
    |4*x^3-3*x-3*r*x| ≤ 1+3*r/2+3*r^2/8 := by
  exact abs_le.mpr ⟨by linarith only [cubic_upper hr (x := -x) (by linarith [(abs_le.mp hx).1])],
    cubic_upper hr (abs_le.mp hx).2⟩

/-- A direction tangent to the lower bound. Center the phase at π/18
and take the first harmonic to be −6√3 r cos(φ−π/18). -/
theorem tangent_family (hζ : IsPrimitiveRoot ζ 3) {r : ℝ} (hr : 0 ≤ r) :
    ∃ u v w : ℝ, u+v+w = 1 ∧ ‖phasor ζ u v w‖ = r ∧
      ∀ φ : ℝ, |curve u v w φ| ≤ 2*√3 + 3*√3*r + 3*√3*r^2/4 := by
  let a := π/18
  let u := (1+r*sin a-√3*r*cos a)/3
  let v := (1-2*r*sin a)/3
  let w := (1+r*sin a+√3*r*cos a)/3
  have hc : 9*(u-w) = -6*√3*r*cos a := by unfold u w; ring
  have hs : 3*√3*(-u+2*v-w) = -6*√3*r*sin a := by unfold u v w; ring
  refine ⟨u,v,w,by unfold u v w; ring,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [phasor_sq hζ]
    unfold Optimal.spread u v w
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    linear_combination r^2*Real.sin_sq_add_cos_sq a + r^2*cos a^2/3*hh
  intro φ
  let x := cos (φ-a)
  have he : curve u v w φ = 2*√3*(4*x^3-3*x-3*r*x) := by
    rw [curve,hc,hs,H_eq,h_cos,show 3*φ-π/6 = 3*(φ-a) by unfold a; ring,Real.cos_three_mul]
    unfold x
    rw [Real.cos_sub]
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*√(3:ℝ))]
  refine (mul_le_mul_of_nonneg_left (cubic_abs hr (Real.abs_cos_le_one _))
    (by positivity : 0 ≤ 2*√(3:ℝ))).trans_eq ?_
  ring

variable {n : ℤ} {ν : ℝ} {η : (cubicOrder ν)ˣ} {T : ℕ → Descent.Triple}

/-- Every increase of the slope fails arbitrarily close to the equal
placement, with distance measured by the modulus of the phasor. -/
theorem local_sharp (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) {ε B : ℝ} (hε : 0 < ε) (hB : 3*√3 < B) :
    ∃ u v w : ℝ, u+v+w = 1 ∧ 0 < ‖phasor ζ u v w‖ ∧ ‖phasor ζ u v w‖ < ε ∧
      limsup (fun k : ℕ => |scaled ν (unitValue η) n T u v w (m*k+N)|) atTop <
        2*√3+B*‖phasor ζ u v w‖ := by
  let r := min (ε/2) ((B-3*√3)/(3*√3))
  have hr : 0 < r := lt_min (by positivity) (div_pos (sub_pos.mpr hB) (by positivity))
  obtain ⟨u,v,w,hs,he,hmax⟩ := tangent_family hζ hr.le
  obtain ⟨φ,hφ⟩ := (weighted hν hi hη hT m N hm hs).2.1.1
  refine ⟨u,v,w,hs,he.symm ▸ hr,he.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hε),?_⟩
  rw [← hφ,he]
  refine (hmax φ).trans_lt ?_
  have h₀ : r*(3*√3) ≤ B-3*√3 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hp : 0 < √3 * r^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right h₀ hr.le,hp]

/-- The slope 3√3 is optimal for the limsup on every progression of
every unit table, despite strict inequality away from the minimizer. -/
theorem sharp_linear (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0)
    (hζ : IsPrimitiveRoot ζ 3) :
    let L := fun u v w => limsup (fun k : ℕ =>
      |scaled ν (unitValue η) n T u v w (m*k+N)|) atTop
    (∀ u v w : ℝ, u+v+w = 1 → phasor ζ u v w ≠ 0 →
      2*√3 + 3*√3*‖phasor ζ u v w‖ < L u v w) ∧
    IsGreatest {B : ℝ | ∀ u v w : ℝ, u+v+w = 1 →
      2*√3+B*‖phasor ζ u v w‖ ≤ L u v w} (3*√3) := by
  refine ⟨?_,?_,?_⟩
  · intro u v w hs hp
    have h := (weighted hν hi hη hT m N hm hs).2.1
    exact strict_penalty hζ (fun φ => h.2 ⟨φ,rfl⟩) hp
  · intro u v w hs
    exact ((weighted hν hi hη hT m N hm hs).2.2.2.2.2 ζ hζ).2
  · intro B hB
    by_contra! h
    obtain ⟨u,v,w,hs,_,_,hl⟩ := local_sharp hν hi hη hT m N hm hζ zero_lt_one h
    exact hl.not_ge (hB u v w hs)

/-- Proposition 2, including strictness and the best universal slope.
All three weights are applied to the adjoint of the very same input row.
The hypotheses on the unit and the positive noncube are the only
arithmetic hypotheses. See canonical_table for existence and uniqueness
of the input table. -/
theorem proposition_two_sharp (hν : ν^3 = n) (hn : 0 < n) (hnc : ¬ ∃ m : ℤ, m^3 = n)
    (hη : 1 < unitValue η) (hT : InverseTable ν (unitValue η) T)
    (m N : ℕ) (hm : m ≠ 0) :
    let E := fun u v w (k : ℕ) => scaled ν (unitValue η) n T u v w (m*k+N)
    let L := fun u v w => limsup (fun k => |E u v w k|) atTop
    let r := fun u v w => ‖phasor zeta u v w‖
    clusters (fun k => (E 1 0 0 k,E (1/3) (1/3) (1/3) k)) =
      Set.range (fun φ : ℝ => (12*cos φ^3-4*√3*sin φ^3,3*cos (3*φ)+√3*sin (3*φ))) ∧
    L 1 0 0 = 12 ∧ L (1/3) (1/3) (1/3) = 2*√3 ∧
    (∀ u v w : ℝ, u+v+w = 1 →
      2*√3 + 3*√3*r u v w ≤ L u v w ∧
      (L u v w = 2*√3 + 3*√3*r u v w ↔ u = 1/3 ∧ v = 1/3 ∧ w = 1/3)) ∧
    IsGreatest {B : ℝ | ∀ u v w : ℝ, u+v+w = 1 →
      2*√3+B*r u v w ≤ L u v w} (3*√3) := by
  obtain ⟨_,hc,h₁,h₂,_,_⟩ := proposition_two hν hn hnc hη hT m N hm
  obtain ⟨hstrict,hbest⟩ := sharp_linear hν (PaperOpening.irrational_root hν hnc)
    hη hT m N hm zeta_primitive
  refine ⟨hc,h₁,h₂,?_,hbest⟩
  intro u v w hs
  refine ⟨hbest.1 u v w hs,?_⟩
  rw [← phasor_zero_iff zeta_primitive hs]
  constructor
  · intro he
    exact of_not_not fun hp => (hstrict u v w hs hp).ne he.symm
  · intro he
    obtain ⟨rfl,rfl,rfl⟩ := (phasor_zero_iff zeta_primitive hs).mp he
    simpa only [he,norm_zero,mul_zero,add_zero] using h₂

end
end Gauss.PaperPowers
