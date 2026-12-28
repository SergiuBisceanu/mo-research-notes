import BrownianGeometry.SupportArc
import BrownianGeometry.Sense

/-!
# A marked disk

On each concentric circle use the same fractional linear change of
horizontal coordinate. The vertical coordinate then follows from the
radius and the choice of semicircle. The parameter may be run from zero
to one, giving an explicit isotopy that fixes the centre.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology unitInterval

namespace BrownianGeometry
namespace Jordan

noncomputable section

namespace Disk

/-- On the unit circle the first coordinate is (2x + t) / (2 + tx). -/
def tilt (t : ℝ) (z : ℂ) : ℂ :=
  ⟨(2*z.re+t*‖z‖)*‖z‖/(2*‖z‖+t*z.re),
   √(4-t^2)*z.im*‖z‖/(2*‖z‖+t*z.re)⟩

variable {t : ℝ} {z : ℂ}

theorem tilt_zero (t : ℝ) : tilt t 0 = 0 := by
  apply Complex.ext <;> simp [tilt]

private theorem den (ht : |t| ≤ 1) (hz : z ≠ 0) : 0 < 2*‖z‖+t*z.re := by
  have ht' : |t*z.re| ≤ ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (Complex.abs_re_le_norm _)
  linarith [(abs_le.mp ht').1,norm_pos_iff.mpr hz]

private theorem fac (ht : |t| ≤ 1) : 0 < 4-t^2 := by
  nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

theorem norm_tilt (ht : |t| ≤ 1) (z : ℂ) : ‖tilt t z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz,tilt_zero]
  have dp := den ht hz
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [tilt,← sq,div_pow,mul_pow,Real.sq_sqrt (fac ht).le,← Complex.sq_norm_sub_sq_re]
  generalize eq : 2*‖z‖+t*z.re = d at dp ⊢
  field_simp
  rw [← eq]
  ring

theorem tilt_inv (ht : |t| ≤ 1) (z : ℂ) : tilt (-t) (tilt t z) = z := by
  by_cases hz : z = 0
  · rw [hz,tilt_zero,tilt_zero]
  have dp := den ht hz
  have hz' : tilt t z ≠ 0 := norm_ne_zero_iff.mp
    (by rw [norm_tilt ht];exact norm_ne_zero_iff.mpr hz)
  have dn := den (t := -t) (by rwa [abs_neg]) hz'
  rw [norm_tilt ht] at dn
  have dr := norm_pos_iff.mpr hz
  apply Complex.ext
  · change (2*(tilt t z).re + -t*‖tilt t z‖) * ‖tilt t z‖ /
      (2*‖tilt t z‖ + -t*(tilt t z).re) = z.re
    rw [norm_tilt ht, div_eq_iff dn.ne']
    simp only [tilt]
    generalize eq : 2*‖z‖+t*z.re = d at dp ⊢
    field_simp
    rw [← eq]
    ring
  change √(4-(-t)^2)*(tilt t z).im*‖tilt t z‖ /
    (2*‖tilt t z‖ + -t*(tilt t z).re) = z.im
  rw [norm_tilt ht, div_eq_iff dn.ne',neg_sq]
  simp only [tilt]
  generalize eq : 2*‖z‖+t*z.re = d at dp ⊢
  field_simp
  rw [← eq]
  rw [Real.sq_sqrt (fac ht).le]
  ring

theorem tilt_continuous {Z : Type*} [TopologicalSpace Z] {a : Z → ℝ} {w : Z → ℂ}
    (ca : Continuous a) (cw : Continuous w) (bd : ∀ s, |a s| ≤ 1) :
    Continuous (fun s => tilt (a s) (w s)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  by_cases hz : w s = 0
  · rw [ContinuousAt,hz,tilt_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_tilt (bd _)]
    simpa [hz] using cw.norm.tendsto s
  have hd : 2*‖w s‖ + a s * (w s).re ≠ 0 := (den (bd s) hz).ne'
  let u := fun p => (2*(w p).re+a p*‖w p‖)*‖w p‖/(2*‖w p‖+a p*(w p).re)
  let v := fun p => √(4-(a p)^2)*(w p).im*‖w p‖/(2*‖w p‖+a p*(w p).re)
  have he : (fun p => tilt (a p) (w p)) = fun p => (u p : ℂ) + ↑(v p) * Complex.I :=
    funext fun p => (Complex.re_add_im (tilt (a p) (w p))).symm
  have cu : ContinuousAt u s := by unfold u;fun_prop (disch := assumption)
  have cv : ContinuousAt v s := by unfold v;fun_prop (disch := assumption)
  rw [he]
  fun_prop

theorem tilt_id (z : ℂ) : tilt 0 z = z := by
  by_cases hz : z = 0
  · rw [hz,tilt_zero]
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have sq : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  apply Complex.ext <;> simp [tilt,sq] <;> field_simp

def stretch (t : ℝ) (ht : |t| ≤ 1) : ℂ ≃ₜ ℂ where
  toFun := tilt t
  invFun := tilt (-t)
  left_inv := tilt_inv ht
  right_inv := by
    intro z
    simpa only [neg_neg] using tilt_inv (t := -t) (by rwa [abs_neg]) z
  continuous_toFun := tilt_continuous continuous_const continuous_id (fun _ => ht)
  continuous_invFun := tilt_continuous continuous_const continuous_id (fun _ => by rwa [abs_neg])

def turn (t : ℝ) : ℂ := Complex.exp (↑(t * (π/3)) * Complex.I)

theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem bound (t : I) : |(t : ℝ)| ≤ 1 := by rw [abs_of_nonneg t.property.1];exact t.property.2

/-- Each member fixes the centre and preserves the radius. -/
def slide (t : I) : ℂ ≃ₜ ℂ :=
  (stretch t (bound t)).trans (Homeomorph.mulLeft₀ (turn t) (Complex.exp_ne_zero _))

theorem slide_apply (t : I) (z : ℂ) : slide t z = turn t * tilt t z := rfl

theorem slide_continuous : Continuous (fun p : I × ℂ => slide p.1 p.2) := by
  simp_rw [slide_apply]
  exact Continuous.mul (by unfold turn;fun_prop)
    (tilt_continuous (by fun_prop) continuous_snd (fun p => bound p.1))

theorem slide_start (z : ℂ) : slide 0 z = z := by simp [slide_apply,turn,tilt_id]

theorem slide_norm (t : I) (z : ℂ) : ‖slide t z‖ = ‖z‖ := by
  rw [slide_apply,norm_mul,norm_turn,one_mul,norm_tilt (bound t)]

theorem tilt_top : tilt 1 Complex.I = turn 1 := by
  apply Complex.ext
  · rw [turn,Complex.exp_ofReal_mul_I_re,one_mul,Real.cos_pi_div_three]
    norm_num [tilt]
  rw [turn,Complex.exp_ofReal_mul_I_im,one_mul,Real.sin_pi_div_three]
  norm_num [tilt]

theorem tilt_bottom : tilt 1 (-Complex.I) = star (turn 1) := by
  apply Complex.ext
  · simp [← tilt_top,tilt]
  simp [← tilt_top,tilt,neg_div]

theorem tilt_left : tilt 1 (-1) = -1 := by
  apply Complex.ext <;> norm_num [tilt]

theorem turn_cube : turn 1 ^ 3 = -1 := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

end Disk

def omega : ℂ := Complex.exp (2 * ↑π * Complex.I / 3)

theorem omega_eq : omega = Disk.turn 1 ^ 2 := by
  unfold omega Disk.turn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The pullback of the disk with the three equal boundary arcs. -/
def disk : ℂ ≃ₜ ℂ := (Disk.slide 1).symm

theorem disk_symm_norm (z : ℂ) : ‖disk.symm z‖ = ‖z‖ := Disk.slide_norm 1 z

theorem disk_norm (z : ℂ) : ‖disk z‖ = ‖z‖ := by
  simpa only [disk.symm_apply_apply] using (disk_symm_norm (disk z)).symm

theorem disk_region : region disk = ball 0 1 := by
  ext z
  simp [region,disk_norm]

theorem disk_symm_origin : disk.symm 0 = 0 := norm_eq_zero.mp
  ((disk_symm_norm _).trans norm_zero)

theorem disk_origin : disk 0 = 0 := norm_eq_zero.mp ((disk_norm _).trans norm_zero)

theorem disk_first : disk.symm (-Complex.I) = 1 := by
  change Disk.turn 1 * Disk.tilt 1 (-Complex.I) = 1
  rw [Disk.tilt_bottom,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Disk.norm_turn]
  simp

theorem disk_second : disk.symm Complex.I = omega := by
  change Disk.turn 1 * Disk.tilt 1 Complex.I = omega
  rw [Disk.tilt_top,omega_eq,sq]

theorem disk_third : disk.symm (-1) = omega ^ 2 := by
  change Disk.turn 1 * Disk.tilt 1 (-1) = omega ^ 2
  rw [Disk.tilt_left,omega_eq]
  calc
    _ = Disk.turn 1 * Disk.turn 1 ^ 3 := by rw [Disk.turn_cube]
    _ = _ := by ring

theorem disk_cut : point disk (-1) 0 = omega ^ 2 := by
  rw [← disk_third,point]
  congr 1
  apply Complex.ext <;> simp

theorem disk_third_point :
    disk.symm (point (Homeomorph.refl ℂ) (-1) 0) = omega ^ 2 := disk_cut

theorem disk_third_mem : omega ^ 2 ∈ leftArc disk :=
  disk_cut ▸ point_left disk 0

theorem disk_cut_position : position disk (omega ^ 2) = 0 := by
  rw [← disk_cut,position_point disk (by norm_num)]

theorem disk_positive : Positive disk := by
  let f := fun u : I × I => Disk.slide u.2 (lap u.1)
  have cp : Continuous (fun u : I × I => (u.2,lap u.1)) :=
    continuous_snd.prodMk (lap_cont.comp continuous_fst)
  have hc := Disk.slide_continuous.comp cp
  simp only [Function.comp_def] at hc
  have hn (u) : f u ≠ 0 := by
    apply norm_ne_zero_iff.mp
    unfold f
    rw [Disk.slide_norm,lap_norm]
    exact one_ne_zero
  have start : Turns (fun t => f (t,0)) (2*π) := by
    simpa [f,Disk.slide_start] using lap_turn
  rw [Positive,disk_symm_origin]
  simp only [sub_zero]
  exact Turns.deform f hc hn (fun _ => by simp [f,lap_close]) start 1

end
end Jordan

end BrownianGeometry
