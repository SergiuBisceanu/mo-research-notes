import BrownianGeometry.Turns
import BrownianGeometry.Recovery

/-!
A positive marking traverses the boundary once counterclockwise.
If the differential at the centre were an opposite similarity,
the product of corresponding radii in source and target would lie
in a single open half-plane near the centre. It has two turns on
the outside. The intervening circles exclude this possibility.
-/
open Set Metric Topology Real Filter unitInterval
open scoped ComplexConjugate

namespace BrownianGeometry

noncomputable def lap (t : I) := (Circle.exp (2*π*(t:ℝ)) : ℂ)

theorem lap_cont : Continuous lap := by unfold lap;fun_prop

theorem lap_norm (t : I) : ‖lap t‖ = 1 := Circle.norm_coe _

theorem lap_close : lap 1 = lap 0 := by simp [lap,Circle.exp_two_pi]

theorem lap_turn : Turns lap (2*π) := by
  refine ⟨fun t => 2*π*(t:ℝ),by fun_prop,by simp,by simp,fun t => ?_⟩
  have eq (s : I) : phase (lap s) = Circle.exp (2*π*(s:ℝ)) := Circle.exp_arg _
  simp [eq]

namespace Jordan
noncomputable section

def Positive (e : ℂ ≃ₜ ℂ) : Prop :=
  Turns (fun t => e.symm (lap t) - e.symm 0) (2*π)

theorem positive_id : Positive (Homeomorph.refl ℂ) := by
  simpa [Positive] using lap_turn

variable {e f : ℂ ≃ₜ ℂ} {F : ℂ → ℂ} {x : ℂ}

theorem Positive.around (ori : Positive e) (hx : x ∈ region e) :
    Turns (fun t => e.symm (lap t) - x) (2*π) := by
  haveI : PreconnectedSpace (region e) :=
    isPreconnected_iff_preconnectedSpace.mp (connected_region e)
  let g (u : I × region e) := e.symm (lap u.1) - u.2.val
  have hc : Continuous g := (e.symm.continuous.comp (lap_cont.comp continuous_fst)).sub
    (continuous_subtype_val.comp continuous_snd)
  have hn (u) : g u ≠ 0 := by
    intro eq
    have mem := u.2.property
    rw [← sub_eq_zero.mp eq] at mem
    simp [region,lap_norm] at mem
  exact Turns.deform g hc hn (fun _ => by simp [g,lap_close])
    (x := ⟨e.symm 0,by simp [region]⟩) ori ⟨x,hx⟩

private theorem anti_near (hd : DifferentiableAt ℝ F x)
    (anti : fderiv ℝ F x Complex.I = -Complex.I • fderiv ℝ F x 1)
    (nz : fderiv ℝ F x 1 ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ x → (y-x)*(F y - F x) / fderiv ℝ F x 1 ∈ Complex.slitPlane := by
  let L := fderiv ℝ F x
  let c := L 1
  have p : 0 < ‖c‖ := norm_pos_iff.mpr nz
  have form (v : ℂ) : L v = conj v * c := by
    have h : v.re • (1:ℂ) + v.im • Complex.I = v := by
      simp [Complex.real_smul,Complex.re_add_im]
    calc
      _ = L (v.re • (1:ℂ) + v.im • Complex.I) := congrArg L h.symm
      _ = _ := by
        change L Complex.I = -Complex.I • c at anti
        rw [map_add,map_smul,map_smul,anti,Complex.real_smul,Complex.real_smul,smul_eq_mul]
        have he : conj v = (v.re:ℂ) - v.im * Complex.I := by
          apply Complex.ext <;> simp
        rw [he]; unfold c;ring
  have little := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt).def (half_pos p)
  have lim : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (continuousAt_id (x := x)).tendsto.sub_const x
  filter_upwards [lim.eventually little] with y hy
  intro ne
  let v := y-x
  have v0 : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  change ‖F (x+v) - F x - L v‖ ≤ ‖c‖ / 2 * ‖v‖ at hy
  rw [show x+v = y by unfold v;abel,form v] at hy
  have close : ‖v*(F y-F x)/c - (Complex.normSq v : ℂ)‖ < Complex.normSq v := by
    have eq : v*(F y-F x)/c - (Complex.normSq v : ℂ) =
        v * (F y-F x - conj v * c) / c := by
      rw [mul_sub v (F y-F x),← mul_assoc v (conj v), Complex.mul_conj, sub_div,mul_div_cancel_right₀ _ nz]
    rw [eq,norm_div,norm_mul,Complex.normSq_eq_norm_sq,div_lt_iff₀ p]
    exact (mul_le_mul_of_nonneg_left hy v0.le).trans_lt
      (by nlinarith [mul_pos (sq_pos_of_pos v0) p])
  have re := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt close)).1
  rw [Complex.sub_re,Complex.ofReal_re] at re
  exact Complex.mem_slitPlane_iff.mpr (.inl (by change 0 < (v*(F y - F x) / c).re;linarith))

theorem lap_frontier (e : ℂ ≃ₜ ℂ) (t : I) : e.symm (lap t) ∈ frontier (region e) := by
  rw [frontier_iff,e.apply_symm_apply,lap_norm]

private theorem shrink (hx : x ∈ region e) (hf : ContinuousOn F (closure (region e)))
    (inj : InjOn F (closure (region e))) (sim : ConformalAt F x)
    (anti : fderiv ℝ F x Complex.I = -Complex.I • fderiv ℝ F x 1) :
    Turns (fun t => (e.symm (lap t) - x) * (F (e.symm (lap t)) - F x)) 0 := by
  let R := Ioc (0:ℝ) 1
  haveI : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let k (u : I × R) := e x + (u.2:ℝ) • (lap u.1 - e x)
  let y (u : I × R) := e.symm (k u)
  have ex : ‖e x‖ < 1 := by simpa [region] using hx
  have bound (u : I × R) : y u ∈ closure (region e) := by
    have mem : k u ∈ closedBall (0:ℂ) 1 := by
      have l : e x ∈ closedBall (0:ℂ) 1 := ball_subset_closedBall hx
      have r : lap u.1 ∈ closedBall (0:ℂ) 1 := by simp [lap_norm]
      have h := convex_closedBall (0:ℂ) 1 l r
        (sub_nonneg.mpr u.2.property.2) u.2.property.1.le (sub_add_cancel 1 _)
      simpa only [k,sub_smul,one_smul,smul_sub,sub_add_eq_add_sub,add_sub_assoc] using h
    rw [region,← e.preimage_closure,closure_ball _ one_ne_zero,mem_preimage,
      show e (y u) = k u from e.apply_symm_apply _]
    exact mem
  have miss (u : I × R) : y u ≠ x := by
    intro eq
    have he : k u = e x := (e.apply_symm_apply _).symm.trans (congrArg e eq)
    have hh := (smul_eq_zero.mp (add_eq_left.mp he)).resolve_left u.2.property.1.ne'
    exact ex.ne ((congrArg norm (sub_eq_zero.mp hh)).symm.trans (lap_norm _))
  have cy : Continuous y := by unfold y k lap;fun_prop
  let g (u : I × R) := (y u - x) * (F (y u) - F x)
  have cg : Continuous g := (cy.sub continuous_const).mul
    ((hf.comp_continuous cy bound).sub continuous_const)
  have ng (u) : g u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (miss u))
    (sub_ne_zero.mpr (fun h => miss u (inj (bound u) (subset_closure hx) h)))
  have loop (r) : g (1,r) = g (0,r) := by simp only [g,y,k,lap_close]
  let c := fderiv ℝ F x 1
  have cn : c ≠ 0 := fun h => one_ne_zero
    ((conformalAt_iff_isConformalMap_fderiv.mp sim).injective (h.trans (map_zero _).symm))
  have near := anti_near sim.differentiableAt anti cn
  have ev := (show Tendsto e.symm (𝓝 (e x)) (𝓝 x) by
    simpa using e.symm.continuous.tendsto (e x)).eventually near
  obtain ⟨δ,pδ,small⟩ := Metric.mem_nhds_iff.mp ev
  let ρ : R := ⟨min (δ/2) 1,lt_min (half_pos pδ) one_pos,min_le_right _ _⟩
  have zero : Turns (fun t => g (t,ρ)) 0 := by
    refine Turns.slit (cg.comp (Continuous.prodMk_left ρ)) (loop ρ) c cn ?_
    intro t
    have m : k (t,ρ) ∈ ball (e x) δ := by
      rw [mem_ball,dist_eq_norm]
      unfold k
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ρ.property.1.le]
      have b : ‖lap t - e x‖ < 2 := (norm_sub_le _ _).trans_lt (by linarith [lap_norm t])
      exact (mul_lt_mul_of_pos_left b ρ.property.1).trans_le
        (by linarith [show (ρ:ℝ) ≤ δ / 2 from min_le_left _ _])
    exact small m (miss (t,ρ))
  have full := Turns.deform g cg ng loop zero (⟨1,one_pos,le_rfl⟩ : R)
  simpa [g,y,k] using full


/-- It suffices to keep corresponding points in the same open semicircle
and to match the two poles. -/
theorem turns_of_sides {Y : I → ℂ} (ori : Positive f)
    (cy : Continuous Y) (loop : Y 1 = Y 0)
    (same : ∀ t, f (Y t) = lap t ∨ 0 < (lap t).re * (f (Y t)).re)
    (edge : ∀ t, Y t ∈ frontier (region f)) {z : ℂ} (hz : z ∈ region f) :
    Turns (fun t => Y t - z) (2*π) := by
  let k (u : I × I) := (1-(u.2:ℝ)) • lap u.1 + (u.2:ℝ) • f (Y u.1)
  have nc (u : I × I) : k u ≠ 0 := by
    intro he
    rcases same u.1 with h|h
    · have eq : k u = lap u.1 := by unfold k;rw [h,← add_smul,sub_add_cancel,one_smul]
      exact one_ne_zero ((lap_norm u.1).symm.trans (by rw [← eq,he,norm_zero]))
    have m := congrArg Complex.re he
    simp only [k,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] at m
    by_cases h0 : (u.2:ℝ) = 0
    · rw [h0] at m; simp at m
      simp [m] at h
    have lhs := mul_nonneg (sub_nonneg.mpr u.2.property.2) (sq_nonneg (lap u.1).re)
    have rhs := mul_pos (u.2.property.1.lt_of_ne (Ne.symm h0)) h
    nlinarith [congrArg (fun a : ℝ => a * (lap u.1).re) m]

  let g (u : I × I) := f.symm (k u) - f.symm 0
  have cg : Continuous g := by unfold g k lap;fun_prop
  have first : Turns (fun t => g (t,0)) (2*π) := by simpa [g,k,Positive] using ori
  have atCentre : Turns (fun t => Y t - f.symm 0) (2*π) := by
    have full := Turns.deform g cg (fun u => sub_ne_zero.mpr (f.symm.injective.ne (nc u)))
      (fun r => by simp only [g,k,lap_close,loop]) first 1
    simpa [g,k] using full
  haveI : PreconnectedSpace (region f) :=
    isPreconnected_iff_preconnectedSpace.mp (connected_region f)
  let d (u : I × region f) := Y u.1 - u.2.val
  have cd : Continuous d := (cy.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
  have nd (u) : d u ≠ 0 := by
    intro h
    have hn := edge u.1
    rw [(isOpen_region f).frontier_eq,sub_eq_zero.mp h] at hn
    exact hn.2 u.2.property
  exact Turns.deform d cd nd (fun _ => by simp [d,loop])
    (x := ⟨f.symm 0,by simp [region]⟩) atCentre ⟨z,hz⟩


theorem positive_derivative (ori : Positive e) (hx : x ∈ region e)
    (hf : ContinuousOn F (closure (region e))) (inj : InjOn F (closure (region e)))
    (sim : ConformalAt F x) (turn : Turns (fun t => F (e.symm (lap t)) - F x) (2*π)) :
    DifferentiableAt ℂ F x ∧ deriv F x ≠ 0 := by
  let L := fderiv ℝ F x
  have conf : IsConformalMap L := conformalAt_iff_isConformalMap_fderiv.mp sim
  have h : L Complex.I = Complex.I • L 1 := by
    rcases (isConformalMap_iff_is_complex_or_conj_linear.mp conf).1 with ⟨A,hA⟩|⟨A,hA⟩
    · rw [← hA]
      change A Complex.I = Complex.I • A 1
      simpa using map_smul A Complex.I (1:ℂ)
    have anti : L Complex.I = -Complex.I • L 1 := by
      have u := DFunLike.congr_fun hA Complex.I
      have v := DFunLike.congr_fun hA 1
      change A Complex.I = L (conj Complex.I) at u
      change A 1 = L (conj 1) at v
      rw [Complex.conj_I,map_neg] at u
      rw [map_one (starRingEnd ℂ)] at v
      have m : A Complex.I = Complex.I • A 1 := by simpa using map_smul A Complex.I (1:ℂ)
      rw [v,u] at m
      rw [neg_smul,← m,neg_neg]
    have nz (t) : e.symm (lap t) ≠ x := by
      have out := lap_frontier e t
      rw [(isOpen_region e).frontier_eq] at out
      exact fun he => out.2 (he.symm ▸ hx)
    have pair := (ori.around hx).mul turn (fun t => sub_ne_zero.mpr (nz t))
      (fun t => sub_ne_zero.mpr (fun he => nz t
        (inj (lap_frontier e t).1 (subset_closure hx) he)))
    have eq := pair.unique (shrink hx hf inj sim anti)
    linarith [Real.pi_pos]
  have real := sim.differentiableAt
  refine ⟨differentiableAt_complex_iff_differentiableAt_real.mpr ⟨real,h⟩,?_⟩
  rw [complexOfReal_deriv real h]
  exact fun zero => one_ne_zero (conf.injective (zero.trans (map_zero _).symm))


end
end Jordan
end BrownianGeometry
