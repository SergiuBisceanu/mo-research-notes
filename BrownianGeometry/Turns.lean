import BrownianGeometry.Sides
import BrownianGeometry.SupportJordan

/-! # The orientation of the boundary

Measure the total change of argument on a loop by lifting its direction.
During a deformation missing the origin the value at the end of the lift
is continuous and lies in one fibre of the covering.
-/

open Filter MeasureTheory Set Metric Topology Real unitInterval
open scoped ComplexConjugate

namespace BrownianGeometry
noncomputable section

def phase (z : ℂ) : Circle := Circle.exp z.arg

theorem phase_cont {z : ℂ} (nz : z ≠ 0) : ContinuousAt phase z :=
  AddCircle.homeomorphCircle'.continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle nz)

theorem phase_mul {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) :
    phase (z*u) = phase z * phase u := by
  apply Subtype.ext
  change (phase (z*u) : ℂ) = ((phase z * phase u : Circle) : ℂ)
  have he (v : ℂ) : (‖v‖ : ℂ) * phase v = v := Complex.norm_mul_exp_arg_mul_I v
  apply mul_left_cancel₀ (show (‖z*u‖ : ℂ) ≠ 0 by simp [hz,hu])
  rw [he,norm_mul,Complex.ofReal_mul,Circle.coe_mul,mul_mul_mul_comm,he,he]

def Turns (p : I → ℂ) (α : ℝ) : Prop :=
  ∃ g : I → ℝ, Continuous g ∧ g 0 = 0 ∧ g 1 = α ∧
    ∀ t, Circle.exp (g t) = phase (p t) / phase (p 0)

namespace Turns
variable {p q : I → ℂ} {α β : ℝ}

theorem unique (hp : Turns p α) (hq : Turns p β) : α = β := by
  obtain ⟨g,cg,zg,eg,pg⟩ := hp
  obtain ⟨f,cf,zf,ef,pf⟩ := hq
  have eq := (T2Space.isSeparatedMap (Circle.exp : ℝ → Circle)).eq_of_comp_eq
    isLocalHomeomorph_circleExp.isLocallyInjective cg cf
    (funext fun t => (pg t).trans (pf t).symm) 0 (zg.trans zf.symm)
  exact eg.symm.trans ((congrFun eq 1).trans ef)

theorem deform {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (f : I × X → ℂ)
    (hf : Continuous f) (hn : ∀ p, f p ≠ 0) (loop : ∀ x, f (1,x) = f (0,x))
    {x : X} (hx : Turns (fun t => f (t,x)) α) (y : X) :
    Turns (fun t => f (t,y)) α := by
  let d (u : I × X) := phase (f u) / phase (f (0,u.2))
  have hd : Continuous d := by
    have cp : Continuous (phase ∘ f) := continuous_iff_continuousAt.mpr fun u =>
      (phase_cont (hn u)).comp hf.continuousAt
    exact cp.div' (cp.comp (continuous_const.prodMk continuous_snd))
  choose g hg hz he using fun x => Tube.lift_path (fun t => d (t,x))
    (hd.comp (Continuous.prodMk_left x)) (by simp [d])
  let G (z : I × X) := g z.2 z.1
  have sep := T2Space.isSeparatedMap (Circle.exp : ℝ → Circle)
  have hc : Continuous G :=
    isLocalHomeomorph_circleExp.continuous_lift sep ⟨d,hd⟩
      (funext fun z => he z.2 z.1) (by simp only [G,hz];exact continuous_const) hg
  have ex (w) : Circle.exp (g w 1) = 1 := by rw [he];simp [d,loop]
  have eq := sep.eq_of_comp_eq isLocalHomeomorph_circleExp.isLocallyInjective
    (hc.comp (Continuous.prodMk_right 1)) (continuous_const (y := g x 1))
    (funext fun w => (ex w).trans (ex x).symm) x rfl
  have ax : Turns (fun t => f (t,x)) (g x 1) := ⟨g x,hg x,hz x,rfl,he x⟩
  exact ⟨g y,hg y,hz y,(congrFun eq y).trans (ax.unique hx),he y⟩

theorem mul (hp : Turns p α) (hq : Turns q β) (np : ∀ t, p t ≠ 0) (nq : ∀ t, q t ≠ 0) :
    Turns (fun t => p t * q t) (α+β) := by
  obtain ⟨g,cg,zg,eg,pg⟩ := hp
  obtain ⟨f,cf,zf,ef,pf⟩ := hq
  refine ⟨fun t => g t + f t,cg.add cf,by simp [zg,zf],by simp [eg,ef],fun t => ?_⟩
  rw [Circle.exp_add,pg,pf,phase_mul (np _) (nq _),phase_mul (np _) (nq _)]
  exact div_mul_div_comm _ _ _ _

theorem slit (hp : Continuous p) (e : p 1 = p 0) (c : ℂ) (nc : c ≠ 0)
    (sl : ∀ t, p t / c ∈ Complex.slitPlane) : Turns p 0 := by
  let g (t : I) := (p t / c).arg
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_arg (sl t)).comp (f := fun x => p x / c) (hp.div_const c).continuousAt
  have rel (t) : Circle.exp (g t) * phase c = phase (p t) := by
    change phase (p t/c) * phase c = _
    rw [← phase_mul (Complex.slitPlane_ne_zero (sl t)) nc,div_mul_cancel₀ _ nc]
  refine ⟨fun t => g t - g 0,hc.sub continuous_const,sub_self _,by simp [g,e],fun t => ?_⟩
  rw [Circle.exp_sub,← rel t,← rel 0,mul_div_mul_right_eq_div]

end Turns
end
end BrownianGeometry
