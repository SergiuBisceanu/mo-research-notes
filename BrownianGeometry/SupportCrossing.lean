import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous arguments along a family of paths

The argument lifting construction is from the author's `MoorePods.Lift`.
Here it detects a crossing of a rectangle by two arbitrary continuous paths.
-/

open Topology unitInterval

namespace BrownianGeometry
namespace Tube

/-- Lift a path from 1. Adjacent local arguments differ at the join by a period. -/
theorem lift_path (p : I → Circle) (hp : Continuous p) (h0 : p 0 = 1) :
    ∃ g : I → ℝ, Continuous g ∧ g 0 = 0 ∧ ∀ t, Circle.exp (g t) = p t := by
  choose q hq hmap using isLocalHomeomorph_circleExp
  obtain ⟨t, start, mono, ⟨N, stop⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun r ↦ (q r).open_target.preimage hp) fun s _ ↦ by
        refine Set.mem_iUnion.mpr ⟨(p s : ℂ).arg, ?_⟩
        have h := (q _).map_source (hq (p s : ℂ).arg)
        rwa [← hmap, Circle.exp_arg] at h
  suffices ∀ n : ℕ, ∃ g : I → ℝ, ContinuousOn g (Set.Iic (t n)) ∧ g 0 = 0 ∧
      ∀ s ≤ t n, Circle.exp (g s) = p s by
    obtain ⟨g, hg, hz, he⟩ := this N
    rw [stop _ le_rfl] at hg he
    exact ⟨g, continuousOn_univ.mp (hg.mono fun s _ ↦ Set.mem_Iic.mpr (unitInterval.le_one s)),
      hz, fun s ↦ he s (unitInterval.le_one s)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, continuousOn_const, rfl, fun s hs ↦ ?_⟩
    rw [start] at hs
    rw [le_antisymm hs bot_le, h0, Circle.exp_zero]
  | succ n ih =>
    obtain ⟨g, hg, hz, he⟩ := ih
    obtain ⟨r, hr⟩ := sub n
    let u (s : I) := (q r).symm (p s)
    have hu : ContinuousOn u (Set.Icc (t n) (t (n + 1))) :=
      (q r).continuousOn_symm.comp hp.continuousOn hr
    have hu' (s : I) (hs : s ∈ Set.Icc (t n) (t (n + 1))) : Circle.exp (u s) = p s := by
      rw [hmap r]
      exact (q r).right_inv (hr hs)
    refine ⟨fun s ↦ if s ≤ t n then g s else g (t n) + (u s - u (t n)),
      .if ?_ (hg.mono ?_) ((continuousOn_const.add (hu.sub continuousOn_const)).mono ?_),
      by dsimp only; rw [if_pos (show (0 : I) ≤ t n from bot_le), hz], fun s hs ↦ ?_⟩
    · intro s hs
      cases frontier_Iic_subset _ hs.2
      rw [sub_self, add_zero]
    · intro s hs
      exact isClosed_Iic.closure_subset_iff.mpr (Set.Subset.refl _) hs.2
    · intro s hs
      have h := hs.2
      simp only [not_le] at h
      exact ⟨closure_lt_subset_le continuous_const continuous_subtype_val h, hs.1⟩
    · dsimp only
      split_ifs with h
      · exact he _ h
      · rw [Circle.exp_add, Circle.exp_sub, he _ le_rfl, hu' s ⟨le_of_not_ge h, hs⟩,
            hu' _ ⟨le_rfl, mono n.le_succ⟩, mul_div_cancel]

/-- Lift the argument continuously from zero. On paths avoiding the branch cut
the lift is simply the principal argument. -/
theorem lift_angle {X : Type} [TopologicalSpace X] (f : unitInterval × X → ℂ)
    (hf : Continuous f) (hn : ∀ p, f p ≠ 0) (h0 : ∀ x, f (0, x) = 1) :
    ∃ a : X → ℝ, Continuous a ∧
      (∀ x, Circle.exp (a x) = Circle.exp (Complex.arg (f (1, x)))) ∧
      ∀ x, (∀ t : unitInterval, f (t, x) ∈ Complex.slitPlane) →
        a x = Complex.arg (f (1, x)) := by
  let p (z : I × X) := Circle.exp (f z).arg
  have hp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact AddCircle.homeomorphCircle'.continuous.continuousAt.comp
      ((Complex.continuousAt_arg_coe_angle (hn z)).comp hf.continuousAt)
  choose g hg hz he using fun x ↦ lift_path (fun t ↦ p (t, x))
    (hp.comp (Continuous.prodMk_left x)) (by simp [p, h0])
  let G (z : I × X) := g z.2 z.1
  have sep := T2Space.isSeparatedMap (Circle.exp : ℝ → Circle)
  have hc : Continuous G :=
    isLocalHomeomorph_circleExp.continuous_lift sep ⟨p, hp⟩
      (funext fun z ↦ he z.2 z.1) (by simp only [G, hz]; exact continuous_const) hg
  refine ⟨fun x ↦ g x 1, hc.comp (Continuous.prodMk_right 1), fun x ↦ he x 1, ?_⟩
  intro x hx
  have ha : Continuous (fun t : I ↦ (f (t, x)).arg) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (hx t)).comp (f := f ∘ (fun s : I ↦ (s, x)))
        (hf.comp (Continuous.prodMk_left x)).continuousAt
  have eq := sep.eq_of_comp_eq isLocalHomeomorph_circleExp.isLocallyInjective (hg x) ha
    (funext (he x)) 0 (by simp [hz, h0])
  exact congrFun eq 1



open Set

private theorem slit {u v : ℂ} (hv : v ≠ 0)
    (side : (0 < u.im ∧ 0 < v.im) ∨ (u.im < 0 ∧ v.im < 0)) :
    u / v ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : (u/v).im = 0
  · left
    have e := congrArg Complex.im (div_mul_cancel₀ u hv)
    rw [Complex.mul_im,hi,zero_mul,add_zero] at e
    rcases side with h | h <;> nlinarith
  exact Or.inr hi

/-- Two paths moving across one another necessarily meet. The second path
runs between the levels of the top and bottom sides, and the first between
the left and right sides. Neither path is required to be simple. -/
theorem crossing {p q : I → ℂ} (hp : Continuous p) (hq : Continuous q)
    (x : ∀ s, (p 0).re < (q s).re ∧ (q s).re < (p 1).re)
    (y : ∀ t, (q 0).im < (p t).im ∧ (p t).im < (q 1).im) :
    ∃ t s, p t = q s := by
  by_contra! h
  let f (z : I × I) := (p z.1 - q z.2)/(p 0 - q z.2)
  have ne t s : p t - q s ≠ 0 := sub_ne_zero.mpr (h t s)
  have cf : Continuous f :=
    ((hp.comp continuous_fst).sub (hq.comp continuous_snd)).div
      (continuous_const.sub (hq.comp continuous_snd)) (fun z => ne _ _)
  obtain ⟨a,ha,earg,principal⟩ := lift_angle f cf
    (fun z => div_ne_zero (ne _ _) (ne _ _)) (fun s => div_self (ne _ _))
  have neg : a 0 < 0 := by
    rw [principal 0 (fun t => slit (ne _ _) (Or.inl
      ⟨sub_pos.mpr (y t).1,sub_pos.mpr (y 0).1⟩))]
    apply Complex.arg_neg_iff.mpr
    dsimp [f]
    rw [Complex.div_im]
    apply sub_neg.mpr
    have hv := Complex.normSq_pos.mpr (ne 0 0)
    exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr (y 1).1)
      (sub_neg.mpr (x 0).1)) hv).trans (div_pos (mul_pos (sub_pos.mpr (x 0).2)
      (sub_pos.mpr (y 0).1)) hv)
  have pos : 0 ≤ a 1 := by
    rw [principal 1 (fun t => slit (ne _ _) (Or.inr
      ⟨sub_neg.mpr (y t).2,sub_neg.mpr (y 0).2⟩))]
    apply Complex.arg_nonneg_iff.mpr
    dsimp [f]
    rw [Complex.div_im]
    apply sub_nonneg.mpr
    have hv := Complex.normSq_pos.mpr (ne 0 1)
    exact ((div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr (x 1).2)
      (sub_neg.mpr (y 0).2)) hv).trans (div_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr (y 1).2) (sub_neg.mpr (x 1).1)) hv)).le
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    ha.continuousOn ⟨neg.le,pos⟩
  have he := earg s
  rw [hs,Circle.exp_zero] at he
  have e := Circle.arg_exp (Complex.neg_pi_lt_arg (f (1,s))) (Complex.arg_le_pi _)
  rw [← he,OneMemClass.coe_one, Complex.arg_one] at e
  obtain ⟨nonneg,zero⟩ := Complex.arg_eq_zero_iff.mp e.symm
  have eq := congrArg Complex.re (div_mul_cancel₀ (p 1 - q s) (ne 0 s))
  change (f (1,s) * (p 0 - q s)).re = _ at eq
  rw [Complex.mul_re,zero,zero_mul,sub_zero] at eq
  have bad := mul_nonpos_of_nonneg_of_nonpos nonneg (sub_neg.mpr (x s).1).le
  rw [← Complex.sub_re,eq] at bad
  exact (sub_pos.mpr (x s).2).not_ge bad

end Tube

end BrownianGeometry
