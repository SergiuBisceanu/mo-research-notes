import BrownianGeometry.SupportCrossing
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
The angle argument of MoorePods.Angles and MoorePods.Side works for a
single continuous crossing, with no restriction on self-intersections.
Follow the direction from a probe to the moving point, relative to its
initial direction. Its lifted angle at the far endpoint is never zero.
-/

open Complex Set
open scoped ComplexConjugate

namespace BrownianGeometry
namespace Tube

private lemma projection (x y z : ℂ) :
    dist y z ^ 2 = normSq (y - x) + dist z x ^ 2 - 2 * ((y - x) * conj (z - x)).re := by
  rw [dist_eq, dist_eq, Complex.sq_norm, Complex.sq_norm,
    ← sub_sub_sub_cancel_right y z x, normSq_sub]

private lemma real_ratio {a b x : ℂ} (hbx : b ≠ x)
    (hi : ((a - x) / (b - x)).im = 0) :
    a - x = (((a - x) / (b - x)).re : ℂ) * (b - x) := by
  have eq : (((a - x) / (b - x)).re : ℂ) = (a - x) / (b - x) := Complex.ext rfl hi.symm
  rw [eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hbx)]

/-- On the boundary no two displacements can point in opposite directions. -/
theorem slit_of_boundary {a b x z : ℂ} {r : ℝ} (ha : dist a z ≤ r)
    (hb : dist b z ≤ r) (hx : dist x z = r) (hax : a ≠ x) (hbx : b ≠ x) :
    (a - x) / (b - x) ∈ Complex.slitPlane := by
  have pos (y : ℂ) (hy : dist y z ≤ r) (hne : y ≠ x) :
      0 < ((y - x) * conj (z - x)).re := by
    have h := pow_le_pow_left₀ dist_nonneg hy 2
    rw [projection x y z, dist_comm z x, hx] at h
    linarith [normSq_pos.mpr (sub_ne_zero.mpr hne)]
  apply mem_slitPlane_iff.mpr
  by_cases hi : ((a - x) / (b - x)).im = 0
  · have h := pos a ha hax
    rw [real_ratio hbx hi, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
    exact Or.inl (pos_of_mul_pos_left h (pos b hb hbx).le)
  · exact Or.inr hi

/-- Two distinct boundary points cannot be on the same ray from a disk point. -/
theorem arg_ne_zero {a b x z : ℂ} {r : ℝ} (ha : dist a z = r)
    (hb : dist b z = r) (hx : dist x z ≤ r) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    Complex.arg ((a - x) / (b - x)) ≠ 0 := by
  intro h
  obtain ⟨hk, hi⟩ := Complex.arg_eq_zero_iff.mp h
  let k := ((a - x) / (b - x)).re
  have eq : a - x = (k : ℂ) * (b - x) := real_ratio hbx hi
  have kp : 0 < k := hk.lt_of_ne (by
    intro he
    change 0 = k at he
    rw [← he, ofReal_zero, zero_mul] at eq
    exact hax (sub_eq_zero.mp eq))
  have A := projection x a z
  have B := projection x b z
  rw [ha, eq, normSq_mul, normSq_ofReal, mul_assoc (k : ℂ), mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero] at A
  rw [hb] at B
  have product : (k - 1) * (k * normSq (b - x) + (r ^ 2 - dist z x ^ 2)) = 0 := by
    linear_combination k * B - A
  have bound : dist z x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (by rwa [dist_comm]) 2
  have pos := add_pos_of_pos_of_nonneg
    (mul_pos kp (normSq_pos.mpr (sub_ne_zero.mpr hbx))) (sub_nonneg.mpr bound)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right pos.ne')
  rw [he, ofReal_one, one_mul] at eq
  exact hab (sub_left_injective eq)

private theorem sign_constant {X : Type} [TopologicalSpace X] {a : X → ℝ}
    (ha : Continuous a) (hn : ∀ x, a x ≠ 0) : IsLocallyConstant (fun x => 0 < a x) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x => ?_
  rcases (hn x).lt_or_gt with h | h
  · exact ⟨{y | a y < 0}, isOpen_lt ha continuous_const, h,
      fun y hy => propext (iff_of_false (not_lt.mpr (le_of_lt hy)) h.not_gt)⟩
  · exact ⟨{y | 0 < a y}, isOpen_lt continuous_const ha, h,
      fun y hy => propext (iff_of_true hy h)⟩

private theorem arg_sign {y : ℂ} (h : y ∈ Complex.slitPlane) :
    (0 < y.arg) = (0 < y.im) := by
  apply propext
  constructor
  · intro hp
    refine (Complex.arg_nonneg_iff.mp hp.le).lt_of_ne fun e => hp.ne' ?_
    have hr := (Complex.mem_slitPlane_iff.mp h).resolve_right (not_not.mpr e.symm)
    exact Complex.arg_eq_zero_iff.mpr ⟨hr.le, e.symm⟩
  · intro hi
    exact (Complex.arg_nonneg_iff.mpr hi.le).lt_of_ne
      fun e => hi.ne' (Complex.arg_eq_zero_iff.mp e.symm).2


theorem chord_side (γ : unitInterval → ℂ) (hc : Continuous γ)
    (bounds : ∀ t, dist (γ t) 0 ≤ 1) (l : dist (γ 0) 0 = 1)
    (r : dist (γ 1) 0 = 1) (ne : γ 1 ≠ γ 0)
    {X : Type} [TopologicalSpace X] (q : X → ℂ) (hq : Continuous q)
    (inside : ∀ x, dist (q x) 0 ≤ 1) (off : ∀ t x, γ t ≠ q x) :
    ∃ b : X → Prop, IsLocallyConstant b ∧ ∀ x, dist (q x) 0 = 1 →
      b x = (0 < ((γ 1 - q x) / (γ 0 - q x)).im) := by
  let f (p : unitInterval × X) := (γ p.1 - q p.2) / (γ 0 - q p.2)
  have one (x) : f (0, x) = 1 := div_self (sub_ne_zero.mpr (off _ _))
  obtain ⟨a, ha, he, principal⟩ := lift_angle f
    (((hc.comp continuous_fst).sub (hq.comp continuous_snd)).div
      (continuous_const.sub (hq.comp continuous_snd)) (fun _ => sub_ne_zero.mpr (off _ _)))
    (fun p => div_ne_zero (sub_ne_zero.mpr (off _ _)) (sub_ne_zero.mpr (off _ _))) one
  have nonzero (x) : a x ≠ 0 := by
    intro h
    have eq := he x
    rw [h, Circle.exp_zero] at eq
    have e := Circle.arg_exp (Complex.neg_pi_lt_arg (f (1, x))) (Complex.arg_le_pi _)
    rw [← eq, OneMemClass.coe_one, Complex.arg_one] at e
    exact arg_ne_zero r l (inside x) ne (off _ x) (off _ x) e.symm
  refine ⟨_, sign_constant ha nonzero, fun x hx => ?_⟩
  have slit (t : unitInterval) : f (t, x) ∈ Complex.slitPlane :=
    slit_of_boundary (bounds _) (bounds _) hx (off _ x) (off _ x)
  rw [principal x slit]
  exact arg_sign (slit 1)

end Tube
end BrownianGeometry
