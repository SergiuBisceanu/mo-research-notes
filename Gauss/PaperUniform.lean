import Gauss.PaperHarmonics

/-!
Uniform error bounds in the angular variable. Divide out the exact
powers of ρ algebraically, then bound the continuous remainder functions
in a neighborhood of the compact circle ρ = 0.
-/

namespace Gauss.PaperPowers

open Real Filter Topology Limit
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))
attribute [local fun_prop] Real.Angle.continuous_cos Real.Angle.continuous_sin

private def slope (a : Real.Angle) := 3*a.cos - √3*a.sin
private def offset (a : Real.Angle) := a.cos - √3*a.sin

private def rP (ρ : ℝ) (a : Real.Angle) :=
  -3 - 2*ρ*(a.cos^3-3*a.cos*a.sin^2)
private def rX (ρ : ℝ) (a : Real.Angle) :=
  -(slope a * offset a)/X ρ a
private def rE (ρ : ℝ) (a : Real.Angle) :=
  (3*rX ρ a - g a*ρ*rP ρ a)/P ρ a
private def rF (ρ : ℝ) (a : Real.Angle) :=
  (-3*(3+ρ*h a)/P ρ a - h a*ρ*rP ρ a)/P ρ a

private theorem product_eq (ρ : ℝ) (a : Real.Angle) : P ρ a = 1 + ρ^2*rP ρ a := by
  have he := Correction.product (ρ*a.cos) (ρ*a.sin)
  rw [Bridge.polar_R] at he
  rw [show P ρ a = Correction.P (ρ*a.cos) (ρ*a.sin) by rfl,he,rP]
  ring

private theorem expansions {ρ : ℝ} {a : Real.Angle} (hx : X ρ a ≠ 0) (hp : P ρ a ≠ 0) :
    1 - Z ρ a / X ρ a - ρ*slope a = ρ^2*rX ρ a ∧
    E ρ a - g a = ρ*rE ρ a ∧ F ρ a - h a = ρ*rF ρ a := by
  have hx' : X ρ a = 1 + ρ*offset a := by unfold X offset; ring
  have hz : X ρ a - Z ρ a = ρ*slope a := by unfold X Z slope; ring
  have hq : slope a / X ρ a = slope a + ρ*rX ρ a := by
    unfold rX
    field_simp
    linear_combination -slope a * hx'
  refine ⟨?_,?_,?_⟩
  · rw [show 1-Z ρ a/X ρ a = ρ*(slope a/X ρ a) by field_simp; linear_combination hz,hq]
    ring
  · rw [E,show 3*a.cos - √3*a.sin = slope a by rfl, mul_div_assoc,hq,rE,
      show g a = h a + 3*slope a by rfl]
    field_simp
    linear_combination -(h a + 3*slope a)*product_eq ρ a
  · rw [F,rF]
    field_simp
    linear_combination -(h a*P ρ a)*product_eq ρ a

private theorem uniform_of_local {p : ℝ × Real.Angle → Prop}
    (h : ∀ a, ∀ᶠ s in 𝓝 ((0:ℝ),a), p s) : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ a, p (ρ,a) := by
  have hs : ({0} : Set ℝ) ×ˢ (Set.univ : Set Real.Angle) ⊆ interior {s | p s} := by
    rintro ⟨ρ,a⟩ ⟨(rfl : ρ = 0),_⟩
    exact mem_interior_iff_mem_nhds.mpr (h a)
  obtain ⟨u,v,ho,_,hu,hv,ht⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hs
  filter_upwards [ho.mem_nhds (hu rfl)] with ρ hρ a
  exact interior_subset (ht (show (ρ,a) ∈ u ×ˢ v from ⟨hρ,hv (Set.mem_univ _)⟩))

private def total (s : ℝ × Real.Angle) :=
  |rP s.1 s.2| + |rX s.1 s.2| + |rE s.1 s.2| + |rF s.1 s.2|

private theorem total_cont (a : Real.Angle) : ContinuousAt total (0,a) := by
  unfold total rF rE rX rP slope offset
  fun_prop (disch := simp)

/-- One constant and one neighborhood of zero work for all phases and
for the two second-order and two first-order estimates in the proof. -/
theorem uniform_errors :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ a : Real.Angle,
      |P ρ a - 1| ≤ C * ρ^2 ∧
      |1 - Z ρ a / X ρ a - ρ*(3*a.cos-√3*a.sin)| ≤ C * ρ^2 ∧
      |E ρ a - g a| ≤ C * |ρ| ∧ |F ρ a - h a| ≤ C * |ρ| := by
  have hc : Continuous (fun a => total (0,a)) := continuous_iff_continuousAt.mpr fun a =>
    (total_cont a).comp (show ContinuousAt (fun b : Real.Angle => ((0:ℝ),b)) a by fun_prop)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let C := |B|+1
  have ht : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ a : Real.Angle, X ρ a ≠ 0 ∧ P ρ a ≠ 0 ∧ total (ρ,a) < C := by
    refine uniform_of_local (p := fun s => X s.1 s.2 ≠ 0 ∧ P s.1 s.2 ≠ 0 ∧ total s < C) ?_
    intro a
    have hu : total (0,a) < C := by
      have hh := hB a (Set.mem_univ _)
      rw [Real.norm_eq_abs] at hh
      unfold C
      linarith [le_abs_self (total (0,a)),le_abs_self B]
    exact (continuous_X.continuousAt.eventually_ne (by simp)).and
      ((continuous_P.continuousAt.eventually_ne (by simp)).and
        ((total_cont a).eventually_lt_const hu))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [ht] with ρ hρ a
  obtain ⟨hx,hp,hb⟩ := hρ a
  obtain ⟨hX,hE,hF⟩ := expansions hx hp
  change |rP ρ a|+|rX ρ a|+|rE ρ a|+|rF ρ a| < C at hb
  have hP : P ρ a - 1 = ρ^2*rP ρ a := by rw [product_eq]; ring
  rw [hP,show 3*a.cos-√3*a.sin = slope a by rfl,hX,hE,hF]
  simp only [abs_mul,abs_pow,sq_abs]
  rw [mul_comm C,mul_comm C]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (sq_nonneg _),mul_le_mul_of_nonneg_left ?_ (sq_nonneg _),
    mul_le_mul_of_nonneg_left ?_ (abs_nonneg _),mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)⟩ <;>
    linarith only [hb,abs_nonneg (rP ρ a),abs_nonneg (rX ρ a),abs_nonneg (rE ρ a),abs_nonneg (rF ρ a)]

end
end Gauss.PaperPowers
