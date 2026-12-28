import BrownianGeometry.RegressionRay

open MeasureTheory Set Real Topology Filter Metric Complex
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

namespace Walk

variable {Ω : Set ℂ} {x y z : ℂ}

/-- Total change of argument about p. -/
def turn (w : Walk Ω x y) : ℂ → ℝ :=
  Walk.rec (motive := fun _ _ _ => ℂ → ℝ)
    (fun z t b _ _ p => arg ((p - (z + b • (t : ℂ))) / (p - z)))
    (fun _ _ g k p => g p + k p) w

def traceSet (w : Walk Ω x y) : Set ℂ :=
  Walk.rec (motive := fun _ _ _ => Set ℂ)
    (fun z t b _ _ => (fun a : ℝ => z + a • (t : ℂ)) '' Icc 0 b)
    (fun _ _ g k => g ∪ k) w

lemma turn_join (g : Walk Ω x y) (k : Walk Ω y z) (p : ℂ) :
    (g.join k).turn p = g.turn p + k.turn p := rfl

lemma turn_single (z : ℂ) (t : Circle) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ a ∈ Icc 0 b, z + a • (t : ℂ) ∈ Ω) :
    (edge z t b hb hi).turn = fun p => arg ((p - (z + b • (t : ℂ))) / (p - z)) := rfl

lemma trace_single (z : ℂ) (t : Circle) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ a ∈ Icc 0 b, z + a • (t : ℂ) ∈ Ω) :
    (edge z t b hb hi).traceSet = (fun a : ℝ => z + a • (t : ℂ)) '' Icc 0 b := rfl

theorem trace_inside (g : Walk Ω x y) : g.traceSet ⊆ Ω := by
  induction g with
  | edge z t b hb hi => exact image_subset_iff.mpr hi
  | join p q hp hq => exact union_subset hp hq

theorem trace_compact (g : Walk Ω x y) : IsCompact g.traceSet := by
  induction g with
  | edge z t b hb hi => rw [trace_single]; exact isCompact_Icc.image (by fun_prop)
  | join p q hp hq => exact hp.union hq

theorem trace_null (g : Walk Ω x y) : volume g.traceSet = 0 := by
  induction g with
  | edge z t b hb hi =>
    suffices he : ∀ᵐ p : ℂ, p ∉ (fun a : ℝ => z + a • (t : ℂ)) '' Icc 0 b by
      simpa only [not_not, setOf_mem_eq, trace_single] using ae_iff.mp he
    filter_upwards [Edge.transverse_ae z t] with p hp
    rintro ⟨a, _, rfl⟩
    exact hp (by simp [Edge.rel, mul_left_comm (↑t : ℂ)⁻¹])
  | join p q hp hq => exact measure_union_null hp hq

theorem turn_measurable (g : Walk Ω x y) : Measurable g.turn := by
  induction g with
  | edge z t b hb hi =>
    simp only [turn_single]
    exact measurable_arg.comp (by fun_prop)
  | join p q hp hq => exact hp.add hq

theorem turn_edge (g : Walk Ω x y) (ξ : Circle) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p : ℂ, g.turn p - (arg (Edge.rel ξ p y) - arg (Edge.rel ξ p x)) -
      (g.turn (p + r • (ξ : ℂ)) -
        (arg (Edge.rel ξ (p + r • (ξ : ℂ)) y) - arg (Edge.rel ξ (p + r • (ξ : ℂ)) x))) =
      2 * π * g.cross r (p,ξ) := by
  induction g with
  | edge z t b hb hi =>
    have eq (p y : ℂ) : Edge.rel ξ p y / Edge.rel ξ p z = (p-y)/(p-z) :=
      mul_div_mul_left _ _ (inv_ne_zero ξ.coe_ne_zero)
    filter_upwards [Edge.defect_step z t b r ξ hb hr] with p he
    simpa only [Edge.defect, eq, turn_single, cross] using he
  | join p q hp hq =>
    filter_upwards [hp, hq] with w hw hw'
    simp only [turn_join, cross_join, mul_add]
    linarith

theorem turn_cross (g : Walk Ω x x) (ξ : Circle) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p : ℂ, g.turn p - g.turn (p + r • (ξ : ℂ)) = 2 * π * g.cross r (p,ξ) := by
  simpa only [sub_self, sub_zero] using g.turn_edge ξ hr

theorem turn_mod (g : Walk Ω x y) {p : ℂ} (hp : p ∉ g.traceSet) :
    (g.turn p : Real.Angle) = (arg (p-y) : Real.Angle) - arg (p-x) := by
  induction g with
  | edge z t b hb hi =>
    have e : p ≠ z + b • (t : ℂ) := fun h =>
      hp ⟨b, right_mem_Icc.mpr hb, h.symm⟩
    have e' : p ≠ z := fun h => hp ⟨0, left_mem_Icc.mpr hb, by simp [h]⟩
    exact arg_div_coe_angle (sub_ne_zero.mpr e) (sub_ne_zero.mpr e')
  | join p q hp' hq' =>
    rw [turn_join, Real.Angle.coe_add, hp' (fun h => hp (.inl h)), hq' (fun h => hp (.inr h))]
    abel

theorem turn_bound (g : Walk Ω x y) : ∃ n : ℕ, ∀ p : ℂ, |g.turn p| ≤ 2 * π * n := by
  induction g with
  | edge z t b hb hi =>
    refine ⟨1, fun p => ?_⟩
    rw [turn_single, Nat.cast_one, mul_one]
    exact (abs_arg_le_pi _).trans (by linarith [Real.pi_pos])
  | join p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n, fun w => ?_⟩
    rw [turn_join, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hm w) (hn w))


theorem turn_levels (g : Walk Ω x x) :
    ∃ (n : ℕ) (c : Fin n → ℤ), Function.Injective c ∧
      ∀ p ∉ g.traceSet, ∃ i, g.turn p = 2 * π * c i := by
  obtain ⟨N,hN⟩ := g.turn_bound
  let s := Finset.Icc (-(N : ℤ)) N
  refine ⟨s.card, fun i => (s.equivFin.symm i).1, fun _ _ he =>
    s.equivFin.symm.injective (Subtype.ext he), ?_⟩
  intro p hp
  have he : (g.turn p : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
    rw [g.turn_mod hp, sub_self, Real.Angle.coe_zero]
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp he
  rw [sub_zero] at hk
  have pos : 0 < 2 * π := by positivity
  have h₁ := abs_le.mp (hN p)
  have hl : -(N : ℝ) ≤ k := (mul_le_mul_iff_right₀ pos).mp (by linarith)
  have hu : (k : ℝ) ≤ N := (mul_le_mul_iff_right₀ pos).mp (by linarith)
  have mem : k ∈ s := Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  exact ⟨s.equivFin ⟨k,mem⟩, by simp only [Equiv.symm_apply_apply, hk]⟩

private lemma turn_slit (p z : ℂ) (t : Circle) (b : ℝ) (hb : 0 ≤ b)
    (hp : p ∉ (fun a : ℝ => z + a • (t : ℂ)) '' Icc 0 b) :
    (p - (z + b • (t : ℂ))) / (p - z) ∈ slitPlane := by
  have he : p ≠ z := fun h => hp ⟨0, left_mem_Icc.mpr hb, by simp [h]⟩
  let w := (p - (z + b • (t : ℂ))) / (p - z)
  by_contra hn
  obtain ⟨hr,hi⟩ := not_or.mp (mt mem_slitPlane_iff.mpr hn)
  have hle : w.re ≤ 0 := le_of_not_gt hr
  have hw : w = (w.re : ℂ) := Complex.ext rfl (not_not.mp hi)
  have hpos : 0 < 1 - w.re := by linarith
  have hdiv : w * (p-z) = p - (z + b • (t : ℂ)) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  rw [hw, Complex.real_smul] at hdiv
  refine hp ⟨b / (1 - w.re), ⟨div_nonneg hb hpos.le,
    (div_le_iff₀ hpos).mpr (by nlinarith)⟩, ?_⟩
  have hm : (1 - (w.re : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  dsimp only
  rw [Complex.real_smul, ofReal_div, ofReal_sub, ofReal_one]
  field_simp
  linear_combination hdiv

theorem turn_continuous (g : Walk Ω x y) {p : ℂ} (hp : p ∉ g.traceSet) :
    ContinuousAt g.turn p := by
  induction g with
  | edge z t b hb hi =>
    have he : p ≠ z := fun h => hp ⟨0, left_mem_Icc.mpr hb, by simp [h]⟩
    exact (continuousAt_arg (turn_slit p z t b hb hp)).comp (f := fun w =>
      (w - (z + b • (t : ℂ))) / (w - z))
      ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr he))
  | join p q hp' hq' => exact (hp' (fun h => hp (.inl h))).add (hq' (fun h => hp (.inr h)))

theorem turn_far (g : Walk Ω x y) : Tendsto g.turn (cocompact ℂ) (𝓝 0) := by
  induction g with
  | edge z t b hb hi =>
    let y := z + b • (t : ℂ)
    have hsub : Tendsto (fun p : ℂ => p-z) (cocompact ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [dist_eq_norm] using tendsto_dist_right_cocompact_atTop z
    have hratio : Tendsto (fun p : ℂ => (p-y)/(p-z)) (cocompact ℂ) (𝓝 1) := by
      have hh := (tendsto_inv₀_cobounded.comp hsub).const_mul (z-y)
      rw [mul_zero] at hh
      have h := hh.const_add 1
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [(isCompact_singleton (x := z)).compl_mem_cocompact] with w hw
      have hn : w-z ≠ 0 := sub_ne_zero.mpr hw
      simp only [Function.comp_apply]
      field_simp
      ring
    simpa only [arg_one] using (continuousAt_arg (show (1 : ℂ) ∈ slitPlane by simp)).tendsto.comp
      hratio
  | join p q hp hq => simpa only [add_zero] using hp.add hq

end Walk

end
end BrownianGeometry
