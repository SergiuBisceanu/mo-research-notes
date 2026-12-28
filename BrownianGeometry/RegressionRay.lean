import BrownianGeometry.RegressionJump

open MeasureTheory Set Real Topology Filter Metric Complex
open scoped ENNReal

namespace BrownianGeometry
noncomputable section

namespace Edge

variable (z : ℂ) (t : Circle) (b r : ℝ) (ξ : Circle) (p : ℂ)

def rel (ξ : Circle) (p z : ℂ) := (ξ : ℂ)⁻¹ * (p-z)

lemma rel_add : rel ξ (p + r • (ξ : ℂ)) z = rel ξ p z + r := by
  unfold rel
  rw [Complex.real_smul]
  field_simp [ξ.coe_ne_zero]
  ring

lemma rel_sub :
    (rel ξ p (z + b • (t : ℂ))).im = (rel ξ p z).im - b * normalComponent t ξ := by
  simp [rel, normalComponent, inv_eq_conj]
  ring

lemma rel_area :
    areaPair (rel ξ p z) (rel ξ p (z + b • (t : ℂ))) = b * (rel t p z).im := by
  have he : areaPair (rel ξ p z) (rel ξ p (z + b • (t : ℂ))) =
      ((p - (z + b • (t : ℂ))) * (starRingEnd ℂ) (p-z)).im := by
    have hh : (rel ξ p (z + b • (t : ℂ))) * (starRingEnd ℂ) (rel ξ p z) =
        (p - (z + b • (t : ℂ))) * (starRingEnd ℂ) (p-z) := by
      unfold rel
      rw [map_mul, ← inv_eq_conj (show ‖(ξ : ℂ)⁻¹‖ = 1 by simp), inv_inv]
      field_simp [ξ.coe_ne_zero]
    rw [← hh]
    simp [areaPair]
    ring
  rw [he]
  simp [rel, inv_eq_conj]
  ring

lemma rel_start (u : ℂ) :
    (rel ξ (start z t r ξ u) z).im = u.re * normalComponent t ξ ∧
    (rel t (start z t r ξ u) z).im = (r - u.im) * normalComponent t ξ ∧
    (rel t (start z t r ξ u + r • (ξ : ℂ)) z).im = -u.im * normalComponent t ξ := by
  have eq : start z t r ξ u = z + u.re • (t : ℂ) + (u.im - r) • (ξ : ℂ) := by
    rw [start, frame_apply, sub_smul]
    abel
  rw [eq, rel_add, ← eq, end_eq]
  have e (a c : ℝ) (v w : Circle) :
      (rel v (z + a • (v : ℂ) + c • (w : ℂ)) z).im = -c * normalComponent v w := by
    rw [add_right_comm, rel_add]
    simp [rel, normalComponent, inv_eq_conj]
    ring
  rw [eq, e, e]
  simp [rel, normalComponent, inv_eq_conj]
  ring

theorem transverse_ae : ∀ᵐ p : ℂ, (rel ξ p z).im ≠ 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imLm.comp ((ξ : ℂ)⁻¹ • LinearMap.id)
  have hn : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hmem : (ξ : ℂ) * I ∈ LinearMap.ker L := he.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp [L] at hmem
  have h := Measure.addHaar_submodule (volume : Measure ℂ) _ hn
  rw [← measure_preimage_add_right _ (-z)] at h
  filter_upwards [ae_iff.mpr (show volume {p : ℂ | ¬ (p + -z ∉ LinearMap.ker L)} = 0 by
    simpa [preimage] using h)] with p hp
  simpa [L, rel, sub_eq_add_neg] using hp


lemma start_surjective (h : normalComponent t ξ ≠ 0) : Function.Surjective (start z t r ξ) := by
  intro p
  have hd : LinearMap.det (frame t ξ).toLinearMap ≠ 0 := by
    change (frame t ξ).det ≠ 0
    rw [frame_det]
    exact neg_ne_zero.mpr h
  obtain ⟨u,hu⟩ := ((frame t ξ).toLinearMap.equivOfDetNeZero hd).surjective
    (p - (z - r • (ξ : ℂ)))
  change frame t ξ u = _ at hu
  exact ⟨u, by rw [start, hu, add_sub_cancel]⟩

lemma defect_step (hb : 0 ≤ b) (hr : 0 < r) :
    ∀ᵐ p : ℂ, defect (rel ξ p z) (rel ξ p (z + b • (t : ℂ))) -
        defect (rel ξ (p + r • (ξ : ℂ)) z)
          (rel ξ (p + r • (ξ : ℂ)) (z + b • (t : ℂ))) =
      2 * π * crossing z t b r (p,ξ) := by
  filter_upwards [transverse_ae z ξ, transverse_ae (z + b • (t : ℂ)) ξ,
    transverse_ae z t, (measurePreserving_add_right volume
      (r • (ξ : ℂ))).quasiMeasurePreserving.ae (transverse_ae z t)] with p ha hc hp hq
  by_cases hk : normalComponent t ξ = 0
  · have eq : (rel ξ p (z + b • (t : ℂ))).im = (rel ξ p z).im := by rw [rel_sub, hk, mul_zero, sub_zero]
    rw [defect_same ha hc (by rw [eq]), rel_add, rel_add,
      defect_same (by simpa) (by simpa) (by simp [eq, -Complex.real_smul])]
    simp [crossing, indicator, hk]
  obtain ⟨u,rfl⟩ := start_surjective z t r ξ hk p
  have eq : (start z t r ξ u,ξ) ∈ sweep z t b r ↔ u.re ∈ Icc 0 b ∧ u.im ∈ Icc 0 r := by
    rw [mem_sweep]
    exact (start_injective z t r ξ hk).mem_set_image
  obtain ⟨hu,hv,hw⟩ := rel_start z t r ξ u
  rcases hb.eq_or_lt with he | hb
  · subst b
    have hu' : u.re ≠ 0 := left_ne_zero_of_mul (hu ▸ ha : u.re * normalComponent t ξ ≠ 0)
    simp [crossing, eq, hu', defect]
  have hs := defect_diff (a := rel ξ (start z t r ξ u) z)
    (b := rel ξ (start z t r ξ u) (z + b • (t : ℂ)))
    (c := rel ξ (start z t r ξ u + r • (ξ : ℂ)) z)
    (d := rel ξ (start z t r ξ u + r • (ξ : ℂ)) (z + b • (t : ℂ)))
    (n := u.im) hk hb hr hu (by rw [rel_sub, hu, sub_mul]) (by rw [rel_add]; simp)
    (by rw [rel_add]; simp) (by rw [rel_area, hv]; ring) (by rw [rel_area, hw]; ring)
    ha hc (by rw [rel_area]; exact mul_ne_zero hb.ne' hp)
    (by rw [rel_area]; exact mul_ne_zero hb.ne' hq)
  rw [hs, crossing]
  simp [indicator, eq, mul_ite]

end Edge

end
end BrownianGeometry
