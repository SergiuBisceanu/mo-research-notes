import BrownianGeometry.SupportArc

/-! # Two real order maps give a boundary correspondence

On each open semicircle, transport the real coordinate. An increasing
homeomorphism of the line preserves both ends. The two definitions
therefore agree continuously at each pole.
-/

open Filter MeasureTheory Set Metric Real Topology

namespace BrownianGeometry.Jordan
noncomputable section

variable {e f : ℂ ≃ₜ ℂ} {s : ℂ}

private theorem point_pole (e : ℂ ≃ₜ ℂ) (a c : ℝ) (l : Filter ℝ)
    (inv : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0)) (sgn : ∀ᶠ t in l, t / |t| = c ∧ t ≠ 0) :
    Tendsto (point e a) l (𝓝 (e.symm ⟨0,c⟩)) := by
  let G := fun u : ℝ => ((↑(a * |u|) : ℂ) + ↑c * Complex.I) / ↑√(u^2+1)
  have hc : Continuous G := by
    refine Continuous.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro t
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h0 : G 0 = ⟨0,c⟩ := by apply Complex.ext <;> simp [G]
  rw [← h0]
  apply ((e.symm.continuous.tendsto _).comp ((hc.tendsto 0).comp inv)).congr'
  filter_upwards [sgn] with t ht
  apply e.injective
  simp only [Function.comp_apply,e.apply_symm_apply]
  have eq : √(1+t^2) = √(t⁻¹^2+1) * |t| := by
    rw [← Real.sqrt_sq_eq_abs t,← Real.sqrt_mul (by positivity)]
    congr 1
    have := ht.2
    field_simp
  have n := ht.2
  have n' := abs_ne_zero.mpr n
  apply Complex.ext
  · rw [point_re,eq]
    simp [G,Complex.div_ofReal_re,abs_inv]
    field_simp
    rw [sq_abs]
  · rw [point_im,eq]
    simp [G,Complex.div_ofReal_im,←ht.1]
    field_simp

theorem point_top (e : ℂ ≃ₜ ℂ) (a : ℝ) :
    Tendsto (point e a) atTop (𝓝 (e.symm Complex.I)) := by
  refine point_pole e a 1 _ tendsto_inv_atTop_zero ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact ⟨by rw [abs_of_pos ht,div_self ht.ne'],ht.ne'⟩

theorem point_bot (e : ℂ ≃ₜ ℂ) (a : ℝ) :
    Tendsto (point e a) atBot (𝓝 (e.symm (-Complex.I))) := by
  rw [show -Complex.I = ⟨0,-1⟩ from Complex.ext (by simp) (by simp)]
  refine point_pole e a (-1) _ tendsto_inv_atBot_zero ?_
  filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
  exact ⟨by rw [abs_of_neg ht,div_neg,div_self ht.ne],ht.ne⟩

def rimMap (e f : ℂ ≃ₜ ℂ) (L R : ℝ ≃o ℝ) (z : ℂ) : ℂ :=
  if (e z).re < 0 then point f (-1) (L (position e z))
  else if 0 < (e z).re then point f 1 (R (position e z))
  else f.symm (e z)

variable (e f) (L R : ℝ ≃o ℝ)

theorem rimMap_meas : Measurable (rimMap e f L R) :=
  Measurable.ite (measurableSet_lt
    (Complex.continuous_re.comp e.continuous).measurable measurable_const)
    ((point_continuous f _).measurable.comp (L.continuous.measurable.comp (position_measurable e)))
    (Measurable.ite (measurableSet_lt measurable_const
      (Complex.continuous_re.comp e.continuous).measurable)
      ((point_continuous f _).measurable.comp (R.continuous.measurable.comp (position_measurable e)))
      (f.symm.continuous.comp e.continuous).measurable)

theorem rimMap_left (hz : s ∈ leftArc e) :
    rimMap e f L R s = point f (-1) (L (position e s)) := if_pos hz.2

theorem rimMap_right (hz : s ∈ rightArc e) :
    rimMap e f L R s = point f 1 (R (position e s)) := by
  simp [rimMap,hz.2.not_gt,hz.2]

@[simp] theorem rimMap_top : rimMap e f L R (e.symm Complex.I) = f.symm Complex.I := by
  simp [rimMap]

@[simp] theorem rimMap_bot : rimMap e f L R (e.symm (-Complex.I)) = f.symm (-Complex.I) := by
  simp [rimMap]

private theorem continuous_pole {x : ℂ} (pole : x = Complex.I ∨ x = -Complex.I) :
    ContinuousAt (rimMap e f L R) (e.symm x) := by
  let S := {z : ℂ | (e z).re ≠ 0}
  let l := 𝓝[S] (e.symm x)
  have he : Tendsto e l (𝓝 x) := by
    simpa using (e.continuous.tendsto (e.symm x)).mono_left
      (nhdsWithin_le_nhds (s := S))
  have re : x.re = 0 := by rcases pole with rfl|rfl <;> simp
  have sm : Tendsto (fun z => |(e z).re|) l (𝓝[>] 0) := by
    have hh := ((Complex.continuous_re.tendsto _).comp he).abs
    rw [re,abs_zero] at hh
    exact tendsto_nhdsWithin_iff.mpr ⟨hh,(show ∀ᶠ z in l, z ∈ S from
      self_mem_nhdsWithin).mono fun _ hz => abs_pos.mpr hz⟩
  have near (a : ℝ) (ψ : ℝ ≃o ℝ) :
      Tendsto (fun z => point f a (ψ (position e z))) l (𝓝 (f.symm x)) := by
    have im := (Complex.continuous_im.tendsto _).comp he
    rcases pole with rfl|rfl
    · have hp : Tendsto (position e) l atTop := by
        unfold position
        simp only [div_eq_mul_inv]
        exact Tendsto.pos_mul_atTop (by simp : 0 < Complex.I.im) im sm.inv_tendsto_nhdsGT_zero
      exact (point_top f a).comp (ψ.tendsto_atTop.comp hp)
    · have hp : Tendsto (position e) l atBot := by
        unfold position
        simp only [div_eq_mul_inv]
        exact Tendsto.neg_mul_atTop (by simp : (-Complex.I).im < 0) im sm.inv_tendsto_nhdsGT_zero
      exact (point_bot f a).comp (ψ.tendsto_atBot.comp hp)
  have plain : Tendsto (f.symm ∘ e) (𝓝 (e.symm x)) (𝓝 (f.symm x)) := by
    simpa using (f.symm.continuous.comp e.continuous).tendsto (e.symm x)
  rw [ContinuousAt,show rimMap e f L R (e.symm x) = f.symm x by simp [rimMap,re]]
  intro U hu
  have h₁ := (near (-1) L).eventually (show ∀ᶠ v in 𝓝 (f.symm x), v ∈ U from hu)
  have h₂ := (near 1 R).eventually (show ∀ᶠ v in 𝓝 (f.symm x), v ∈ U from hu)
  change ∀ᶠ z in 𝓝 (e.symm x), rimMap e f L R z ∈ U
  filter_upwards [eventually_nhdsWithin_iff.mp h₁, eventually_nhdsWithin_iff.mp h₂,
    plain.eventually (show ∀ᶠ v in 𝓝 (f.symm x), v ∈ U from hu)] with z hl hr hh
  unfold rimMap
  split
  next hz => exact hl hz.ne
  split
  next hz => exact hr hz.ne'
  exact hh

theorem rimMap_cont : ContinuousOn (rimMap e f L R) (frontier (region e)) := by
  intro z hz
  rcases eq_or_ne z (e.symm Complex.I) with rfl|hp
  · exact (continuous_pole e f L R (Or.inl rfl)).continuousWithinAt
  rcases eq_or_ne z (e.symm (-Complex.I)) with rfl|hq
  · exact (continuous_pole e f L R (Or.inr rfl)).continuousWithinAt
  rcases arcs_cover e hz hq hp with l|r
  · apply ContinuousAt.continuousWithinAt
    apply ((point_continuous f (-1)).continuousAt.comp
      (L.continuous.continuousAt.comp (position_continuous e l.2.ne))).congr
    filter_upwards [(isOpen_lt (Complex.continuous_re.comp e.continuous)
      (continuous_const (y := 0))).mem_nhds l.2] with w hw
    exact (if_pos hw).symm
  · apply ContinuousAt.continuousWithinAt
    apply ((point_continuous f 1).continuousAt.comp
      (R.continuous.continuousAt.comp (position_continuous e r.2.ne'))).congr
    filter_upwards [(isOpen_lt (continuous_const (y := 0))
      (Complex.continuous_re.comp e.continuous)).mem_nhds r.2] with w hw
    change 0 < (e w).re at hw
    simp [rimMap,hw,hw.not_gt]

theorem rimMap_inverse {z : ℂ} (hz : z ∈ frontier (region e)) :
    rimMap e f L R z ∈ frontier (region f) ∧
      rimMap f e L.symm R.symm (rimMap e f L R z) = z := by
  rcases eq_or_ne z (e.symm Complex.I) with rfl|hp
  · simp [frontier_iff]
  rcases eq_or_ne z (e.symm (-Complex.I)) with rfl|hq
  · simp [frontier_iff]
  rcases arcs_cover e hz hq hp with l|r
  · rw [rimMap_left e f _ _ l,rimMap_left f e _ _ (point_left f _),
      position_point f (by norm_num : |(-1 : ℝ)| = 1),L.symm_apply_apply,point_position_left e l]
    exact ⟨(point_left f _).1,rfl⟩
  · rw [rimMap_right e f _ _ r,rimMap_right f e _ _ (point_right f _),
      position_point f (by norm_num : |(1 : ℝ)| = 1),R.symm_apply_apply,point_position_right e r]
    exact ⟨(point_right f _).1,rfl⟩

theorem rimMap_bij :
    BijOn (rimMap e f L R) (frontier (region e)) (frontier (region f)) := by
  have inv := fun z hz => rimMap_inverse e f L R (z := z) hz
  refine ⟨fun _ h => (inv _ h).1,fun z hz y hy eq => ?_,fun z hz => ?_⟩
  · rw [← (inv _ hz).2,← (inv _ hy).2,eq]
  · have i := rimMap_inverse f e L.symm R.symm hz
    exact ⟨_,i.1,i.2⟩

end
end BrownianGeometry.Jordan
