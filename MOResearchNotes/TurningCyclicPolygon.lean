import Mathlib

/-! Gap formulas for the turning hull. The finite area model is the shoelace sum
after splitting angular gaps. The compact error estimate is an explicit input. -/
namespace MOResearchNotes.TurningCyclicPolygon
open Filter Topology
open scoped BigOperators

noncomputable def initial {ι} (s : Finset ι) (u : ι → ℝ) (c : ℝ) :=
  c * ∑ j ∈ s, Real.sin (u j)

noncomputable def variation {ι} (s : Finset ι) (u : ι → ℝ) (c : ℝ) :=
  c * ∑ j ∈ s, (1-Real.cos (u j))

noncomputable def splitArea {ι} (s : Finset ι) (u : ι → ℝ) (c t : ℝ) :=
  c * ∑ j ∈ s, (Real.sin t + Real.sin (u j-t))

theorem exact_area {ι} (s : Finset ι) (u : ι → ℝ) (c t : ℝ) :
    splitArea s u c t = initial s u c * Real.cos t + variation s u c * Real.sin t := by
  simp only [splitArea, initial, variation]
  have h (j : ι) : Real.sin t + Real.sin (u j - t) =
        Real.sin (u j)*Real.cos t + (1-Real.cos (u j))*Real.sin t := by
    rw [Real.sin_sub]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

theorem first_variation {ι} (s : Finset ι) (u : ι → ℝ) (c : ℝ) :
    HasDerivAt (splitArea s u c) (variation s u c) 0 := by
  simp_rw [funext (exact_area s u c)]
  simpa using ((Real.hasDerivAt_cos 0).const_mul (initial s u c)).add
    ((Real.hasDerivAt_sin 0).const_mul (variation s u c))

theorem squared_chord (R u : ℝ) :
    R^2/2*(1-Real.cos u)=(2*R*Real.sin (u/2))^2/4 := by
  have hc := Real.cos_two_mul (u/2)
  rw [show 2*(u/2) = u by ring] at hc
  rw [hc]
  linear_combination -(R^2) * (Real.sin_sq_add_cos_sq (u/2))

theorem variation_eq_quarter {ι} (s : Finset ι) (u : ι → ℝ) (R : ℝ) :
    variation s u (R^2/2) = (∑ j ∈ s, (2*R*Real.sin (u j/2))^2)/4 := by
  unfold variation
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => squared_chord R (u j)

noncomputable def vertex (R t : ℝ) : ℝ × ℝ := (R*Real.cos t, R*Real.sin t)

noncomputable def edgeArea (v w : ℝ × ℝ) : ℝ := (v.1*w.2-v.2*w.1)/2

theorem circle_edge_area (R a b : ℝ) :
    edgeArea (vertex R a) (vertex R b) = R^2/2*Real.sin (b-a) := by
  simp only [edgeArea, vertex, Real.sin_sub]
  ring

/-- Coordinate shoelace formula for angularly ordered original and turned
vertices before the first crossing of two consecutive angles. -/
theorem interleaved_shoelace {ι} (s : Finset ι) (a u : ι → ℝ) (R t : ℝ) :
    (∑ j ∈ s, (edgeArea (vertex R (a j)) (vertex R (a j+t)) +
      edgeArea (vertex R (a j+t)) (vertex R (a j+u j)))) =
    initial s u (R^2/2)*Real.cos t + variation s u (R^2/2)*Real.sin t := by
  rw [← exact_area]
  unfold splitArea
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [circle_edge_area, add_sub_cancel_left, mul_add]
  rw [show a j+u j-(a j+t)=u j-t by ring]

/-- Passing from the interleaved shoelace expression to a right derivative
requires equality with that expression only up to the first positive gap. -/
theorem right_variation {ι} (s : Finset ι) (u : ι → ℝ) (R : ℝ) (A : ℝ → ℝ)
    (ε : ℝ) (hε : 0<ε)
    (hA : ∀ t, 0≤t → t<ε → A t = splitArea s u (R^2/2) t) :
    HasDerivWithinAt A ((∑ j ∈ s, (2*R*Real.sin (u j/2))^2)/4) (Set.Ioi 0) 0 := by
  rw [← variation_eq_quarter]
  apply (first_variation s u (R^2/2)).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with t ht htε
    exact hA t (le_of_lt ht) htε
  · exact hA 0 le_rfl hε

theorem truncated_gaps {ι} (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (hs : Summable u) :
    Tendsto (fun t : ℝ => ∑' j, min t (u j)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun t j => min t (u j))
    (g := fun _ => (0 : ℝ)) (𝓕 := 𝓝[>] 0) hs (fun j => by
      simpa [min_eq_left (hu j)] using
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).min (tendsto_const_nhds (x := u j))) (by
      filter_upwards [self_mem_nhdsWithin] with t ht j
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_of_lt ht) (hu j))]
      exact min_le_right _ _)
  simpa using h

private theorem one_sub_cos (t : ℝ) : 1-Real.cos t ≤ t^2/2 := by
  have ht := Real.sin_sq_le_sq (x := t/2)
  have hc := Real.cos_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at hc
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

/-- The gap envelope proved by integrating angular distance implies that the
normalized remainder tends to zero, including for uncountably many vertices. -/
theorem second_order_remainder {ι} (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (hs : Summable u)
    (c : ℝ) (hc : 0 ≤ c) (err : ℝ → ℝ)
    (hgeom : ∀ᶠ t in 𝓝[>] 0, |err t| ≤ c*(1-Real.cos t)*(∑' j, min t (u j))) :
    Tendsto (fun t => err t / t^2) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun t : ℝ => (c/2)*(∑' j, min t (u j))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (truncated_gaps u hu hs).const_mul (c/2)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ htop
  filter_upwards [hgeom, self_mem_nhdsWithin] with t ht htpos
  have ht' : 0 < t := htpos
  have hsum : 0 ≤ ∑' j, min t (u j) := tsum_nonneg fun j => le_min ht'.le (hu j)
  rw [abs_div, abs_of_pos (sq_pos_of_pos ht'), div_le_iff₀ (sq_pos_of_pos ht')]
  calc |err t| ≤ c*(1-Real.cos t)*(∑' j, min t (u j)) := ht
       _ ≤ c*(t^2/2)*(∑' j, min t (u j)) := by gcongr; exact one_sub_cos _
       _ = _ := by ring

end MOResearchNotes.TurningCyclicPolygon
