import BrownianGeometry.Exit

/-!
# Restarting before exit

The first exit from the smaller disk takes place inside the domain.
Restarting there leaves exactly the unused part of the original clock.
-/

open Set Metric

namespace BrownianGeometry

/-- Restarting at any time up to which the whole path stays in Ω. -/
theorem exit_restart {b : ℝ → ℂ} {Ω : Set ℂ} {T : ℝ}
    (ho : IsOpen Ω) (hc : ContinuousOn b (Ici 0)) (hb : b 0 ∈ Ω)
    (he : ∃ t, 0 ≤ t ∧ b t ∉ Ω) (ht : 0 ≤ T) (hi : MapsTo b (Icc 0 T) Ω) :
    T + exitTime Ω (fun s ↦ b (T + s)) = exitTime Ω b := by
  obtain ⟨pos, edge, inside⟩ := first_exit ho hc hb he
  rw [ho.frontier_eq] at edge
  have before : T < exitTime Ω b :=
    lt_of_not_ge fun h ↦ edge.2 (hi ⟨pos.le, h⟩)
  let c := fun s ↦ b (T + s)
  have cont : ContinuousOn c (Ici 0) :=
    hc.comp (continuous_const.add continuous_id).continuousOn
      (fun _ hs ↦ add_nonneg ht hs)
  have start : c 0 ∈ Ω := by simpa [c] using hi (right_mem_Icc.mpr ht)
  have out : c (exitTime Ω b - T) ∉ Ω := by simpa [c] using edge.2
  obtain ⟨elapsed, contact, prior⟩ :=
    first_exit ho cont start ⟨_, sub_nonneg.mpr before.le, out⟩
  rw [ho.frontier_eq] at contact
  change T + exitTime Ω c = exitTime Ω b
  apply le_antisymm
  · rw [add_comm, ← le_sub_iff_add_le]
    exact le_of_not_gt fun h ↦ out (prior ⟨sub_nonneg.mpr before.le, h⟩)
  · exact le_of_not_gt fun h ↦ contact.2 (inside ⟨add_nonneg ht elapsed.le, h⟩)

/-- The closed interval includes the first point on the small circle. -/
theorem before_small_exit {b : ℝ → ℂ} {Ω : Set ℂ} {z : ℂ} {R : ℝ}
    (hc : ContinuousOn b (Ici 0)) (hb : b 0 = z) (hr : 0 < R)
    (he : ∃ t, 0 ≤ t ∧ b t ∉ Ω) (fit : closedBall z R ⊆ Ω) :
    MapsTo b (Icc 0 (exitTime (ball z R) b)) Ω := by
  obtain ⟨t, ht, out⟩ := he
  have start : b 0 ∈ ball z R := hb.symm ▸ mem_ball_self hr
  have leave : b t ∉ ball z R := fun h ↦ out (fit (ball_subset_closedBall h))
  obtain ⟨_, edge, inside⟩ := first_exit isOpen_ball hc start ⟨t, ht, leave⟩
  intro s hs
  apply fit
  rcases hs.2.eq_or_lt with rfl | lt
  · rw [frontier_ball z hr.ne'] at edge
    exact sphere_subset_closedBall edge
  · exact ball_subset_closedBall (inside ⟨hs.1, lt⟩)

end BrownianGeometry
