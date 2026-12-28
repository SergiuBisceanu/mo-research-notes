import BrownianGeometry.Schedules

/-!
# Exit law of the whole image path

Take the limit on sequence space. This uses precisely one measurable
function of both records. The radius bound between consecutive contacts
identifies the resulting random point with the one-sided path limit.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric Real Topology

namespace BrownianGeometry
noncomputable section

theorem measurable_cauchy_record : MeasurableSet {a : ℕ → ℂ | CauchySeq a} := by
  simp_rw [cauchySeq_iff_tendsto_dist_atTop_0]
  exact measurableSet_tendsto (𝓝 (0 : ℝ))
    (fun n : ℕ × ℕ => (measurable_pi_apply n.1).dist (measurable_pi_apply n.2))

open Classical in
def recordLimit (a : ℕ → ℂ) : ℂ := if CauchySeq a then limUnder atTop a else 0

theorem recordLimit_eq {a : ℕ → ℂ} {s : ℂ} (ha : Tendsto a atTop (𝓝 s)) :
    recordLimit a = s := by
  rw [recordLimit, if_pos ha.cauchySeq, ha.limUnder_eq]

theorem recordLimit_spec {a : ℕ → ℂ} (ha : CauchySeq a) :
    Tendsto a atTop (𝓝 (recordLimit a)) := by
  obtain ⟨_,hs⟩ := cauchySeq_tendsto_of_complete ha
  rwa [recordLimit_eq hs]

theorem measurable_recordLimit : Measurable recordLimit := by
  classical
  let f (n : ℕ) := {a : ℕ → ℂ | CauchySeq a}.indicator (fun a => a n)
  apply measurable_of_tendsto_metrizable (f := f)
    (fun n => (measurable_pi_apply n).indicator measurable_cauchy_record)
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ca : CauchySeq a
  · simpa [f, ca] using recordLimit_spec ca
  · simp [f,ca,recordLimit]

namespace StripFunction

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {Ω : Set ℂ} {H : ℂ → ℂ} {p q : ℂ} {ρ : ℂ → ℝ}

def landing (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (X : ℝ → W → ℂ) (z : ℂ) (w : W) :=
  recordLimit ((g.window r).record H X z w)

omit [IsProbabilityMeasure μ] in
theorem measurable_landing (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) (z : ℂ) : Measurable (g.landing r X z) :=
  measurable_recordLimit.comp ((g.window r).measurable_record h g.measurable z)

theorem landing_law (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    IdentDistrib (g.landing r X z) (stripExit X (H z)) μ μ := by
  have cmp := (g.joint_samples r h hz).comp measurable_recordLimit
  exact cmp.trans (IdentDistrib.of_ae_eq cmp.aemeasurable_snd
    ((r.clocked h (g.values hz)).mono fun _ hw => recordLimit_eq hw.2))

theorem image_converges (g : StripFunction Ω H p q) (r : StripRadius ρ)
    (h : PlanarMotion F μ X) {z : ℂ} (hz : z ∈ Ω) :
    ∀ᵐ w ∂μ, let b := fun t => z + X t w
      Tendsto (H ∘ b) (𝓝[<] (exitTime Ω b)) (𝓝 (g.landing r X z w)) := by
  have good := (g.joint_samples r h hz).symm.ae_mem_snd measurable_cauchy_record
    ((r.clocked h (g.values hz)).mono fun _ hw => hw.2.cauchySeq)
  filter_upwards [good, g.clocked r h hz] with w hw ht
  exact ht.limit (recordLimit_spec hw)

/-- The strip exit result needs no choice of inverse branch, no assumption
on critical points and no stochastic change of time. -/
theorem image_exit_law (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    {z : ℂ} (hz : z ∈ Ω) :
    ∃ Z : W → ℂ, Measurable Z ∧ μ.map Z = stripLaw μ X (H z) ∧
      ∀ᵐ w ∂μ, let b := fun t => z + X t w
        Tendsto (H ∘ b) (𝓝[<] (exitTime Ω b)) (𝓝 (Z w)) :=
  ⟨_, g.measurable_landing (mesh_fits one_pos) h z, (g.landing_law _ h hz).map_eq,
    g.image_converges _ h hz⟩

end StripFunction
end
end BrownianGeometry
