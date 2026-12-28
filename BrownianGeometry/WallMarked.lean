import BrownianGeometry.WallSymmetry

/-! # The third mark

The first two marks separate the two arcs. A real cut on the left arc
chooses the third. Place its matched height at zero and use the same
orientation on both walls. The resulting probabilities are exactly the
three strip probabilities.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

variable {Ω C A D : Set ℂ} {H back : ℂ → ℂ} {p q : ℂ} {pos : ℂ → ℝ}
variable [IsProbabilityMeasure μ]

theorem normalize_frontier (b : Bool) (d : ℝ) :
    MapsTo (normalize b d) (frontier verticalStrip) (frontier verticalStrip) := by
  have inside : MapsTo (normalize b d) verticalStrip verticalStrip :=
    fun _ hs => normalize_mem b d hs
  rw [isOpen_verticalStrip.frontier_eq]
  exact fun z hz => ⟨inside.closure (normalize_cont b d) hz.1,
    fun hz' => hz.2 (by simpa [verticalStrip] using hz')⟩

theorem WallData.reorient (w : WallData μ X Ω H back) (h : PlanarMotion F μ X)
    (diff : ∀ s ∈ Ω, DifferentiableAt ℂ H s) (b : Bool) (d : ℝ) :
    WallData μ X Ω (normalize b d ∘ H) (back ∘ normalize b (if b then d else -d)) := by
  let a := if b then d else -d
  let K := normalize b a
  refine ⟨w.domain,w.bounded,fun _ hs => normalize_mem _ _ (w.into hs),
    w.support.reorient b d,fun _ hs => (normalize_diff b d (diff _ hs)).1,
    w.concentration,w.meas.comp (normalize_cont _ _).measurable,
    w.wall.comp (normalize_frontier _ _),?_,?_,?_⟩
  · intro s hs t ht eq
    have e : K s = K t :=
      w.sep (normalize_frontier _ _ hs) (normalize_frontier _ _ ht) eq
    exact dist_eq_zero.mp ((normalize_dist b a s t).symm.trans (dist_eq_zero.mpr e))
  · exact ⟨_, fun z => w.finite.choose_spec (K z)⟩
  · intro s hs
    have eq : K ∘ normalize b d = id := by
      funext z
      cases b <;> apply Complex.ext <;> simp [K,a,normalize]
    change (stripLaw μ X (normalize b d (H s))).map (back ∘ K) = _
    rw [← h.normalize_law (w.into hs),Measure.map_map
      (w.meas.comp (normalize_cont _ _).measurable) (normalize_cont _ _).measurable,
      Function.comp_assoc,eq,Function.comp_id]
    exact w.identify s hs

def markedLabels (C A : Set ℂ) (pos : ℂ → ℝ) (m : ℝ) : Fin 3 → Set ℂ :=
  ![A, C ∩ pos ⁻¹' Ioi m, C ∩ pos ⁻¹' Iio m]

theorem measurable_marked {m : ℝ} (hc : MeasurableSet C) (ha : MeasurableSet A)
    (hp : Measurable pos) (j : Fin 3) : MeasurableSet (markedLabels C A pos m j) := by
  fin_cases j
  · exact ha
  · exact hc.inter (hp measurableSet_Ioi)
  · exact hc.inter (hp measurableSet_Iio)

structure MarkedWalls (μ : Measure W) (X : ℝ → W → ℂ) (Ω C A : Set ℂ)
    (pos : ℂ → ℝ) (cut : ℝ) where
  H : ℂ → ℂ
  back : ℂ → ℂ
  data : WallData μ X Ω H back
  turn : ∀ z ∈ Ω, ExitChart.QuarterTurn (fderiv ℝ H z)
  sense : ∃ J : ℂ, (J = Complex.I ∨ J = -Complex.I) ∧
    ∀ z ∈ Ω, fderiv ℝ H z Complex.I = J • fderiv ℝ H z 1
  labels : ∀ z ∈ frontier verticalStrip, ∀ j, back z ∈ markedLabels C A pos cut j ↔ z ∈ wallLabels j
  left : ∀ y : ℝ, back ⟨0,y⟩ ∈ C
  right : ∀ y : ℝ, back ⟨1,y⟩ ∈ A
  third : pos (back 0) = cut
  scales : ∃ ψ φ : ℝ ≃o ℝ, ∀ y : ℝ,
      pos (back ⟨0,y⟩) = ψ y ∧ pos (back ⟨1,y⟩) = φ y

theorem StripFunction.marked (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (c : WallArc Ω C H p q 0 pos) (a : WallArc Ω A H p q 1 pos)
    (cont : ContinuousOn (Complex.re ∘ H) (Ω ∪ (C ∪ A)))
    (sep : Separates Ω C A pos) (aligned : Aligned Ω C A pos)
    (conc : ∀ b ∈ frontier Ω, Concentrates (domainLaw μ X Ω) Ω b) (cut : ℝ) :
    Nonempty (MarkedWalls μ X Ω C A pos cut) := by
  obtain ⟨back,b,ψ,φ,w,l,r⟩ :=
    g.ranked_data h hs c a (g.bandGeometry h c a cont sep aligned) conc
  let d := ψ cut
  let K := back ∘ normalize b (if b then d else -d)
  have L (y : ℝ) : K ⟨0,y⟩ = c.point (ψ.symm (y+d)) := by
    have e : normalize b (if b then d else -d) ⟨0,y⟩ =
        ⟨0,if b then -(y+d) else y+d⟩ := by
      cases b <;> apply Complex.ext <;> simp [normalize]
      ring
    simp only [K,Function.comp_apply,e,l]
    cases b <;> simp
  have R (y : ℝ) : K ⟨1,y⟩ = a.point (φ.symm (y+d)) := by
    have e : normalize b (if b then d else -d) ⟨1,y⟩ =
        ⟨1,if b then -(y+d) else y+d⟩ := by
      cases b <;> apply Complex.ext <;> simp [normalize]
      ring
    simp only [K,Function.comp_apply,e,r]
    cases b <;> simp
  have lc (t) : K ⟨0,t⟩ ∈ C := by rw [L];exact c.onArc _
  have ra (t) : K ⟨1,t⟩ ∈ A := by rw [R];exact a.onArc _
  have dis (z) (hc : z ∈ C) (ha : z ∈ A) : False :=
    zero_ne_one ((c.edge _ hc).2.symm.trans (a.edge _ ha).2)
  have pc (t) : pos (K ⟨0,t⟩) = ψ.symm (t+d) := by rw [L,c.coord]
  have pa (t) : pos (K ⟨1,t⟩) = φ.symm (t+d) := by rw [R,a.coord]
  refine ⟨⟨normalize b d ∘ H,K,w.reorient h g.diff b d,fun _ hz =>
    (normalize_diff b d (g.diff _ hz)).2,?_,?_,lc,ra,?_,?_⟩⟩
  · cases b
    · refine ⟨Complex.I,.inl rfl,fun z hz => ?_⟩
      have hd : DifferentiableAt ℂ (normalize false d ∘ H) z := (g.diff z hz).sub_const _
      exact (differentiableAt_complex_iff_differentiableAt_real.mp hd).2
    · refine ⟨-Complex.I,.inr rfl,fun z hz => ?_⟩
      have real := (g.diff z hz).restrictScalars ℝ
      have eq := (differentiableAt_complex_iff_differentiableAt_real.mp (g.diff z hz)).2
      have hd := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z real.hasFDerivAt).sub_const
        (d * Complex.I)
      rw [show fderiv ℝ (normalize true d ∘ H) z = _ from hd.fderiv]
      simp [eq, smul_eq_mul]
  · intro z hz j
    obtain ⟨u,t⟩ := z
    rcases strip_wall hz with eq|eq
    · change u = 0 at eq
      subst u
      have no : K ⟨0,t⟩ ∉ A := dis _ (lc t)
      have above : cut < pos (K ⟨0,t⟩) ↔ 0 < t := by
        rw [pc, ← ψ.lt_iff_lt, ψ.apply_symm_apply]
        unfold d
        constructor <;> intro <;> linarith
      have below : pos (K ⟨0,t⟩) < cut ↔ t < 0 := by
        rw [pc, ← ψ.lt_iff_lt, ψ.apply_symm_apply]
        unfold d
        constructor <;> intro <;> linarith
      fin_cases j <;> simp [markedLabels,wallLabels,no,lc,above,below]
    · change u = 1 at eq
      subst u
      have no : K ⟨1,t⟩ ∉ C := fun hc => dis _ hc (ra t)
      fin_cases j <;> simp [markedLabels,wallLabels,no,ra]
  · change pos (K ⟨0,0⟩) = cut
    rw [pc,zero_add,ψ.symm_apply_apply]
  · exact ⟨(OrderIso.addRight d).trans ψ.symm,(OrderIso.addRight d).trans φ.symm,
      fun y => ⟨pc y,pa y⟩⟩

end
end BrownianGeometry
