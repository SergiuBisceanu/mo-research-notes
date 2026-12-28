import BrownianGeometry.WallLanding

/-!
There is one boundary correspondence for all starting points.  Choose
its orientation and both height scales at a single interior point.
The comparison of two landings then identifies the two exits sample by
sample at any starting point.  This gives the measure identity needed
for recovery by first and second moments.
-/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology
open scoped ENNReal NNReal ContDiff

namespace BrownianGeometry

noncomputable section

variable {W : Type} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  {s t : ℂ}

variable {Ω C A D : Set ℂ} {H : ℂ → ℂ} {p q : ℂ} {x : ℝ} {pos : ℂ → ℝ}

namespace StripFunction

variable [IsProbabilityMeasure μ] {Z : W → ℂ}

/-- One inverse wall parametrization, with the sign chosen on the first arc. -/
theorem match_side (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hx : x = 0 ∨ x = 1) (arc : WallArc Ω D H p q x pos)
    (b : Bool)
    {ψ : ℝ ≃o ℝ} (matchArc : Couples.{0,0} Ω D (if b then -(Complex.im ∘ H) else Complex.im ∘ H) pos ψ) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Function.Injective f ∧ range f = D ∧
      (∀ y : ℝ, f y = arc.point (ψ.symm (if b then -y else y))) ∧
      ∀ s ∈ Ω, ∀ Z, ImagePair Ω H μ X s Z →
      ∀ᵐ w ∂μ, (Z w).re = x → f (Z w).im = sourceEnd X Ω s w := by
  let σ := fun y : ℝ => if b then -y else y
  have data : Continuous σ ∧ Function.Bijective σ ∧
      ∀ s ∈ Ω, ∀ Z, ImagePair Ω H μ X s Z →
        ∀ᵐ w ∂μ.restrict (onSide Z x),
          σ (Z w).im = ψ (pos (sourceEnd X Ω s w)) := by
    cases b
    · exact ⟨continuous_id,Function.bijective_id,
        fun _ hs _ pair => matchArc (g.pair_landing h hs pair hx arc)⟩
    · exact ⟨continuous_neg,neg_involutive.bijective,
        fun _ hs _ pair => matchArc (g.pair_landing h hs pair hx arc).reflect⟩
  obtain ⟨cσ,bσ,e⟩ := data
  let f := arc.point ∘ ψ.symm ∘ σ
  have inj : Function.Injective arc.point := Function.LeftInverse.injective arc.coord
  have onto : Function.Surjective (ψ.symm ∘ σ) := ψ.symm.surjective.comp bσ.2
  refine ⟨f,arc.continuous.comp (ψ.symm.continuous.comp cσ),
    inj.comp (ψ.symm.injective.comp bσ.1), ?_, fun _ => rfl, fun s hs Z hZ => ?_⟩
  · exact Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact arc.onArc _)
      (fun z hz => by
        obtain ⟨t,ht⟩ := onto (pos z)
        exact ⟨t,(congrArg arc.point ht).trans (arc.param _ hz)⟩)
  · apply (ae_restrict_iff' (measurable_onSide hZ.1 x)).mp
    filter_upwards [e s hs Z hZ, (g.pair_landing h hs hZ hx arc).land] with w eq live
    simp only [f, Function.comp_apply, eq, ψ.symm_apply_apply]
    exact arc.param _ live.1

/-- All distributional hypotheses of the return argument now follow
from the actual Brownian motion. The geometry of the two arcs and
boundary concentration are kept explicit. -/
theorem ranked_data (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (c : WallArc Ω C H p q 0 pos) (a : WallArc Ω A H p q 1 pos)
    (geom : BandGeometry Ω C A (Complex.re ∘ H) (Complex.im ∘ H) pos)
    (conc : ∀ b ∈ frontier Ω, Concentrates (domainLaw μ X Ω) Ω b) :
    ∃ (back : ℂ → ℂ) (b : Bool) (ψ φ : ℝ ≃o ℝ), WallData μ X Ω H back ∧
      (∀ y : ℝ, back ⟨0,y⟩ = c.point (ψ.symm (if b then -y else y))) ∧
      (∀ y : ℝ, back ⟨1,y⟩ = a.point (φ.symm (if b then -y else y))) := by
  obtain ⟨v,ψ,φ,ori,mc,ma⟩ := g.wall_matches h hs c a geom
  obtain ⟨b,rfl⟩ : ∃ b : Bool, v = (if b then -(Complex.im ∘ H) else Complex.im ∘ H) :=
    ori.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
  obtain ⟨l,cl,il,rl,ql,el⟩ := g.match_side h (Or.inl rfl) c b mc
  obtain ⟨r,cr,ir,rr,qr,er⟩ := g.match_side h (Or.inr rfl) a b ma
  have hl (t : ℝ) : l t ∈ C := rl ▸ mem_range_self t
  have hr (t : ℝ) : r t ∈ A := rr ▸ mem_range_self t
  let back := fun z : ℂ => if z.re = 0 then l z.im else r z.im
  have bm : Measurable back := Measurable.ite
    (measurableSet_eq_fun Complex.continuous_re.measurable measurable_const)
    (cl.comp Complex.continuous_im).measurable (cr.comp Complex.continuous_im).measurable
  have fr (z : ℂ) : back z ∈ frontier Ω := by
    unfold back
    split
    · exact (c.edge _ (hl _)).1
    · exact (a.edge _ (hr _)).1
  have side (z : ℂ) (hz : z ∈ frontier verticalStrip) : (H (back z)).re = z.re := by
    rcases strip_wall hz with he|he
    · simp only [back,he,if_true]
      exact (c.edge _ (hl _)).2
    · simp only [back,he,one_ne_zero,if_false]
      exact (a.edge _ (hr _)).2
  refine ⟨back,b,ψ,φ,⟨g.opened,g.bounded,g.values,g.support h hs,
    fun y hy => (g.diff _ hy).restrictScalars ℝ,conc,bm,fun z _ => fr z,?_,?_,?_⟩,
    fun t => by simpa [back] using ql t, fun t => by simpa [back] using qr t⟩
  · intro u hu v hv eq
    have e : u.re = v.re := (side u hu).symm.trans
      ((congrArg (Complex.re ∘ H) eq).trans (side v hv))
    refine Complex.ext e ?_
    unfold back at eq
    rw [e] at eq
    split at eq
    · exact il eq
    · exact ir eq
  · obtain ⟨R,b⟩ := (isBounded_iff_subset_closedBall 0).mp g.bounded.closure
    exact ⟨R, fun z => by simpa using mem_closedBall.mp (b (fr z).1)⟩
  · intro y hy
    obtain ⟨Z,hZ⟩ : ∃ Z, ImagePair Ω H μ X y Z := g.image_exit_law h hy
    have hw : ∀ᵐ w ∂μ, Z w ∈ frontier verticalStrip := ae_of_ae_map hZ.1.aemeasurable
      (by rw [hZ.2.1]; exact h.stripLaw_frontier (g.values hy))
    rw [returnedLaw, ← hZ.2.1]
    apply returned_exit_law hZ.1 bm
    filter_upwards [hw, el y hy Z hZ, er y hy Z hZ] with w live left right
    change back (Z w) = sourceEnd X Ω y w
    rcases strip_wall live with he|he
    · simpa only [back,he,if_true] using left he
    · simpa only [back,he,one_ne_zero,if_false] using right he

theorem wall_data (g : StripFunction Ω H p q) (h : PlanarMotion F μ X)
    (hs : s ∈ Ω) (c : WallArc Ω C H p q 0 pos) (a : WallArc Ω A H p q 1 pos)
    (geom : BandGeometry Ω C A (Complex.re ∘ H) (Complex.im ∘ H) pos)
    (conc : ∀ b ∈ frontier Ω, Concentrates (domainLaw μ X Ω) Ω b) :
    ∃ back, WallData μ X Ω H back ∧
      (∀ y : ℝ, back ⟨0,y⟩ ∈ C) ∧ (∀ y : ℝ, back ⟨1,y⟩ ∈ A) := by
  obtain ⟨back,b,ψ,φ,d,l,r⟩ := g.ranked_data h hs c a geom conc
  exact ⟨back,d, fun y => by rw [l]; exact c.onArc _, fun y => by rw [r]; exact a.onArc _⟩

end StripFunction
end
end BrownianGeometry
