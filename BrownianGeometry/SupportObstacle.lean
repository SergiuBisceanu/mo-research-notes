import BrownianGeometry.SupportScale
import BrownianGeometry.SupportCrossing

/-!
# Crossing the complement

A path from the boundary point into the exterior provides the transverse
strand. Rotate so that its first hit of the larger circle is due east.
The second strand goes from south to north in a thin strip. The crossing
lemma forces contact with the complement before the next radial scale.
-/
open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology TopologicalSpace
open scoped NNReal ENNReal

namespace BrownianGeometry

variable {W : Type*} {m : MeasurableSpace W}
  {F : Filtration ℝ m} {μ : Measure W} {X : ℝ → W → ℂ}
  [IsProbabilityMeasure μ] {a z y u b : ℂ} {r : ℝ}

open unitInterval

/-- An exterior strand from b to each surrounding circle. -/
def ExteriorStrand (D : Set ℂ) (b : ℂ) : Prop :=
  ∀ R > (0:ℝ), ∃ g : I → ℂ, Continuous g ∧ g 0 = b ∧ dist (g 1) b = R ∧
    ∀ t, g t ∉ D ∧ dist (g t) b ≤ R

namespace Tube

variable {D : Set ℂ}

private theorem force_hit {Y : ℝ → ℂ} {g : I → ℂ} {l t : ℝ}
    (hu : ‖u‖ = 1) (hg : Continuous g) (beg : g 0 = b)
    (last : u * (g 1 - b) = ↑(16*r))
    (wall : ∀ s, g s ∉ D ∧ dist (g s) b ≤ 16*r)
    (hc : ContinuousOn Y (Icc l t)) (hle : l ≤ t)
    (lo : (u * (Y l - b)).im < -(16*r)) (hi : 16*r < (u * (Y t - b)).im)
    (tube : ∀ s ∈ Icc l t, (u * (Y s - b)).re ∈ Ioo 0 (16*r)) :
    ∃ s ∈ Icc l t, Y s ∉ D := by
  let f (s : I) := l + (t-l)*s
  have hf : Continuous f := by unfold f; fun_prop
  have hmem (s : I) : f s ∈ Icc l t := by
    unfold f
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) s.property.1)
    · nlinarith [s.property.2]
  let p := fun s => u * (g s - b)
  let q := fun s => u * (Y (f s) - b)
  have cp : Continuous p := by unfold p; fun_prop
  have cq : Continuous q := continuous_const.mul
    ((hc.comp_continuous hf hmem).sub continuous_const)
  have hX (s) : (p 0).re < (q s).re ∧ (q s).re < (p 1).re := by
    simpa [p,q,beg,last] using (show 0 < (q s).re ∧ (q s).re < 16*r from tube _ (hmem s))
  have hY (s) : (q 0).im < (p s).im ∧ (p s).im < (q 1).im := by
    have bd : ‖p s‖ ≤ 16*r := by
      rw [show p s = u * (g s - b) from rfl,norm_mul,hu,one_mul,← dist_eq_norm]
      exact (wall s).2
    have est := abs_le.mp ((Complex.abs_im_le_norm _).trans bd)
    have h₀ : f 0 = l := by simp [f]
    have h₁ : f 1 = t := by simp [f]
    change (u * (Y (f 0) - b)).im < _ ∧ _ < (u * (Y (f 1) - b)).im
    rw [h₀,h₁]
    exact ⟨lo.trans_le est.1,est.2.trans_lt hi⟩
  obtain ⟨i,s,eq⟩ := crossing cp cq hX hY
  have same : g i = Y (f s) := sub_left_injective (b := b)
    (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)) eq)
  exact ⟨f s,hmem s,same ▸ (wall i).1⟩

end Tube

/-- On a fixed positive fraction of any previously observed event the motion
started within distance r of b meets the complement before moving 100r. -/
theorem Passage.cross_exterior (P : Passage F μ) (h : PlanarMotion F μ X)
    {D : Set ℂ} (strand : ExteriorStrand D b) (hr : 0 < r)
    (inner : ∀ᵐ w ∂μ, w ∈ P.event → dist (z + X (P.time w) w) b ≤ r) :
    ∃ Q : Passage F μ, μ Q.event = μ P.event * PlanarMotion.cap μ X ^ 17 ∧
      ∀ᵐ w ∂μ, w ∈ Q.event → w ∈ P.event ∧ P.time w ≤ Q.time w ∧
        (∃ s ∈ Icc (P.time w) (Q.time w), z + X s w ∉ D) ∧
        ∀ s ∈ Icc (P.time w) (Q.time w), dist (z + X s w) b < 100*r := by
  obtain ⟨g,cg,beg,last,wall⟩ := strand (16*r) (by positivity)
  let u := (↑(16*r) : ℂ) / (g 1 - b)
  have hv : ‖g 1 - b‖ = 16*r := (dist_eq_norm _ _).symm.trans last
  have hu : ‖u‖ = 1 := by
    rw [show u = _ / _ from rfl,norm_div,hv,Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_self (by positivity)]
  have he : u * (g 1 - b) = ↑(16*r) := div_mul_cancel₀ _
    (norm_pos_iff.mp (by rw [hv]; positivity))
  let v : ℂ := ⟨8*r,-(24*r)⟩
  let a := v/u
  have un : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have an : a ≠ 0 := div_ne_zero (fun hz => by
    have eq := congrArg Complex.re hz
    change 8*r = 0 at eq
    linarith) un
  have bound : ‖a‖ ≤ 32*r := by
    rw [show a = v/u from rfl,norm_div,hu,div_one]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |8*r| + |-(24*r)| ≤ _
    rw [abs_neg,abs_of_pos (by positivity : 0 < 8*r),abs_of_pos (by positivity : 0 < 24*r)]
    linarith
  obtain ⟨L,stepmass,step⟩ := P.advance h an (div_pos (norm_pos_iff.mpr an)
    (by norm_num : (0:ℝ)<100))
  obtain ⟨Q,mass,run⟩ := L.upward h hu hr 16
  rw [stepmass,h.cap_eq an,mul_assoc,← pow_succ'] at mass
  refine ⟨Q,mass,?_⟩
  filter_upwards [h.paths,inner,step,run] with w hc past go rise
  intro hw
  obtain ⟨hl,late,_,top,vert⟩ := rise hw
  obtain ⟨hp,prior,hit,stay⟩ := go hl
  have ib := past hp
  let Y := fun t => z + X t w
  let p := fun t => u * (Y t - b)
  have de (s t) : p s - p t = u * (X s w - X t w) := by unfold p Y;ring
  have size (s) : ‖p s‖ = dist (Y s) b := by unfold p; rw [norm_mul,hu,one_mul,dist_eq_norm]
  have near (s) (hs : s ∈ Icc (P.time w) (L.time w)) : dist (Y s) b ≤ 33*r := by
    apply (dist_triangle _ (Y (P.time w)) _).trans
    rw [show dist (Y s) (Y (P.time w)) = dist (X s w) (X (P.time w) w) from dist_add_left _ _ _]
    exact (add_le_add ((stay _ hs).trans bound) ib).trans_eq (by ring)
  have err : ‖p (L.time w) - v‖ ≤ 2*r := by
    have e : ‖p (L.time w) - p (P.time w) - v‖ < ‖a‖/100 := by
      have ua : u * a = v := mul_div_cancel₀ _ un
      rw [de,show u * (X (L.time w) w - X (P.time w) w) - v =
          u * (X (L.time w) w - X (P.time w) w - a) by
            rw [mul_sub u _ a,ua], norm_mul,hu,one_mul,← dist_eq_norm]
      exact hit
    have tri := norm_le_norm_sub_add (p (L.time w) - v) (p (P.time w))
    rw [sub_right_comm,size] at tri
    change dist (Y (P.time w)) b ≤ r at ib
    linarith only [tri,ib,hr,e,bound]
  have dx := abs_le.mp ((Complex.abs_re_le_norm _).trans err)
  have dy := abs_le.mp ((Complex.abs_im_le_norm _).trans err)
  rw [Complex.sub_re,show v.re = 8*r from rfl] at dx
  rw [Complex.sub_im,show v.im = -(24*r) from rfl] at dy
  have band (s) (hs : s ∈ Icc (L.time w) (Q.time w)) :
      |(p s - p (L.time w)).re| ≤ 16*(r/25)+4*r ∧ ‖p s - p (L.time w)‖ ≤ 16*(4*r) := by
    rw [de]
    simpa using vert _ hs
  refine ⟨hp,prior.trans late,?_,?_⟩
  · have high : 16*(3*r) ≤ (p (Q.time w) - p (L.time w)).im := by
      rw [de]; simpa using top
    rw [Complex.sub_im] at high
    obtain ⟨s,hs,out⟩ := Tube.force_hit (Y := Y) hu cg beg he wall
      (continuousOn_const.add (hc.1.mono fun _ ht => (L.nn w).trans ht.1)) late
      (show (p (L.time w)).im < _ by linarith only [dy,hr])
      (show _ < (p (Q.time w)).im by linarith only [dy,high,hr]) (fun s hs => by
        have key := abs_le.mp (band s hs).1
        rw [Complex.sub_re] at key
        change (p s).re ∈ Ioo 0 (16*r)
        constructor <;> linarith only [key,dx,hr])
    exact ⟨s,⟨prior.trans hs.1,hs.2⟩,out⟩
  intro s hs
  rcases le_total s (L.time w) with pre | post
  · exact (near _ ⟨hs.1,pre⟩).trans_lt (by linarith)
  have move := (band s ⟨post,hs.2⟩).2
  have tri := norm_le_norm_sub_add (p s) (p (L.time w))
  rw [size,size] at tri
  change dist (Y s) b < _
  linarith only [tri,near _ ⟨prior,le_rfl⟩,move,hr]

end BrownianGeometry
