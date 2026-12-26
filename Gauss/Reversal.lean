import Gauss.Bridge

/-! No common zero on the limit curve. Every progression has arbitrarily
large relative gains in *both* directions, with the input row held fixed. -/
namespace Gauss.Bridge
open Real Filter Topology Descent Limit
noncomputable section

theorem no_common_zero (a : Real.Angle) (hx : g a = 0) (hy : h a = 0) : False := by
  have he : 3*a.cos = √3*a.sin := by unfold g at hx; linarith
  have hf : 12*a.cos^3 - 4*√3*a.sin^3 = 0 := by
    have hg : g a = 12*a.cos^3 - 4*√3*a.sin^3 := by
      induction a using Real.Angle.induction_on with
      | _ x => exact g_cubic x
    exact hg.symm.trans hx
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₂ : a.sin^2 = 3*a.cos^2 := by
    have hu := congrArg (· ^ 2) he
    simp only [mul_pow, hr] at hu
    linarith
  rw [show (4:ℝ)*√3*a.sin^3 = 4*(√3*a.sin)*a.sin^2 by ring, ← he, h₂] at hf
  have hc : a.cos^3 = 0 := by linarith
  have h0 := pow_eq_zero hc
  rw [h0] at h₂
  have h1 := a.cos_sq_add_sin_sq
  rw [h0,h₂] at h1
  norm_num at h1

theorem two_directions {u v w : ℕ → ℝ}
    (hc : clusters (fun k => (u k,v k,w k)) = Set.range (fun a => (g a,h a,h a)))
    (K : ℝ) :
    (∃ᶠ k in atTop, K * |u k| < min |v k| |w k|) ∧
    (∃ᶠ k in atTop, K * max |v k| |w k| < |u k|) := by
  have hp (a : Real.Angle) :
      MapClusterPt (g a,h a,h a) atTop (fun k => (u k,v k,w k)) := by
    change _ ∈ clusters _
    rw [hc]
    exact ⟨a,rfl⟩
  constructor
  · obtain ⟨a,ha⟩ := show (0:ℝ) ∈ Set.range g by rw [range_g]; norm_num
    have hn : h a ≠ 0 := no_common_zero a ha
    refine (hp a).frequently (p := fun x => K*|x.1| < min |x.2.1| |x.2.2|) ?_
    exact (show IsOpen {x : ℝ × ℝ × ℝ | K*|x.1| < min |x.2.1| |x.2.2|} from
      isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
        (by simpa [ha] using abs_pos.mpr hn)
  · obtain ⟨a,ha⟩ := show (0:ℝ) ∈ Set.range h by
      rw [range_h, Set.mem_Icc]; constructor <;> first | positivity | linarith [Real.sqrt_nonneg (3:ℝ)]
    have hn : g a ≠ 0 := fun e => no_common_zero a e ha
    refine (hp a).frequently (p := fun x => K*max |x.2.1| |x.2.2| < |x.1|) ?_
    exact (show IsOpen {x : ℝ × ℝ × ℝ | K*max |x.2.1| |x.2.2| < |x.1|} from
      isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
        (by simpa [ha] using abs_pos.mpr hn)

theorem reversals {n : ℤ} {ν : ℝ} {t : Triple} (hν : ν^3 = n) (hi : Irrational ν)
    (hη : 1 < eval ν t) (hu : Descent.norm n t = 1)
    (m N : ℕ) (hm : m ≠ 0) (K : ℝ) :
    let i := fun k : ℕ => m*k+N
    let err := fun (Q : ℤ → Triple → ℝ) k =>
      error ν (radius (eval ν t) (i k)) (Q n (row n t (i k)))
    (∃ᶠ k in atTop, K * |err marginal k| < min |err averaged k| |err divided k|) ∧
    (∃ᶠ k in atTop, K * max |err averaged k| |err divided k| < |err marginal k|) := by
  exact two_directions (integer_limits hν hi hη hu m N hm).2.2.2.2 K
end
end Gauss.Bridge
