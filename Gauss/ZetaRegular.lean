import Gauss.IdealEuler

/-! Holomorphy in the half-plane of absolute convergence and removal
of the simple pole of the Riemann zeta function. -/

namespace Gauss.Continuation
noncomputable section
open Filter Topology

theorem dedekind_analytic (K : Type) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (NumberField.dedekindZeta K) {s : ℂ | 1 < s.re} := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun _ hs => Cubic.dedekind_summable K hs)
  intro s hs
  exact LSeries_analyticOnNhd _ s (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

/-- The entire extension of `(s-1)ζ(s)`. -/
def rζ := Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1

theorem rζ_one : rζ 1 = 1 := Function.update_self ..

theorem rζ_eq {s : ℂ} (hs : s ≠ 1) : rζ s = (s-1)*riemannZeta s :=
  Function.update_of_ne hs ..

theorem rζ_analytic : AnalyticOnNhd ℂ rζ Set.univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := 1) univ_mem).mp ⟨?_, ?_⟩
  · intro s hs
    have hn : s ≠ 1 := hs.2
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.congr_of_eventuallyEq
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hn))
    filter_upwards [eventually_ne_nhds hn] with t ht using rζ_eq ht
  · simpa only [rζ, continuousAt_update_same] using riemannZeta_residue_one

end
end Gauss.Continuation
