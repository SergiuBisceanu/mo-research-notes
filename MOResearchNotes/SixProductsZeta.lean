import MOResearchNotes.SixProductsMass

/-! The pole on the Euler-product side of the mass formula. -/
namespace MOResearchNotes.SixProducts

open Filter Topology

noncomputable def eulerCorrection (v m : ℕ) (s : ℂ) : ℂ :=
  (1 - (chi3 m : ℂ) * ((3 : ℂ) ^ (v+1)) ^ (1-s)) *
    ∑ d ∈ m.divisors, (chi3 d : ℂ) * (d : ℂ) ^ (1-s)

noncomputable def eulerZeta (v m : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * riemannZeta (s-1) * eulerCorrection v m s

private theorem correction_continuous (v m : ℕ) : Continuous (eulerCorrection v m) := by
  unfold eulerCorrection
  refine Continuous.mul (continuous_const.sub (continuous_const.mul ?_)) ?_
  · exact (continuous_const.sub continuous_id).const_cpow (Or.inl (pow_ne_zero _ (by norm_num)))
  · apply continuous_finset_sum
    intro d hd
    exact continuous_const.mul ((continuous_const.sub continuous_id).const_cpow
      (Or.inl (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')))

private theorem correction_two (v m : ℕ) :
    eulerCorrection v m 2 = (1 - (chi3 m : ℂ) / (3 : ℂ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℂ) / (d : ℂ) := by
  unfold eulerCorrection
  norm_num [div_eq_mul_inv, Complex.cpow_neg_one]

/-- At the pole only the translated zeta factor is singular. -/
theorem eulerZeta_residue (v m : ℕ) :
    Tendsto (fun s : ℂ => (s-2) * eulerZeta v m s) (𝓝[≠] 2)
      (𝓝 ((Real.pi : ℂ)^2 / 6 * (1 - (chi3 m : ℂ) / (3 : ℂ)^(v+1)) *
        ∑ d ∈ m.divisors, (chi3 d : ℂ) / (d : ℂ))) := by
  have shift : Tendsto (fun s : ℂ => s-1) (𝓝[≠] 2) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Continuous (fun s : ℂ => s-1) := continuous_id.sub continuous_const
      simpa only [show (2 : ℂ)-1 = 1 by norm_num] using
        h.continuousWithinAt (x := 2) (s := ({2}ᶜ : Set ℂ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
      exact fun he => hs (by linear_combination he)
  have simple := riemannZeta_residue_one.comp shift
  have reg := (differentiableAt_riemannZeta (s := 2) (by norm_num)).continuousAt
      |>.continuousWithinAt (s := ({2}ᶜ : Set ℂ)) |>.tendsto
  have corr := (correction_continuous v m).continuousAt (x := 2)
      |>.continuousWithinAt (s := ({2}ᶜ : Set ℂ)) |>.tendsto
  have h := (reg.mul simple).mul corr
  rw [riemannZeta_two, mul_one, correction_two, ← mul_assoc] at h
  convert h using 1
  funext s
  change (s-2) * (riemannZeta s * riemannZeta (s-1) * _) =
    riemannZeta s * ((s-1-1) * riemannZeta (s-1)) * _
  ring

end MOResearchNotes.SixProducts
