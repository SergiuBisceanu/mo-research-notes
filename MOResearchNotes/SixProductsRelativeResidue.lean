import MOResearchNotes.SixProductsDirichlet
import MOResearchNotes.SixProductsProjectiveMass

/-! Comparing the two vector-count series at determinants `n` and `1`. All factors
removed before taking residues are finite Dirichlet polynomials. -/

namespace MOResearchNotes.SixProducts.RelativeResidue
open Filter Topology ArithmeticFunction Finset

/-- Extend the rational convolution coefficients to the complex numbers. -/
private def complexify (f : ArithmeticFunction ℚ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩

private theorem complexify_mul (f g : ArithmeticFunction ℚ) :
    complexify (f*g) = complexify f * complexify g := by
  ext k
  simp [complexify,ArithmeticFunction.mul_apply]

private theorem finite_series (f : ArithmeticFunction ℚ) (S : Finset ℕ) (hS : 0 ∉ S)
    (hs : ∀ k ∉ S, f k = 0) :
    (∀ s : ℂ, LSeriesSummable (complexify f) s) ∧
    Tendsto (fun s : ℝ => LSeries (complexify f) s) (𝓝[>] 2)
      (𝓝 (∑ k ∈ S, (f k : ℂ)/(k : ℂ)^2)) := by
  have hsum (s : ℂ) : LSeriesHasSum (complexify f) s (∑ k ∈ S, (f k : ℂ)/(k : ℂ)^s) := by
    change HasSum (LSeries.term (complexify f) s) _
    have hterm : ∀ k ∉ S, LSeries.term (complexify f) s k = 0 := by
      intro k hk; simp [LSeries.term_def,complexify,hs k hk]
    have he : HasSum (LSeries.term (complexify f) s) (∑ k ∈ S, LSeries.term (complexify f) s k) := hasSum_sum_of_ne_finset_zero hterm
    convert he using 1
    apply Finset.sum_congr rfl
    intro k hk; rw [LSeries.term_of_ne_zero (fun e => hS (e ▸ hk))]; rfl
  refine ⟨fun s => (hsum s).LSeriesSummable,?_⟩
  simp_rw [(hsum _).LSeries_eq]
  apply tendsto_finset_sum
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (fun e : k=0 => hS (e ▸ hk))
  have he : Continuous (fun s : ℝ => (k : ℂ)^(s : ℂ)) := Complex.continuous_ofReal.const_cpow (Or.inl hk0)
  have hh : Continuous (fun s : ℝ => (f k : ℂ)/(k : ℂ)^(s : ℂ)) :=
    continuous_const.div he (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hk0))
  simpa using hh.continuousWithinAt (x := (2 : ℝ)) (s := Set.Ioi 2) |>.tendsto

private theorem summable_near (x : Point) (hx : Forward x) :
    ∀ᶠ s : ℝ in 𝓝[>] 2, LSeriesSummable (fun k => (Epstein.energyCoeff x k : ℂ)) s := by
  have h := Epstein.epstein_residue x hx
  have hpos : (0 : ℝ) < 4*Real.pi^2/(3*products x) := by have := hx.2; positivity
  have hne : ((4*Real.pi^2/(3*products x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  filter_upwards [h.eventually_ne hne] with s hs
  by_contra hn
  apply hs
  rw [LSeries.eq_zero_of_not_LSeriesSummable _ _ hn,mul_zero]

open Projective Dirichlet

private theorem ram_series (v : ℕ) (c : ℤ) :
    (∀ s : ℂ, LSeriesSummable (complexify (ram v c)) s) ∧
    Tendsto (fun s : ℝ => LSeries (complexify (ram v c)) s) (𝓝[>] 2)
      (𝓝 (1 - (c : ℂ)/((3 : ℂ)^(v+1))^2)) := by
  let q := 3^(v+1)
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hq1 : q ≠ 1 := (one_lt_pow₀ (by decide : 1<(3:ℕ)) (by omega : v+1≠0)).ne'
  have Q (k : ℕ) (hk : k ≠ 0) : (ram v c) k = (if k=1 then 1 else 0) - (if k=q then c else 0) := by
    change (if k=1 then (1:ℤ) else 0) - (if k=0 then 0 else if k=q then c else 0) = _; rw [if_neg hk]
  have H := finite_series (ram v c) {1,q} (by simp [Ne.symm hq]) (by
    intro k hk; by_cases h : k=0
    · simp [h]
    · simp only [mem_insert,mem_singleton,not_or] at hk
      simp [intCoe_apply,Q k h,hk.1,hk.2])
  refine ⟨H.1,?_⟩
  convert H.2 using 2
  simp [intCoe_apply,Q, hq1,Ne.symm hq1,q]; ring

private theorem divisor_series (m : ℕ) (hm : m ≠ 0) :
    (∀ s : ℂ, LSeriesSummable (complexify (divisorPoly m)) s) ∧
    Tendsto (fun s : ℝ => LSeries (complexify (divisorPoly m)) s) (𝓝[>] 2)
      (𝓝 (∑ d ∈ m.divisors, (chi3 d : ℂ)/d)) := by
  have H := finite_series (divisorPoly m) m.divisors (by simp) (by
    intro k hk; by_cases h : k=0
    · simp [h]
    · simp only [Nat.mem_divisors,hm,ne_eq,not_false_eq_true,and_true] at hk
      simp [intCoe_apply,divisorPoly,toArithmeticFunction,h,hk])
  refine ⟨H.1,?_⟩
  convert H.2 using 2
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have eq : divisorPoly m d = chi3 d * (d : ℤ) := by
    change (if d=0 then _ else if d ∣ m then _ else _) = _
    rw [if_neg hd0,if_pos (Nat.mem_divisors.mp hd).1]
  simp only [intCoe_apply,eq,Int.cast_mul,Int.cast_natCast]
  field_simp
  push_cast
  rfl

private theorem vector_series_near (n : ℕ) [NeZero n] :
    ∀ᶠ s : ℝ in 𝓝[>] 2, LSeriesSummable (complexify (vectorCoeffs n)) s ∧
      LSeries (complexify (vectorCoeffs n)) s = vectorSeries n s := by
  classical
  letI := Fintype.ofFinite (ProjectiveClasses n)
  let U (a : ProjectiveClasses n) := fun k : ℕ => (Epstein.energyCoeff a.out.1 k : ℂ)
  have H : ∀ᶠ s : ℝ in 𝓝[>] 2, ∀ a : ProjectiveClasses n, LSeriesSummable (U a) s :=
    eventually_all.mpr fun a => summable_near a.out.val a.out.property.1
  let W (a : ProjectiveClasses n) := (classWeight a : ℂ) • U a
  have he {k : ℕ} (hk : k ≠ 0) : complexify (vectorCoeffs n) k = (∑ a, W a) k := by
    simp [complexify,vectorCoeffs,toArithmeticFunction,W,U,hk,Finset.sum_apply]
  filter_upwards [H] with s hs
  have hw (a : ProjectiveClasses n) (_ : a ∈ Finset.univ) : LSeriesSummable (W a) s := (hs a).smul _
  refine ⟨(LSeriesSummable_congr _ he).2 (LSeriesSummable.sum hw),?_⟩
  rw [LSeries_congr he,LSeries_sum hw]
  simp [W,U,vectorSeries,LSeries_smul]

/-- The anchored coefficient identity gives the residue normalization in (6). -/
theorem residue_of_vector_coefficients (v m : ℕ) [NeZero (3^v*m)] (hm : ¬3 ∣ m)
    (coeffs : (ram 0 3 : ArithmeticFunction ℚ) * vectorCoeffs (3^v*m) =
      (ram v (chi3 m * (3 : ℤ)^(v+1)) : ArithmeticFunction ℚ) *
        (divisorPoly m : ArithmeticFunction ℚ) * vectorCoeffs 1) :
    projectiveMass (3^v*m) / 2 * (4 / (3 * ((3 : ℚ)^v * m))) =
      (1 / 6) * (1 - chi3 m / (3 : ℚ)^(v+1)) * ∑ d ∈ m.divisors, (chi3 d : ℚ) / d := by
  let n := 3^v*m
  let c := chi3 m * (3 : ℤ)^(v+1)
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have C := congrArg complexify coeffs
  simp only [complexify_mul] at C
  have Ln := vectorSeries_residue n
  have L1 := vectorSeries_residue 1
  have R0 := ram_series 0 3
  have Rn := ram_series v c
  have D := divisor_series m hm0
  have left := R0.2.mul Ln
  have right := (Rn.2.mul D.2).mul L1
  have H := tendsto_nhds_unique_of_eventuallyEq left right (by
    filter_upwards [vector_series_near n,vector_series_near 1] with s hN h1
    have E := congrArg (fun f : ArithmeticFunction ℂ => LSeries f (s : ℂ)) C
    dsimp only at E ⊢
    rw [ArithmeticFunction.LSeries_mul' (R0.1 _) hN.1,
      ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (Rn.1 _) (D.1 _)) h1.1,
      ArithmeticFunction.LSeries_mul' (Rn.1 _) (D.1 _),h1.2] at E
    change _ * LSeries (complexify (vectorCoeffs n)) _ = _ at E
    rw [hN.2] at E
    linear_combination ((s : ℂ)-2)*E)
  rw [projective_mass_one] at H
  let A := projectiveMass (3^v*m) / 2 * (4 / (3 * ((3 : ℚ)^v * m)))
  let B := (1 / 6 : ℚ) * (1 - chi3 m / (3 : ℚ)^(v+1)) * ∑ d ∈ m.divisors, (chi3 d : ℚ) / d
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hh : ((2 : ℂ)/3 * (Real.pi : ℂ)^2) * (A : ℂ) = ((2 : ℂ)/3 * (Real.pi : ℂ)^2) * (B : ℂ) := by
    dsimp [A,B,c,n] at H ⊢
    push_cast at H ⊢
    convert H using 1 <;> field_simp <;> ring
  have hfac : (2 : ℂ)/3 * (Real.pi : ℂ)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hpi)
  change A = B
  exact Rat.cast_injective (α := ℂ) (mul_left_cancel₀ hfac hh)

end MOResearchNotes.SixProducts.RelativeResidue
