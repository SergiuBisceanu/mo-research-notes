import MOResearchNotes.OscillatoryIntegrals

/-! A sharp stability inequality for real perturbations of half-grid roots. -/
noncomputable section
namespace MOResearchNotes.OscillatoryStability
open MOResearchNotes.OscillatoryIntegrals Polynomial Finset
open scoped Polynomial

/-- The consecutive half-grid polynomial. -/
abbrev B (d : ℕ) := gridPoly (range d)

/-- Move the `i`-th root to the left by `u i`. -/
def shifted (d : ℕ) (u : ℕ → ℝ) : ℝ[X] :=
  ∏ i ∈ range d, (X + C ((i : ℝ) + 1/2 + u i))

private def step (r : ℕ) (t : ℝ) : ℝ[X] := X + C ((r : ℝ) + 1/2 + t)

private lemma level (j r : ℕ) (t : ℝ) :
    step r t * B j = B (j+1) + ((r:ℝ) - j + t) • B j := by
  change (X + C _) * (∏ i ∈ range j, (X + C ((i:ℝ)+1/2))) =
    (∏ i ∈ range (j+1), (X + C ((i:ℝ)+1/2))) + _ • _
  simp only [prod_range_succ, smul_eq_C_mul, map_add, map_sub]
  change _ = _ + _ * (∏ i ∈ range j, (X + C ((i:ℝ)+1/2)))
  simp only [map_add]
  ring

private lemma update (r : ℕ) (u : ℕ → ℝ) :
    shifted (r+1) u = step r (u r) * shifted r u := by
  simp [shifted,step,prod_range_succ,mul_comm]

private def timesStep (L : ℝ[X] →ₗ[ℝ] ℝ) (r : ℕ) (t : ℝ) :=
  L.comp (Algebra.lmul ℝ ℝ[X] (step r t))

private lemma times_level (L : ℝ[X] →ₗ[ℝ] ℝ) (j r : ℕ) (t : ℝ) :
    timesStep L r t (B j) = L (B (j+1)) + ((r:ℝ)-j+t) * L (B j) := by
  change L (step r t * B j) = _
  rw [level,map_add,map_smul,smul_eq_mul]

private lemma times_nonneg (L : ℝ[X] →ₗ[ℝ] ℝ) (r : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hL : ∀ j < r+1, 0 ≤ L (B j)) : ∀ j < r, 0 ≤ timesStep L r t (B j) := by
  intro j hj
  rw [times_level]
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj.le
  exact add_nonneg (hL _ (by omega)) (mul_nonneg (by linarith) (hL _ (by omega)))

/-- A sharp affine minorant for every functional nonnegative on the lower Newton levels. -/
theorem functional_bound (d : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ j < d+1, 0 ≤ L (B j)) :
    L (B (d+1)) + (∑ i ∈ range (d+1), u i) * L (B d) ≤ L (shifted (d+1) u) := by
  induction d generalizing L with
  | zero =>
    have he := times_level L 0 0 (u 0)
    change L (step 0 (u 0) * B 0) = _ at he
    rw [update]
    simpa [shifted,B,gridPoly] using he.symm.le
  | succ k ih =>
    have hh := ih (timesStep L (k+1) (u (k+1))) (times_nonneg L _ (hu _) hL)
    rw [times_level,times_level] at hh
    change _ ≤ L (step (k+1) (u (k+1)) * shifted (k+1) u) at hh
    rw [←update] at hh
    rw [sum_range_succ]
    have hs : 0 ≤ ∑ i ∈ range (k+1), u i := sum_nonneg fun i _ => hu i
    push_cast at hh
    nlinarith [mul_nonneg hs (mul_nonneg (show 0 ≤ 1 + u (k+1) by linarith [hu (k+1)]) (hL k (by omega)))]

private lemma endpoint_one : endpoint (1:ℝ[X]) = 0 := by
  unfold endpoint
  change _ * (derivative ((LinearEquiv.ofBijective (_ : ℝ[X] →ₗ[ℝ] ℝ[X]) _).symm (1:ℝ[X]))).eval 0 = 0
  set T := LinearEquiv.ofBijective (_ : ℝ[X] →ₗ[ℝ] ℝ[X]) _
  have hh : T.symm 1 = 1 := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change (1:ℝ[X]) = 1 + (1/Real.pi^2 : ℝ) • derivative (derivative (1:ℝ[X]))
    simp
  rw [hh]
  simp

private lemma base_nn (j : ℕ) : 0 ≤ endpoint (B j) := by
  cases j with
  | zero => simp [B,gridPoly,endpoint_one]
  | succ j => exact (endpoint_positive _ (by simp)).le

/-- The endpoint sum has its minimum, at each fixed total displacement, when only the last root moves. -/
theorem endpoint_bound (d : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    endpoint (B (d+1)) + (∑ i ∈ range (d+1), u i) * endpoint (B d) ≤
      endpoint (shifted (d+1) u) := functional_bound d u hu endpoint (fun j _ => base_nn j)

/-- The extremizer with displacement `E` realizes the bound for every degree. -/
theorem last_shift (d : ℕ) (E : ℝ) :
    endpoint (shifted (d+1) (fun i => if i=d then E else 0)) =
      endpoint (B (d+1)) + E * endpoint (B d) := by
  have h : shifted d (fun i => if i=d then E else 0) = B d := by
    apply prod_congr rfl
    intro i hi
    change X + C (_ + (if i=d then E else 0)) = X + C _
    rw [if_neg (ne_of_lt (mem_range.mp hi)),add_zero]
  rw [update,h,if_pos rfl,level,map_add,map_smul,smul_eq_mul]
  simp

/-- In degree two all displacement profiles attain the same affine value. -/
theorem quadratic_exact (u : ℕ → ℝ) :
    endpoint (shifted 2 u) = endpoint (B 2) + (u 0+u 1)*endpoint (B 1) := by
  have hz : shifted 0 u = B 0 := by simp [shifted,B,gridPoly]
  have h₀ : endpoint (B 0) = 0 := by simpa [B,gridPoly] using endpoint_one
  rw [update 1 u,update 0 u,hz,level,mul_add,mul_smul_comm,level,level]
  simp only [map_add,map_smul,smul_eq_mul,h₀,mul_zero,add_zero]
  push_cast
  ring

/-- Coefficient two places below the leading Newton coefficient. -/
def second (d : ℕ) (u : ℕ → ℝ) :=
  ∑ j ∈ range d, (1 + u j) * ∑ i ∈ range j, u i

private lemma second_nonneg (d : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ second d u := by
  exact sum_nonneg fun j _ => mul_nonneg (add_nonneg zero_le_one (hu _))
    (sum_nonneg fun i _ => hu i)

/-- Keeping the next level gives an explicit cost for moving an earlier root. -/
theorem second_bound (k : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ j < k+2, 0 ≤ L (B j)) :
    L (B (k+2)) + (∑ i ∈ range (k+2), u i) * L (B (k+1)) +
      second (k+2) u * L (B k) ≤ L (shifted (k+2) u) := by
  induction k generalizing L with
  | zero =>
    have H := functional_bound 0 u hu (timesStep L 1 (u 1)) (times_nonneg L _ (hu _) hL)
    rw [times_level,times_level] at H
    change _ ≤ L (step 1 (u 1) * shifted 1 u) at H
    rw [←update] at H
    simp [second,sum_range_succ,show 2=1+1 from rfl] at H ⊢
    linarith
  | succ k ih =>
    have H := ih (timesStep L (k+2) (u (k+2))) (times_nonneg L _ (hu _) hL)
    rw [times_level,times_level,times_level] at H
    change _ ≤ L (step (k+2) (u (k+2)) * shifted (k+2) u) at H
    rw [←update] at H
    have Q : second (k+3) u = second (k+2) u + (1+u (k+2)) * ∑ i ∈ range (k+2), u i :=
      sum_range_succ _ _
    rw [Q,sum_range_succ (n := k+2)]
    push_cast at H
    have extra := mul_nonneg (second_nonneg (k+2) u hu)
      (mul_nonneg (show 0 ≤ 2+u (k+2) by linarith [hu (k+2)]) (hL k (by omega)))
    linarith only [H, extra]

/-- In degrees at least three, equality forces every earlier displacement to vanish. -/
theorem equality_rigidity (k : ℕ) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (he : endpoint (shifted (k+3) u) = endpoint (B (k+3)) +
      (∑ i ∈ range (k+3), u i) * endpoint (B (k+2))) :
    ∀ i < k+2, u i = 0 := by
  have H := second_bound (k+1) u hu endpoint (fun j _ => base_nn j)
  rw [he] at H
  have hn := (add_le_iff_nonpos_right _).mp H
  have hp : 0 < endpoint (B (k+1)) := endpoint_positive _ (by simp)
  have hz : (∑ i ∈ range (k+2), u i) = 0 := by
    symm
    apply (sum_nonneg fun i _ => hu i).eq_or_lt.resolve_right
    intro ht
    have : 0 < second (k+3) u := by
      unfold second
      rw [sum_range_succ]
      exact add_pos_of_nonneg_of_pos (second_nonneg (k+2) u hu)
        (mul_pos (add_pos_of_pos_of_nonneg one_pos (hu _)) ht)
    exact (mul_pos this hp).not_ge hn
  exact fun i hi => (sum_eq_zero_iff_of_nonneg fun j _ => hu j).mp hz i (mem_range.mpr hi)

end MOResearchNotes.OscillatoryStability
