import Mathlib

/-! # Extremal bases in the real cube
A direction enters the open cube at a vertex only if all its oriented coordinate
signs agree with that vertex. We count the two orientations of each line. -/
namespace MOResearchNotes.ExtremalBases
open scoped Classical

def vertex {n : ℕ} (s : Fin n → Bool) (j : Fin n) : ℝ :=
  if s j then 1 else -1

/-- Coordinate model of a line entering the open unit ball of the sup norm. -/
def Enters {n : ℕ} (s v : Fin n → ℝ) : Prop :=
  ∃ t : ℝ, ∀ j, |s j + t * v j| < 1

/-- The vertex singled out by one orientation of a line. Zero coordinates
cannot enter the interior in either orientation. -/
noncomputable def signPattern {n : ℕ} (v : Fin n → ℝ) (positive : Bool) : Fin n → Bool :=
  fun j => if positive then decide (v j < 0) else decide (0 < v j)

lemma enters_sign {n : ℕ} {s : Fin n → Bool} {v : Fin n → ℝ}
    (h : Enters (vertex s) v) : ∃ b : Bool, signPattern v b = s := by
  obtain ⟨t, ht⟩ := h
  by_cases hp : 0 < t
  · refine ⟨true, funext fun j => ?_⟩
    have hj := abs_lt.mp (ht j)
    cases hs : s j <;> simp [vertex, hs] at hj <;> simp [signPattern] <;> nlinarith
  · refine ⟨false, funext fun j => ?_⟩
    have hj := abs_lt.mp (ht j)
    cases hs : s j <;> simp [vertex, hs] at hj <;> simp [signPattern] <;> nlinarith

lemma cube_card_gt (n : ℕ) (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    omega

/-- At least `2^n - 2r` vertices witness that none of `r` prescribed
directions enters the cube. -/
theorem witness_count {n r : ℕ} (v : Fin r → Fin n → ℝ) :
    2 ^ n - 2 * r ≤ (Finset.univ.filter fun s : Fin n → Bool =>
      ∀ i, ¬ Enters (vertex s) (v i)).card := by
  classical
  let f : Fin r × Bool → (Fin n → Bool) := fun x => signPattern (v x.1) x.2
  let bad := Finset.univ.image f
  have hb : bad.card ≤ 2 * r := by
    calc bad.card ≤ (Finset.univ : Finset (Fin r × Bool)).card := Finset.card_image_le
         _ = 2 * r := by simp [Nat.mul_comm]
  have hw : (Finset.univ \ bad) ⊆
      (Finset.univ.filter fun s : Fin n → Bool => ∀ i, ¬ Enters (vertex s) (v i)) := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    obtain ⟨b, hb⟩ := enters_sign hi
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨(i,b), Finset.mem_univ _, hb⟩)
  have hc := Finset.card_le_card hw
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad)] at hc
  simp at hc
  omega

/-- In particular *every* family of n real directions, including each
basis, has an extremal witness as soon as n ≥ 3. -/
theorem extremal_cube {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Fin n → ℝ) :
    ∃ s : Fin n → Bool, ∀ i, ¬ Enters (vertex s) (v i) := by
  classical
  have hc := witness_count v
  have hpos := cube_card_gt n hn
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun s : Fin n → Bool => ∀ i, ¬ Enters (vertex s) (v i)).card)
  exact ⟨s,(Finset.mem_filter.mp hs).2⟩


/-- Banakh's extremality condition, expressed with the actual sup norm. -/
def IsExtremal {n : ℕ} (v : Fin n → Fin n → ℝ) : Prop :=
  ∃ x : Fin n → ℝ, ‖x‖ = 1 ∧ ∀ i (t : ℝ), 1 ≤ ‖x + t • v i‖

lemma abs_vertex {n : ℕ} (s : Fin n → Bool) (j : Fin n) : |vertex s j| = 1 := by
  cases h : s j <;> simp [vertex, h]

theorem all_bases_extremal {n : ℕ} (hn : 3 ≤ n)
    (B : Module.Basis (Fin n) ℝ (Fin n → ℝ)) : IsExtremal B := by
  obtain ⟨s, hs⟩ := extremal_cube hn B
  have hn' : 0 < n := by omega
  let j : Fin n := ⟨0, hn'⟩
  refine ⟨vertex s, le_antisymm ?_ ?_, ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      simp [Real.norm_eq_abs, abs_vertex]
  · by_contra! h
    have := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mp h j
    simp [Real.norm_eq_abs, abs_vertex] at this
  · intro i t
    by_contra! h
    apply hs i
    exact ⟨t, fun j => (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mp h j⟩

private def diagonal (i j : Fin 2) : ℝ := if i=1 ∧ j=1 then -1 else 1

private lemma independent_diag : LinearIndependent ℝ diagonal := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h₀ := congrFun hc (0 : Fin 2)
  have h₁ := congrFun hc (1 : Fin 2)
  simp [Fin.sum_univ_two, diagonal] at h₀ h₁
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

theorem dimension_two : ∃ B : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ), ¬ IsExtremal B := by
  let B := basisOfLinearIndependentOfCardEqFinrank independent_diag (by simp)
  refine ⟨B, ?_⟩
  rintro ⟨x, hx, bad⟩
  have bound (j : Fin 2) : |x j| ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mp hx.le j
  have f (i : Fin 2) (t : ℝ) : ¬ (∀ j, |x j + t * diagonal i j| < 1) := by
    intro h
    have hn : ‖x + t • B i‖ < 1 :=
      (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)).mpr (by
        intro j
        simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank, Real.norm_eq_abs] using h j)
    exact (not_lt_of_ge (bad i t)) hn
  have h₀ := abs_le.mp (bound 0)
  have h₁ := abs_le.mp (bound 1)
  by_cases a : 0 ≤ x 0 <;> by_cases b : 0 ≤ x 1
  · apply f 0 (-(1/2)); intro j; fin_cases j <;> simp [diagonal, abs_lt] <;> constructor <;> linarith
  · apply f 1 (-(1/2)); intro j; fin_cases j <;> simp [diagonal, abs_lt] <;> constructor <;> linarith
  · apply f 1 (1/2); intro j; fin_cases j <;> simp [diagonal, abs_lt] <;> constructor <;> linarith
  · apply f 0 (1/2); intro j; fin_cases j <;> simp [diagonal, abs_lt] <;> constructor <;> linarith

theorem dimension_one : ∃ B : Module.Basis (Fin 1) ℝ (Fin 1 → ℝ), ¬ IsExtremal B := by
  let B := Pi.basisFun ℝ (Fin 1)
  refine ⟨B, ?_⟩
  rintro ⟨x, hx, h⟩
  have z : x + (-x 0) • B 0 = 0 := by
    ext j
    fin_cases j
    simp [B, Pi.basisFun_apply]
  have := h 0 (-x 0)
  rw [z, norm_zero] at this
  norm_num at this

theorem classification {n : ℕ} (hn : 0 < n) :
    (∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ), ¬ IsExtremal B) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨B,h⟩
    by_contra! h'
    exact h (all_bases_extremal h' B)
  · intro h
    interval_cases n
    · exact dimension_one
    · exact dimension_two


private def oneNegative {n : ℕ} (i j : Fin n) : ℝ := 1 - (if i=j then 2 else 0)

private lemma oneNegative_independent {n : ℕ} (hn : 3 ≤ n) :
    LinearIndependent ℝ (oneNegative (n := n)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have coord (j : Fin n) : (∑ l, c l) = 2*c j := by
    have hh := congrFun hc j
    simp [oneNegative,Pi.smul_apply,smul_eq_mul,mul_sub,mul_ite,
      Finset.sum_sub_distrib] at hh
    linarith
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => coord j)
  simp [←Finset.mul_sum] at eq
  have hn' : (n:ℝ) ≠ 2 := by exact_mod_cast (show n ≠ 2 by omega)
  have hsum := eq.resolve_left hn'
  linarith [coord i]

private def pattern {n : ℕ} (z : Fin n × Bool) (j : Fin n) : Bool :=
  if z.1=j then z.2 else !z.2

private lemma oneNegative_pattern {n : ℕ} (i : Fin n) (b : Bool) :
    signPattern (oneNegative i) b = pattern (i,b) := by
  funext j
  cases b <;> by_cases he : i=j <;> simp [signPattern,pattern,oneNegative,he]

private lemma pattern_enters {n : ℕ} (i : Fin n) (b : Bool) :
    Enters (vertex (pattern (i,b))) (oneNegative i) := by
  cases b
  · refine ⟨-1,fun j => ?_⟩
    by_cases h : i=j <;> norm_num [pattern,vertex,oneNegative,h]
  · refine ⟨1,fun j => ?_⟩
    by_cases h : i=j <;> norm_num [pattern,vertex,oneNegative,h]

private lemma pattern_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (pattern (n := n)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  by_cases hij : i=j
  · subst j
    have := congrFun h i
    simpa [pattern] using this
  · have hc : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      simp [hij]; omega
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp at hk
    have e₁ := congrFun h i
    have e₂ := congrFun h k
    simp [pattern,Ne.symm hij] at e₁
    simp [pattern,Ne.symm hk.1,Ne.symm hk.2] at e₂
    cases b <;> cases c <;> simp at e₁ e₂

/-- The basis with one negative entry in each column attains the lower bound. -/
theorem sharp_witness_count {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (Finset.univ.filter fun s : Fin n → Bool => ∀ i, ¬ Enters (vertex s) (B i)).card
        = 2^n - 2*n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank (oneNegative_independent hn) (by simp)
  refine ⟨B, ?_⟩
  let covered := Finset.univ.image (pattern (n := n))
  have card : covered.card = 2*n := by
    rw [show covered.card = (Finset.univ : Finset (Fin n × Bool)).card from
      Finset.card_image_of_injective _ (pattern_injective hn)]
    simp [Nat.mul_comm]
  have hw : (Finset.univ.filter fun s : Fin n → Bool => ∀ i, ¬ Enters (vertex s) (B i)) =
      Finset.univ \ covered := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and, Finset.mem_sdiff]
    constructor
    · intro hs hcov
      obtain ⟨⟨i,b⟩,_,hh⟩ := Finset.mem_image.mp hcov
      subst s
      apply hs i
      simpa only [B,coe_basisOfLinearIndependentOfCardEqFinrank] using pattern_enters i b
    · intro hs i he
      obtain ⟨b,hb⟩ := enters_sign he
      apply hs
      refine Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,?_⟩
      simpa only [B,coe_basisOfLinearIndependentOfCardEqFinrank,oneNegative_pattern] using hb
  rw [hw,Finset.card_sdiff_of_subset (Finset.subset_univ _),card]
  simp

end MOResearchNotes.ExtremalBases
