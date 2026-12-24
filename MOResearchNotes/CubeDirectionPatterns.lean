import MOResearchNotes.ExtremalBases

/-! Prescribed corner pairs, and the binary code for X-raying codimension-two faces. -/
noncomputable section
namespace MOResearchNotes.CubeDirectionPatterns
open MOResearchNotes.ExtremalBases Finset

/-- The opposite vertex. -/
def opposite {n : ℕ} (s : Fin n → Bool) : Fin n → Bool := fun j => !s j

private def amplitude {n : ℕ} (m : ℕ) (i j : Fin n) : ℝ := if i=j then (n:ℝ)+m+1 else 1

private def signedRow {n : ℕ} (m : ℕ) (i : Fin n) (s : Fin n → Bool) (j : Fin n) : ℝ :=
  if s j then amplitude m i j else -amplitude m i j

private def design {n : ℕ} (m : ℕ) (S : Fin n → Option (Fin n → Bool)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => match S i with
  | some s => signedRow m i s j
  | none => if i=j then (n:ℝ)+m+1 else 0

private lemma amp_pos {n : ℕ} (m : ℕ) (i j : Fin n) : 0 < amplitude m i j := by
  unfold amplitude
  split <;> positivity

private lemma design_diag {n : ℕ} (m : ℕ) (S : Fin n → Option (Fin n → Bool)) (i : Fin n) :
    ‖design m S i i‖ = (n:ℝ)+m+1 := by
  cases e : S i with
  | none => simp [design,e,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+m+1)]
  | some s => cases hs : s i <;> simp [design,e,hs,signedRow,amplitude,Real.norm_eq_abs,
                                        abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+m+1)]
              rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m])]; ring

private lemma design_off {n : ℕ} (m : ℕ) (S : Fin n → Option (Fin n → Bool))
    {i j : Fin n} (hij : i ≠ j) : ‖design m S i j‖ ≤ 1 := by
  cases e : S i with
  | none => simp [design,e,hij]
  | some s => cases hs : s j <;> simp [design,e,hs,signedRow,amplitude,hij]

private lemma design_independent {n : ℕ} (m : ℕ) (S : Fin n → Option (Fin n → Bool)) :
    LinearIndependent ℝ (fun i => design m S i) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  rw [design_diag]
  calc
    _ ≤ ∑ _j ∈ univ.erase i, (1:ℝ) := by
      apply sum_le_sum
      intro j hj
      exact design_off m S (Ne.symm (mem_erase.mp hj).1)
    _ ≤ n := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show (univ.erase i).card ≤ n by simp)
    _ < _ := by linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma sign_row {n : ℕ} (m : ℕ) (i : Fin n) (s : Fin n → Bool) (b : Bool) :
    signPattern (signedRow m i s) b = if b then opposite s else s := by
  funext j
  have hp := amp_pos m i j
  cases b <;> cases hs : s j <;> simp [signPattern,signedRow,opposite,hs,hp,not_lt.mpr hp.le]

private lemma reach_row {n : ℕ} (m : ℕ) (i : Fin n) (s : Fin n → Bool) (b : Bool) :
    Enters (vertex (if b then opposite s else s)) (signedRow m i s) := by
  refine ⟨if b then ((n:ℝ)+m+2)⁻¹ else -((n:ℝ)+m+2)⁻¹, fun j => ?_⟩
  have den : (0:ℝ) < n+m+2 := by positivity
  have hlo := mul_pos (inv_pos.mpr den) (amp_pos m i j)
  have hhi : ((n:ℝ)+m+2)⁻¹ * amplitude m i j < 1 := by
    rw [mul_comm,←div_eq_mul_inv,div_lt_one den]
    unfold amplitude
    split <;> linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
  cases b <;> cases hs : s j <;> simp [vertex,opposite,signedRow,hs,abs_lt] <;> constructor <;> linarith

/-- A basis realizing any list of prescribed antipodal corner pairs. An empty slot covers no corner. -/
private theorem scaled_basis {n : ℕ} (m : ℕ) (hn : 2 ≤ n) (S : Fin n → Option (Fin n → Bool)) :
    ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (∀ i, B i = design m S i) ∧ ∀ i t,
      Enters (vertex t) (B i) ↔ ∃ s, S i = some s ∧ (t=s ∨ t=opposite s) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank (design_independent m S) (by simp)
  refine ⟨B, (by intro i; simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]), fun i t => ?_⟩
  rw [show B i = design m S i by simp [B,coe_basisOfLinearIndependentOfCardEqFinrank]]
  cases e : S i with
  | none =>
    simp
    rintro ⟨a,ha⟩
    let j : Fin n := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hij : i ≠ j := by
      intro h
      have hh := congrArg Fin.val h
      by_cases he : i.val=0 <;> simp [j,he] at hh
    have := ha j
    simp [design,e,hij,abs_vertex] at this
  | some s =>
    simp only [Option.some.injEq,exists_eq_left']
    rw [show design m S i = signedRow m i s by funext j; simp [design,e]]
    constructor
    · intro he
      obtain ⟨b,hb⟩ := enters_sign he
      rw [sign_row] at hb
      cases b
      · exact Or.inl hb.symm
      · exact Or.inr hb.symm
    · rintro (rfl | rfl)
      · exact reach_row m i _ false
      · exact reach_row m i s true

/-- A basis realizing any list of corner pairs, including empty slots. -/
theorem prescribed_basis {n : ℕ} (hn : 2 ≤ n) (S : Fin n → Option (Fin n → Bool)) :
    ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ), ∀ i t,
      Enters (vertex t) (B i) ↔ ∃ s, S i = some s ∧ (t=s ∨ t=opposite s) := by
  obtain ⟨B,_,h⟩ := scaled_basis 0 hn S
  exact ⟨B,h⟩

private lemma rescale_line {n : ℕ} (x v : Fin n → ℝ) (u : ℝˣ) :
    Enters x (u • v) ↔ Enters x v := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t*(u:ℝ),fun j => by simpa [mul_assoc,Units.smul_def] using ht j⟩
  · rintro ⟨t,ht⟩
    refine ⟨t/(u:ℝ),fun j => ?_⟩
    change |x j + (t/(u:ℝ))*((u:ℝ)*v j)| < 1
    rw [←mul_assoc,div_mul_cancel₀ _ (Units.ne_zero _)]
    exact ht j

/-- The basis can be chosen in every entrywise neighbourhood of the ordered coordinate basis. -/
theorem nearby_prescribed_basis {n : ℕ} (hn : 2 ≤ n) (S : Fin n → Option (Fin n → Bool))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ),
      (∀ i j, |B i j - (if i=j then 1 else 0)| < ε) ∧ ∀ i t,
       Enters (vertex t) (B i) ↔ ∃ s, S i = some s ∧ (t=s ∨ t=opposite s) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ε⁻¹
  obtain ⟨A,hA,hcov⟩ := scaled_basis m hn S
  have diag (i : Fin n) : |A i i| = (n:ℝ)+m+1 := by rw [hA,←Real.norm_eq_abs,design_diag]
  have dn (i : Fin n) : A i i ≠ 0 := by
    have hp : 0 < |A i i| := by rw [diag]; positivity
    exact abs_pos.mp hp
  let w (i : Fin n) : ℝˣ := (Units.mk0 (A i i) (dn i))⁻¹
  refine ⟨A.unitsSMul w,?_,?_⟩
  · intro i j
    rw [Module.Basis.unitsSMul_apply]
    change |(A i i)⁻¹*(A i j) - (if i=j then 1 else 0)| < ε
    by_cases h : i=j
    · subst j; simpa [dn] using hε
    · rw [if_neg h,sub_zero,abs_mul,abs_inv,diag]
      have ho : |A i j| ≤ 1 := by rw [hA,←Real.norm_eq_abs]; exact design_off m S h
      have hm' : ε⁻¹ < (n:ℝ)+m+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h₁ : ((n:ℝ)+m+1)⁻¹ < ε := (inv_lt_comm₀ (by positivity) hε).2 hm'
      exact (mul_le_of_le_one_right (by positivity) ho).trans_lt h₁
  · intro i t
    rw [Module.Basis.unitsSMul_apply,rescale_line,hcov]

/-- Every pair of coordinate columns sees both possible relative signs. -/
def CoversPairs {n r : ℕ} (S : Fin r → Fin n → Bool) : Prop :=
  ∀ j k, j ≠ k → (∃ i, S i j = S i k) ∧ (∃ i, S i j ≠ S i k)

/-- Normalizing the top bit removes the choice between a column and its complement. -/
def code {n r : ℕ} (S : Fin (r+1) → Fin n → Bool) (j : Fin n) (t : Fin r) : Bool :=
  xor (S t.succ j) (S 0 j)

private lemma xor_eq_for_pair {a b c d : Bool} (h : xor a b = xor c d) :
    (a = c ↔ b = d) := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A family with `r+1` directions exists exactly up to dimension `2^r`. -/
theorem pair_sign_capacity (n r : ℕ) :
    (∃ S : Fin (r+1) → Fin n → Bool, CoversPairs S) ↔ n ≤ 2^r := by
  constructor
  · rintro ⟨S,hS⟩
    have hinj : Function.Injective (code S) := by
      intro j k h
      by_contra hne
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hS j k hne
      have same (i : Fin (r+1)) : S i j = S i k ↔ S 0 j = S 0 k := by
        refine Fin.cases Iff.rfl (fun t => ?_) i
        exact xor_eq_for_pair (congrFun h t)
      exact hb ((same b).mpr ((same a).mp ha))
    simpa using Fintype.card_le_of_injective (code S) hinj
  · intro hn
    obtain ⟨c⟩ : Nonempty (Fin n ↪ (Fin r → Bool)) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hn)
    let S : Fin (r+1) → Fin n → Bool := Fin.cons (fun _ => false) (fun i j => c j i)
    refine ⟨S, fun j k hjk => ⟨⟨0,rfl⟩,?_⟩⟩
    by_contra! h
    apply hjk
    apply c.injective
    exact funext fun i => h i.succ

/-- Entering the cube from every relative interior point of every codimension-two face. -/
def RaysEveryRidge {n r : ℕ} (v : Fin r → Fin n → ℝ) : Prop :=
  ∀ j k : Fin n, j ≠ k → ∀ x : Fin n → ℝ, |x j|=1 → |x k|=1 →
    (∀ l, l≠j → l≠k → |x l|<1) → ∃ i, Enters x (v i)

private lemma signed_enters {n : ℕ} (j k : Fin n) (x : Fin n → ℝ) (s : Fin n → Bool)
    (hj : x j = vertex s j) (hk : x k = vertex s k)
    (hrest : ∀ l, l≠j → l≠k → |x l|<1) : Enters x (vertex s) := by
  letI : Nonempty (Fin n) := ⟨j⟩
  let slack (l : Fin n) : ℝ := if l=j ∨ l=k then 1 else 1-|x l|
  obtain ⟨l,_,hl⟩ := univ.exists_min_image slack univ_nonempty
  have hpos : 0 < slack l := by
    unfold slack
    split_ifs with h
    · norm_num
    · have h' := not_or.mp h; linarith [hrest l h'.1 h'.2]
  have hlt : slack l ≤ 1 := by simpa [slack] using hl j (mem_univ j)
  refine ⟨-(slack l/2), fun a => ?_⟩
  by_cases ha : a=j ∨ a=k
  · have hactive : x a = vertex s a := ha.elim (fun h => h ▸ hj) (fun h => h ▸ hk)
    rw [hactive]
    cases hs : s a <;> simp [vertex,hs,abs_lt] <;> constructor <;> linarith
  · have hh := hl a (mem_univ a)
    rw [show slack a = 1 - |x a| by simp [slack,ha]] at hh
    calc
      _ ≤ |x a| + |-(slack l/2)*vertex s a| := abs_add_le _ _
      _ < 1 := by rw [abs_mul,abs_neg,abs_of_pos (half_pos hpos),abs_vertex,mul_one]; linarith

private lemma neg_direction {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ)
    (h : Enters x (vertex (opposite s))) : Enters x (vertex s) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨-t,fun j => ?_⟩
  have hh := ht j
  cases hs : s j <;> simpa [vertex,opposite,hs] using hh

private lemma oriented_choice {n : ℕ} (s : Fin n → Bool) (j k : Fin n) {a b : ℝ}
    (ha : |a|=1) (hb : |b|=1) (h : (s j = s k ↔ a=b)) :
    (a=vertex s j ∧ b=vertex s k) ∨ (a=vertex (opposite s) j ∧ b=vertex (opposite s) k) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl | rfl <;>
    cases h₁ : s j <;> cases h₂ : s k <;> norm_num [h₁,h₂] at h <;> norm_num [vertex,opposite,h₁,h₂]

private lemma geometric_upper {n r : ℕ} (S : Fin r → Fin n → Bool) (h : CoversPairs S) :
    RaysEveryRidge (fun i => vertex (S i)) := by
  intro j k hjk x hj hk hrest
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h j k hjk
  obtain ⟨i,hi⟩ : ∃ i, (S i j = S i k ↔ x j=x k) := by
    by_cases e : x j=x k
    · exact ⟨a,iff_of_true ha e⟩
    · exact ⟨b,iff_of_false hb e⟩
  rcases oriented_choice (S i) j k hj hk hi with ⟨aj,ak⟩ | ⟨aj,ak⟩
  · exact ⟨i,signed_enters j k x _ aj ak hrest⟩
  · exact ⟨i,neg_direction (S i) x (signed_enters j k x _ aj ak hrest)⟩

private lemma geometric_lower {n r : ℕ} (v : Fin r → Fin n → ℝ) (h : RaysEveryRidge v) :
    CoversPairs (fun i j => decide (v i j<0)) := by
  intro j k hjk
  let center (z : ℝ) (l : Fin n) : ℝ := if l=j then 1 else if l=k then z else 0
  have witness (z : ℝ) (hz : |z|=1) : ∃ i t, |1+t*v i j|<1 ∧ |z+t*v i k|<1 := by
    obtain ⟨i,t,ht⟩ := h j k hjk (center z) (by simp [center]) (by simp [center,hjk.symm,hz])
      (by intro l hj hk; simp [center,hj,hk])
    exact ⟨i,t,by simpa [center] using ht j, by simpa [center,hjk.symm] using ht k⟩
  obtain ⟨i,t,hi,hk⟩ := witness 1 (by norm_num)
  obtain ⟨a,b,ha,hb⟩ := witness (-1) (by norm_num)
  have ii : t*v i j < 0 := by linarith [(abs_lt.mp hi).2]
  have ik : t*v i k < 0 := by linarith [(abs_lt.mp hk).2]
  have aj : b*v a j < 0 := by linarith [(abs_lt.mp ha).2]
  have ak : 0 < b*v a k := by linarith [(abs_lt.mp hb).1]
  constructor
  · refine ⟨i,?_⟩
    rcases mul_neg_iff.mp ii with ⟨ht,h₁⟩ | ⟨ht,h₁⟩ <;>
      rcases mul_neg_iff.mp ik with ⟨ht',h₂⟩ | ⟨ht',h₂⟩ <;> simp [h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le] <;> linarith
  · refine ⟨a,?_⟩
    rcases mul_neg_iff.mp aj with ⟨ht,h₁⟩ | ⟨ht,h₁⟩ <;>
      rcases mul_pos_iff.mp ak with ⟨ht',h₂⟩ | ⟨ht',h₂⟩ <;> simp [h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le] <;> linarith

/-- The actual cube admits `r+1` such directions if and only if `n ≤ 2^r`. -/
theorem ridge_capacity (n r : ℕ) :
    (∃ v : Fin (r+1) → Fin n → ℝ, RaysEveryRidge v) ↔ n ≤ 2^r := by
  rw [←pair_sign_capacity]
  constructor
  · rintro ⟨v,hv⟩; exact ⟨_,geometric_lower v hv⟩
  · rintro ⟨S,hS⟩; exact ⟨_,geometric_upper S hS⟩

/-- One step of length 1/2 in the sup norm sends the whole closed cube
into the half cube. Only the signs of the starting point matter. -/
theorem half_step {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    ∀ j, |x j - vertex (fun k => decide (0 ≤ x k)) j / 2| ≤ 1/2 := by
  intro j
  have ⟨hl,hu⟩ := abs_le.mp (hx j)
  by_cases h : 0 ≤ x j <;> apply abs_le.mpr <;> constructor <;> simp only [vertex, decide_eq_true_eq, h, if_true, if_false] <;> linarith

/-- The X-ray number of the (n+1)-cube. Even the whole closed cube can
be covered by 2^n directions, one per antipodal pair. -/
theorem cube_capacity (n r : ℕ) :
    (∃ v : Fin r → Fin (n+1) → ℝ,
      ∀ x : Fin (n+1) → ℝ, (∀ j, |x j| ≤ 1) → ∃ i, Enters x (v i)) ↔ 2^n ≤ r := by
  classical
  constructor
  · rintro ⟨v,h⟩
    have hc := witness_count v
    have no : (univ.filter fun s : Fin (n+1) → Bool =>
        ∀ i, ¬ Enters (vertex s) (v i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨i,hi⟩ := h (vertex s) (fun j => (abs_vertex s j).le)
      exact (mem_filter.mp hs).2 i hi
    rw [no, card_empty, pow_succ] at hc
    omega
  · intro h
    obtain ⟨e⟩ : Nonempty ((Fin n → Bool) ↪ Fin r) :=
      Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h)
    let v : Fin r → Fin (n+1) → ℝ :=
      Function.extend e (fun s => vertex (Fin.cons true s)) (fun _ _ => 1)
    have rep (s : Fin (n+1) → Bool) (hs : s 0 = true) : ∃ i, v i = vertex s := by
      refine ⟨e (fun j => s j.succ), ?_⟩
      unfold v
      rw [e.injective.extend_apply]
      congr 1
      funext j
      refine Fin.cases (by simp [hs]) (fun i => ?_) j
      simp
    refine ⟨v, fun x hx => ?_⟩
    let s (j : Fin (n+1)) := decide (0 ≤ x j)
    have he : Enters x (vertex s) := by
      refine ⟨-(1/2), fun j => ?_⟩
      rw [show x j + -(1/2) * vertex s j = x j - vertex s j / 2 by ring]
      exact lt_of_le_of_lt (half_step x hx j) (by norm_num)
    cases h₀ : s 0 with
    | true =>
      obtain ⟨i,hi⟩ := rep s h₀
      exact ⟨i,hi.symm ▸ he⟩
    | false =>
      obtain ⟨i,hi⟩ := rep (opposite s) (by simp [opposite,h₀])
      refine ⟨i,?_⟩
      rw [hi]
      apply neg_direction
      rw [show opposite (opposite s) = s by funext j; simp [opposite]]
      exact he

end MOResearchNotes.CubeDirectionPatterns
