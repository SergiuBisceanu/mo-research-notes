import MOResearchNotes.CycleRetractions

/-! Digit coordinates for maps of the labelled cycle. A digit d records
one minus the signed increment of the image, so d runs from 0 to 2. -/
namespace MOResearchNotes.CycleMapCounts
open DigitalFixedPoints
set_option autoImplicit false
noncomputable section
open Classical

def graph (n : ℕ) := SimpleGraph.circulantGraph ({1} : Set (ZMod n))

private theorem near_iff {n : ℕ} (a b : ZMod n) :
    (a = b ∨ (graph n).Adj a b) ↔ b = a ∨ b = a+1 ∨ b = a-1 := by
  simp only [graph, SimpleGraph.circulantGraph_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h|⟨_,h|h⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (by linear_combination -h))
    · exact Or.inr (Or.inl (by linear_combination h))
  · rintro (rfl|rfl|rfl)
    · exact Or.inl rfl
    · by_cases h : a = a+1
      · exact Or.inl h
      · exact Or.inr ⟨h,Or.inr (by abel)⟩
    · by_cases h : a = a-1
      · exact Or.inl h
      · exact Or.inr ⟨h,Or.inl (by abel)⟩

abbrev Map (n : ℕ) := {f : ZMod n → ZMod n // ContinuousMap (graph n) f}

theorem continuous_iff_steps {n : ℕ} (f : ZMod n → ZMod n) : ContinuousMap (graph n) f ↔
    ∀ x, ∃ d : Fin 3, f (x+1) = f x + 1 - d.val := by
  constructor
  · intro h x
    have hc : f x = f (x+1) ∨ (graph n).Adj (f x) (f (x+1)) := by
      rcases (near_iff x (x+1)).mpr (Or.inr (Or.inl rfl)) with he|ha
      · exact Or.inl (congrArg f he)
      · exact h ha
    rcases (near_iff _ _).mp hc with h0|h1|h2
    · exact ⟨1,by simpa using h0⟩
    · exact ⟨0,by simpa using h1⟩
    · exact ⟨2,by rw [h2]; norm_num; ring⟩
  · intro h x y hxy
    have rel (z : ZMod n) : f z = f (z+1) ∨ (graph n).Adj (f z) (f (z+1)) := by
      obtain ⟨d,hd⟩ := h z
      apply (near_iff _ _).mpr
      fin_cases d
      · exact Or.inr (Or.inl (by simpa using hd))
      · exact Or.inl (by simpa using hd)
      · exact Or.inr (Or.inr (by rw [hd]; norm_num; ring))
    rcases (near_iff x y).mp (Or.inr hxy) with he|he|he
    · exact Or.inl (congrArg f he.symm)
    · exact he ▸ rel x
    · have eq : x = y+1 := by rw [he]; abel
      rw [eq]; exact (rel y).imp Eq.symm SimpleGraph.Adj.symm

def digit {n : ℕ} (f : Map n) (x : ZMod n) : Fin 3 :=
  ((continuous_iff_steps f.val).mp f.property x).choose

theorem digit_spec {n : ℕ} (f : Map n) (x : ZMod n) :
    f.val (x+1) = f.val x + 1 - (digit f x).val :=
  ((continuous_iff_steps f.val).mp f.property x).choose_spec

theorem digit_unique {n : ℕ} (hn : 3 ≤ n) (f : Map n) (x : ZMod n) (d : Fin 3)
    (hd : f.val (x+1) = f.val x+1-d.val) : digit f x = d := by
  have he : (((digit f x).val : ℕ) : ZMod n) = d.val := by
    linear_combination digit_spec f x - hd
  apply Fin.ext
  have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (digit f x).isLt hn),
    Nat.mod_eq_of_lt (lt_of_lt_of_le d.isLt hn)] at h

def lossSum {n : ℕ} (d : ZMod n → Fin 3) (i : ℕ) := ∑ j ∈ Finset.range i, (d j).val

theorem prefix_mono {n : ℕ} (d : ZMod n → Fin 3) : Monotone (lossSum d) :=
  monotone_nat_of_le_succ (by intro i; simp [lossSum,Finset.sum_range_succ])

theorem normal_form {n : ℕ} (f : Map n) (i : ℕ) :
    f.val (i : ZMod n) = f.val 0 + i - lossSum (digit f) i := by
  induction i with
  | zero => simp [lossSum]
  | succ i ih => rw [Nat.cast_succ,digit_spec,ih]; simp [lossSum,Finset.sum_range_succ]; ring

theorem closes {n : ℕ} (f : Map n) : n ∣ lossSum (digit f) n := by
  have h := normal_form f n
  rw [ZMod.natCast_self] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  linear_combination h

def integrate {n : ℕ} (c : ZMod n) (d : ZMod n → Fin 3) (x : ZMod n) : ZMod n :=
  c + x - lossSum d x.val

theorem integrate_step {n : ℕ} [NeZero n] (c : ZMod n) (d : ZMod n → Fin 3)
    (cl : n ∣ lossSum d n) (x : ZMod n) :
    integrate c d (x+1) = integrate c d x + 1 - (d x).val := by
  have hx := x.val_lt
  have e : x + 1 = ((x.val+1 : ℕ) : ZMod n) := by simp
  by_cases hb : x.val+1 < n
  · have v : (x+1).val = x.val+1 := by rw [e]; exact ZMod.val_natCast_of_lt hb
    simp [integrate,v,lossSum,Finset.sum_range_succ]; ring
  · have eq : x.val+1 = n := by omega
    rw [eq,ZMod.natCast_self] at e
    have hd : (lossSum d (x.val+1) : ZMod n) = 0 := by
      rw [eq]; exact (ZMod.natCast_eq_zero_iff _ _).mpr cl
    simp [lossSum,Finset.sum_range_succ] at hd
    simp [integrate,e,lossSum]
    linear_combination hd - e

def formEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) : Map n ≃
    ZMod n × {d : ZMod n → Fin 3 // n ∣ lossSum d n} where
  toFun f := (f.val 0,⟨digit f,closes f⟩)
  invFun v := ⟨integrate v.1 v.2.val,(continuous_iff_steps _).mpr
    (fun x => ⟨v.2.val x,integrate_step _ _ v.2.property x⟩)⟩
  left_inv f := by
    apply Subtype.ext; funext x
    simpa [integrate] using (normal_form f x.val).symm
  right_inv v := by
    apply Prod.ext
    · simp [integrate,lossSum]
    · apply Subtype.ext; funext x
      apply digit_unique hn
      exact integrate_step _ _ v.2.property _

theorem integrated_fixed {n : ℕ} (c : ZMod n) (d : ZMod n → Fin 3) (x : ZMod n) :
    integrate c d x = x ↔ (lossSum d x.val : ZMod n) = c := by
  unfold integrate; constructor <;> intro h <;> linear_combination -h


def fixedSet {n : ℕ} [NeZero n] (f : Map n) : Finset (ZMod n) :=
  Finset.univ.filter fun x => f.val x = x

def level {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) (c : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun x => (lossSum d x.val : ZMod n) = c

theorem fixed_is_level {n : ℕ} [NeZero n] (f : Map n) :
    fixedSet f = level (digit f) (f.val 0) := by
  ext x
  have h := normal_form f x.val
  simp only [ZMod.natCast_zmod_val] at h
  simp only [fixedSet,level,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h]; constructor <;> intro e <;> linear_combination -e

theorem exact_card {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : ℕ) :
    Nat.card {f : Map n // (fixedSet f).card = k} =
      Nat.card {v : ZMod n × {d : ZMod n → Fin 3 // n ∣ lossSum d n} //
        (level v.2.val v.1).card = k} := by
  apply Nat.card_congr
  exact (formEquiv hn).subtypeEquiv fun f => by rw [fixed_is_level]; rfl

def arc (n k : ℕ) [NeZero n] : Finset (ZMod n) := Finset.univ.filter fun x => x.val < k

def Normalized {n : ℕ} (k : ℕ) (d : ZMod n → Fin 3) : Prop :=
  lossSum d n = n ∧ (∀ j : ℕ, j+1 < k → d (j : ZMod n) = 0) ∧
  d ((k-1 : ℕ) : ZMod n) ≠ 0 ∧ d ((n-1 : ℕ) : ZMod n) ≠ 0

private theorem next {n : ℕ} (d : ZMod n → Fin 3) (j : ℕ) :
    lossSum d (j+1) = lossSum d j + (d j).val := Finset.sum_range_succ _ _

private theorem prefix_zero {n k : ℕ} (d : ZMod n → Fin 3)
    (h : ∀ j : ℕ, j+1 < k → d (j : ZMod n) = 0) {i : ℕ} (hi : i < k) : lossSum d i = 0 := by
  induction i with
  | zero => simp [lossSum]
  | succ i ih => rw [next,ih (by omega),h i hi]; rfl

private theorem finval_pos {d : Fin 3} (h : d ≠ 0) : 0 < d.val := by
  by_contra hn; apply h; apply Fin.ext; simp; omega

private theorem normalized_level {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k < n)
    (d : ZMod n → Fin 3) (hd : Normalized k d) :
    level d 0 = arc n k := by
  obtain ⟨ht,hz,hb,he⟩ := hd
  ext x
  simp only [level,arc,Finset.mem_filter,Finset.mem_univ,true_and,ZMod.natCast_eq_zero_iff]
  rw [CycleRetractions.fixed_loss _ (prefix_mono d) ht (Nat.le_of_lt x.val_lt)]
  constructor
  · intro h
    by_contra hnk
    have e1 : k-1+1 = k := by omega
    have h1 := next d (k-1)
    rw [e1] at h1
    have lo := prefix_mono d (show k ≤ x.val by omega)
    have h₁ := finval_pos hb
    have e2 : n-1+1 = n := by omega
    have h2 := next d (n-1)
    rw [e2,ht] at h2
    have hi := x.val_lt
    have up := prefix_mono d (show x.val ≤ n-1 by omega)
    have h₂ := finval_pos he
    omega
  · intro h; exact Or.inl (prefix_zero d hz h)

private theorem loss_bounds {n : ℕ} (d : ZMod n → Fin 3) (i : ℕ) : lossSum d i ≤ 2*i := by
  induction i with
  | zero => simp [lossSum]
  | succ i ih => rw [next]; have h := (d (i : ZMod n)).isLt; omega

private theorem less_max_of_zero {n : ℕ} (d : ZMod n → Fin 3) (hn : 0 < n) (hz : d 0 = 0) :
    lossSum d n < 2*n := by
  suffices  ∀ i, lossSum d (i+1) < 2*(i+1) from by simpa [Nat.sub_add_cancel hn] using this (n-1)
  intro i
  induction i with
  | zero => simp [lossSum,hz]
  | succ i ih => rw [next]; have h := (d ((i+1 : ℕ) : ZMod n)).isLt; omega

private theorem only_multiple {n u : ℕ} (hp : 0 < u) (hu : u < 2*n) (hd : n ∣ u) : u = n := by
  obtain ⟨t,rfl⟩ := hd
  have ht : t < 2 := by by_contra h; nlinarith [Nat.mul_le_mul_left n (show 2 ≤ t by omega)]
  interval_cases t <;> simp_all

/-- The two boundary steps cannot extend a proper fixed arc. -/
private theorem arc_steps {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n)
    (f : Map n) (ha : fixedSet f = arc n k) : f.val 0 = 0 ∧
    (∀ j : ℕ, j+1 < k → digit f (j : ZMod n) = 0) ∧
    digit f ((k-1 : ℕ) : ZMod n) ≠ 0 ∧ digit f ((n-1 : ℕ) : ZMod n) ≠ 0 := by
  have fixed (x : ZMod n) : f.val x = x ↔ x.val < k := by
    have := Finset.ext_iff.mp ha x
    simpa [fixedSet,arc] using this
  have f0 : f.val 0 = 0 := (fixed _).mpr (by simp; omega)
  have hz (j : ℕ) (hj : j+1 < k) : digit f (j : ZMod n) = 0 := by
    have h1 := (fixed (j : ZMod n)).mpr (by rw [ZMod.val_natCast_of_lt (by omega : j<n)]; omega)
    have h2 := (fixed ((j+1 : ℕ) : ZMod n)).mpr
      (by rwa [ZMod.val_natCast_of_lt (by omega : j+1<n)])
    apply digit_unique hn
    simpa [h1] using h2
  have hb : digit f ((k-1 : ℕ) : ZMod n) ≠ 0 := by
    intro hh
    have h1 := (fixed ((k-1 : ℕ) : ZMod n)).mpr
      (by rw [ZMod.val_natCast_of_lt (by omega : k-1<n)]; omega)
    have he := digit_spec f ((k-1 : ℕ) : ZMod n)
    rw [h1,hh] at he
    simp only [Fin.val_zero,Nat.cast_zero,sub_zero] at he
    rw [← Nat.cast_succ,show (k-1).succ=k by omega] at he
    have hc := (fixed _).mp he
    rw [ZMod.val_natCast_of_lt hkn] at hc; omega
  have he : digit f ((n-1 : ℕ) : ZMod n) ≠ 0 := by
    intro hh
    have h1 := digit_spec f ((n-1 : ℕ) : ZMod n)
    have eq : ((n-1 : ℕ) : ZMod n)+1 = 0 := by
      rw [← Nat.cast_succ,show (n-1).succ=n by omega,ZMod.natCast_self]
    rw [eq,f0,hh] at h1
    simp at h1
    have hf : f.val ((n-1 : ℕ) : ZMod n) = ((n-1 : ℕ) : ZMod n) := by linear_combination -h1-eq
    have hc := (fixed _).mp hf
    rw [ZMod.val_natCast_of_lt (by omega : n-1<n)] at hc; omega
  exact ⟨f0,hz,hb,he⟩

/-- The zero-winding criterion also covers singleton fixed arcs. -/
theorem neutral_arc_criterion {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n)
    (f : Map n) : fixedSet f = arc n k ∧ lossSum (digit f) n = n ↔
      f.val 0 = 0 ∧ Normalized k (digit f) := by
  constructor
  · rintro ⟨ha,hd⟩
    obtain ⟨h0,hz,hb,he⟩ := arc_steps hn hk hkn f ha
    exact ⟨h0,hd,hz,hb,he⟩
  · rintro ⟨h0,hd⟩
    exact ⟨by rw [fixed_is_level,h0,normalized_level hk hkn _ hd],hd.1⟩

theorem normalized_iff_arc {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n)
    (f : Map n) : fixedSet f = arc n k ↔ f.val 0 = 0 ∧ Normalized k (digit f) := by
  constructor
  · intro ha
    obtain ⟨f0,hz,hb,he⟩ := arc_steps hn (by omega) hkn f ha
    refine ⟨f0,?_,hz,hb,he⟩
    apply only_multiple _ (less_max_of_zero _ (by omega) (by simpa using hz 0 (by omega))) (closes f)
    have h1 := next (digit f) (k-1)
    rw [show k-1+1=k by omega] at h1
    have hl := prefix_mono (digit f) (Nat.le_of_lt hkn)
    have hp := finval_pos hb
    omega
  · rintro ⟨hc,hd⟩
    rw [fixed_is_level,hc,normalized_level (by omega) hkn _ hd]


abbrev Free (t : ℕ) := Fin 2 ⊕ Fin t
abbrev Place (s t : ℕ) := Fin s ⊕ Free t
abbrev N (s t : ℕ) := s+t+2
abbrev Code (t : ℕ) := (i : Free t) → Fin (CycleRetractions.choices t i)

def coordinate (s t : ℕ) : Place s t → ℕ
  | .inl j => j.val
  | .inr (.inl j) => if j = 0 then s else s+t+1
  | .inr (.inr j) => s+1+j.val

private theorem coord_lt (s t : ℕ) (u : Place s t) : coordinate s t u < N s t := by
  rcases u with j|j|j
  · have := j.isLt; simp [coordinate,N]; omega
  · fin_cases j <;> simp [coordinate,N]
    omega
  · have := j.isLt; simp [coordinate,N]; omega

def slot (s t : ℕ) : Place s t ≃ ZMod (N s t) where
  toFun j := (coordinate s t j : ℕ)
  invFun x := if h : x.val < s then .inl ⟨x.val,h⟩
    else if he : x.val = s then .inr (.inl 0)
    else if h : x.val < s+t+1 then .inr (.inr ⟨x.val-(s+1),by omega⟩)
    else .inr (.inl 1)
  left_inv j := by
    dsimp only
    simp only [ZMod.val_natCast_of_lt (coord_lt s t j)]
    rcases j with j|j|j
    · simp [coordinate,j.isLt]
    · fin_cases j <;> simp [coordinate,show ¬s+t+1<s by omega,show s+t+1≠s by omega]
    · have h := j.isLt
      simp [coordinate,show ¬s+1+j.val<s by omega,show s+1+j.val≠s by omega,
        show s+1+j.val<s+t+1 by omega]
  right_inv x := by
    have h := x.val_lt
    change x.val < s+t+2 at h
    conv_rhs => rw [← ZMod.natCast_zmod_val x]
    dsimp only
    apply congrArg (fun z : ℕ => (z : ZMod (N s t)))
    split_ifs with h1 h2 h3 <;> simp_all [coordinate] <;> omega

private theorem at_slot (s t : ℕ) (j : Place s t) : ((slot s t) j).val = coordinate s t j :=
  ZMod.val_natCast_of_lt (coord_lt _ _ _)

private theorem fullSum {n : ℕ} [NeZero n] (d : ZMod n → Fin 3) : lossSum d n = ∑ x, (d x).val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [lossSum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro x _
    let y : ZMod (n+1) := x
    change (d (y.val : ZMod (n+1))).val = (d y).val
    rw [ZMod.natCast_zmod_val]


def Allowed (s t : ℕ) (d : ZMod (N s t) → Fin 3) : Prop :=
  (∀ j : Fin s, d (slot s t (.inl j)) = 0) ∧ (∀ j : Fin 2, d (slot s t (.inr (.inl j))) ≠ 0)

private theorem normalized_slots (s t : ℕ) (d : ZMod (N s t) → Fin 3) :
    Normalized (s+1) d ↔ lossSum d (N s t) = N s t ∧ Allowed s t d := by
  constructor
  · rintro ⟨ht,hz,hb,he⟩
    refine ⟨ht,(fun j => hz j.val (by omega)),?_⟩
    intro j; fin_cases j
    · simpa [slot,coordinate] using hb
    · simpa [slot,coordinate,N] using he
  · rintro ⟨ht,hl,hr⟩
    refine ⟨ht,(fun j hj => hl ⟨j,by omega⟩),?_,?_⟩
    · simpa [slot,coordinate] using hr 0
    · simpa [slot,coordinate,N] using hr 1

private theorem code_le {t : ℕ} (w : Code t) (j : Free t) : (w j).val ≤ 2 := by
  have h := (w j).isLt
  rcases j with j|j
  · change _ < 2 at h; omega
  · change _ < 3 at h; omega

def encode (s t : ℕ) (w : Code t) (x : ZMod (N s t)) : Fin 3 :=
  match (slot s t).symm x with
  | .inl _ => 0
  | .inr j => ⟨2 - (w j).val,by omega⟩

private theorem encode_allowed (s t : ℕ) (w : Code t) : Allowed s t (encode s t w) := by
  constructor
  · intro j; simp [encode]
  · intro j; simp [encode,Fin.ext_iff]
    have h := (w (Sum.inl j)).isLt
    change _ < 2 at h
    omega

def decode (s t : ℕ) (d : ZMod (N s t) → Fin 3) (hd : Allowed s t d) (j : Free t) :
    Fin (CycleRetractions.choices t j) :=
  ⟨2 - (d (slot s t (.inr j))).val, by
    rcases j with j|j
    · have h := finval_pos (hd.2 j)
      change _ < 2; omega
    · change _ < 3; omega⟩

private theorem encode_decode (s t : ℕ) (d : ZMod (N s t) → Fin 3) (hd : Allowed s t d) :
    encode s t (decode s t d hd) = d := by
  funext x; obtain ⟨u,rfl⟩ := (slot s t).surjective x
  cases u with
  | inl j => simpa [encode] using (hd.1 j).symm
  | inr j =>
    apply Fin.ext
    have := (d (slot s t (.inr j))).isLt
    simp [encode,decode]; omega

private theorem decode_encode (s t : ℕ) (w : Code t) :
    decode s t (encode s t w) (encode_allowed s t w) = w := by
  funext j; apply Fin.ext
  have := code_le w j
  simp [decode,encode]; omega

private theorem weight_sum (s t : ℕ) (w : Code t) :
    lossSum (encode s t w) (N s t) + ∑ j, (w j).val = 2*(t+2) := by
  rw [fullSum,← (slot s t).sum_comp (fun j => (encode s t w j).val),
    Fintype.sum_sum_type]
  simp only [encode,Equiv.symm_apply_apply,Fin.val_zero,Finset.sum_const_zero,zero_add]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _j : Free t, 2 := by
      apply Finset.sum_congr rfl; intro j _
      exact Nat.sub_add_cancel (code_le w j)
    _ = 2*(t+2) := by simp [Free]; ring

private def mapsNormalized {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k < n) :
    {f : Map n // fixedSet f = arc n k} ≃ {d : ZMod n → Fin 3 // Normalized k d} where
  toFun f := ⟨digit f.val,((normalized_iff_arc hn hk hkn _).mp f.property).2⟩
  invFun v := by
    let d := v.val
    have cl : n ∣ lossSum d n := by rw [v.property.1]
    let f : Map n := (formEquiv hn).symm (0,⟨d,cl⟩)
    have eq := (formEquiv hn).apply_symm_apply (0,⟨d,cl⟩)
    have hf0 : f.val 0 = 0 := congrArg Prod.fst eq
    have hd : digit f = d := congrArg (fun v => v.2.val) eq
    exact ⟨f,(normalized_iff_arc hn hk hkn f).mpr ⟨hf0,hd ▸ v.property⟩⟩
  left_inv f := by
    apply Subtype.ext; apply (formEquiv hn).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact ((normalized_iff_arc hn hk hkn _).mp f.property).1.symm
    · rfl
  right_inv v := by
    apply Subtype.ext
    have cl : n ∣ lossSum v.val n := by rw [v.property.1]
    exact congrArg (fun p => p.2.val) ((formEquiv hn).apply_symm_apply (0,⟨v.val,cl⟩))

private def normalizedCodes (s t : ℕ) :
    {d : ZMod (N s t) → Fin 3 // Normalized (s+1) d} ≃
      {w : Code t // (∑ j, (w j).val) + s = t+2} where
  toFun v := by
    have ht := ((normalized_slots s t _).mp v.property).1
    have ha := ((normalized_slots s t _).mp v.property).2
    refine ⟨decode s t v.val ha,?_⟩
    have h := weight_sum s t (decode s t v.val ha)
    rw [encode_decode,ht] at h; unfold N at h; omega
  invFun w := by
    refine ⟨encode s t w.val,(normalized_slots s t _).mpr ⟨?_,encode_allowed _ _ _⟩⟩
    have h := weight_sum s t w.val
    have hw := w.property
    change lossSum (encode s t w.val) (N s t) = s+t+2; omega
  left_inv v := Subtype.ext (encode_decode s t v.val ((normalized_slots s t _).mp v.property).2)
  right_inv w := Subtype.ext (decode_encode _ _ _)

/-- Exact coefficient for genuine maps whose fixed set is a prescribed arc. -/
theorem prescribed_arc_count (s t : ℕ) (hs : 1 ≤ s) (h : s ≤ t+2) :
    Nat.card {f : Map (N s t) // fixedSet f = arc (N s t) (s+1)} =
    (((1+Polynomial.X)^2*(1+Polynomial.X+Polynomial.X^2)^t : Polynomial ℕ).coeff (t+2-s)) := by
  rw [Nat.card_congr (mapsNormalized (show 3 ≤ N s t by unfold N; omega) (by omega)
    (show s+1 < N s t by unfold N; omega)),Nat.card_congr (normalizedCodes s t),
    ← CycleRetractions.step_coefficient]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro w
  change (∑ j, (w j).val) + s = t+2 ↔ (∑ j, (w j).val) = t+2-s
  omega


def rotate {n : ℕ} (a : ZMod n) (f : Map n) : Map n :=
  ⟨fun x => f.val (x+a)-a,(continuous_iff_steps _).mpr (by
    intro x; refine ⟨digit f (x+a),?_⟩
    rw [show x+1+a=x+a+1 by abel,digit_spec]; abel)⟩

@[simp] theorem rotate_rotate {n : ℕ} (a b : ZMod n) (f : Map n) :
    rotate a (rotate b f) = rotate (a+b) f := by
  apply Subtype.ext; funext x; simp [rotate,add_assoc]; abel

@[simp] theorem rotate_zero {n : ℕ} (f : Map n) : rotate 0 f = f := by
  apply Subtype.ext; funext x; simp [rotate]

private theorem rotated_fixed {n : ℕ} [NeZero n] (a : ZMod n) (f : Map n) (x : ZMod n) :
    x ∈ fixedSet (rotate a f) ↔ x+a ∈ fixedSet f := by
  simp [fixedSet,rotate,sub_eq_iff_eq_add]

private def fixedShift {n : ℕ} [NeZero n] (a : ZMod n) (f : Map n) :
    (fixedSet (rotate a f) : Type) ≃ (fixedSet f : Type) where
  toFun x := ⟨x.val+a,(rotated_fixed a f _).mp x.property⟩
  invFun x := ⟨x.val-a,(rotated_fixed a f _).mpr (by simp)⟩
  left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (sub_add_cancel _ _)

private theorem shift_card {n : ℕ} [NeZero n] (a : ZMod n) (f : Map n) :
    (fixedSet (rotate a f)).card = (fixedSet f).card := by
  simpa using Fintype.card_congr (fixedShift a f)

theorem arc_card {n k : ℕ} [NeZero n] (hk : k ≤ n) : (arc n k).card = k := by
  let e : (arc n k : Type) ≃ Fin k := {
    toFun := fun x => ⟨x.val.val,(Finset.mem_filter.mp x.property).2⟩
    invFun := fun j => ⟨(j.val : ZMod n),by simp [arc,ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hk)]⟩
    left_inv := fun _ => Subtype.ext (ZMod.natCast_zmod_val _)
    right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hk)) }
  simpa using Fintype.card_congr e

private theorem neutral_degree {n k : ℕ} [NeZero n] (f : Map n) (h0 : f.val 0 = 0)
    (hc : (fixedSet f).card = k) (hk : 3 ≤ k) (hkn : k < n) :
    lossSum (digit f) n = n := by
  let d := digit f
  have membership (x : ZMod n) : x ∈ fixedSet f ↔ n ∣ lossSum d x.val := by
    rw [fixed_is_level,h0]; simp [level,d,ZMod.natCast_eq_zero_iff]
  change lossSum d n = n
  apply only_multiple
  · by_contra e
    have hz : lossSum d n = 0 := by omega
    have hf : fixedSet f = Finset.univ := by
      ext x; simp only [Finset.mem_univ,iff_true]
      rw [membership]
      have h := prefix_mono d (Nat.le_of_lt x.val_lt)
      have : lossSum d x.val = 0 := by omega
      simp [this]
    rw [hf,Finset.card_univ,ZMod.card] at hc; omega
  · by_contra hh
    have mx : lossSum d n = 2*n := le_antisymm (loss_bounds d n) (by simpa [d] using hh)
    have all (x : ZMod n) : (d x).val = 2 := by
      by_contra h
      have hsum : (∑ j ∈ Finset.range n, (d j).val) < ∑ _j ∈ Finset.range n, 2 := by
        apply Finset.sum_lt_sum
        · intro i _; have := (d (i : ZMod n)).isLt; omega
        · refine ⟨x.val,Finset.mem_range.mpr x.val_lt,?_⟩
          rw [ZMod.natCast_zmod_val]; have := (d x).isLt; omega
      simpa [lossSum,Finset.sum_const,Nat.mul_comm] using hsum.not_ge (by simpa [lossSum,Nat.mul_comm] using mx.ge)
    have sub : fixedSet f ⊆ {0,((n/2 : ℕ) : ZMod n)} := by
      intro x hx
      have h := (membership x).mp hx
      simp [lossSum,all,Nat.mul_comm] at h
      have xv := x.val_lt
      by_cases hz : x.val = 0
      · have : x = 0 := by rw [← ZMod.natCast_zmod_val x,hz]; simp
        simp [this]
      · have eq : 2*x.val=n := only_multiple (by omega) (by omega) (by simpa [Nat.mul_comm] using h)
        have eq' : x.val = n/2 := by omega
        have : x = ((n/2 : ℕ) : ZMod n) := by conv_lhs => rw [← ZMod.natCast_zmod_val x,eq']
        simp [this]
    have hcard := Finset.card_le_card sub
    have up := Finset.card_insert_le (0 : ZMod n) {((n/2 : ℕ) : ZMod n)}
    simp only [Finset.card_singleton] at up
    omega
  · exact closes f

private theorem crossing_index {n l r : ℕ} [NeZero n] (hlr : l ≤ r) (hr : r < n)
    (x : ZMod n) :
    ((x+((r+1 : ℕ) : ZMod n)).val < l ∨ r < (x+((r+1 : ℕ) : ZMod n)).val) ↔
      x.val < n-(r+1-l) := by
  have hx := x.val_lt
  have h : x+((r+1 : ℕ) : ZMod n) = ((x.val+(r+1) : ℕ) : ZMod n) := by simp
  rw [h,ZMod.val_natCast]
  by_cases e : x.val+(r+1) < n
  · rw [Nat.mod_eq_of_lt e]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

theorem rooted_arc {n k : ℕ} [NeZero n] (f : Map n) (h0 : f.val 0 = 0)
    (hc : (fixedSet f).card = k) (hkn : k < n) (hd : lossSum (digit f) n = n) :
    ∃ a : ZMod n, fixedSet (rotate a f) = arc n k := by
  let d := digit f
  let holes := (Finset.range n).filter fun j : ℕ => (j : ZMod n) ∉ fixedSet f
  have ne : holes.Nonempty := by
    by_contra hh
    have hfull : fixedSet f = Finset.univ := by
      ext x; simp only [Finset.mem_univ,iff_true]; by_contra hx
      exact hh ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt,by simpa using hx⟩⟩
    rw [hfull,Finset.card_univ,ZMod.card] at hc; omega
  let l := holes.min' ne
  let r := holes.max' ne
  have hl : l ∈ holes := holes.min'_mem ne
  have hr : r ∈ holes := holes.max'_mem ne
  have hlr : l ≤ r := holes.min'_le r hr
  have H (j : ℕ) : j ∈ holes ↔ j<n ∧ (j : ZMod n) ∉ fixedSet f := by simp [holes]
  have hln := ((H _).mp hl).1
  have hrn := ((H _).mp hr).1
  have crit (x : ZMod n) : x ∈ fixedSet f ↔ lossSum d x.val = 0 ∨ lossSum d x.val = n := by
    rw [fixed_is_level,h0]
    simp only [level,Finset.mem_filter,Finset.mem_univ,true_and,ZMod.natCast_eq_zero_iff]
    exact CycleRetractions.fixed_loss _ (prefix_mono d) hd (Nat.le_of_lt x.val_lt)
  have no (x : ZMod n) : x ∈ fixedSet f ↔ x.val < l ∨ r < x.val := by
    constructor
    · intro hx; by_contra hh
      have hl' := ((H _).mp hl).2
      have hr' := ((H _).mp hr).2
      rw [crit,ZMod.val_natCast_of_lt hln] at hl'
      rw [crit,ZMod.val_natCast_of_lt hrn] at hr'
      have hi := x.val_lt
      have hlo := prefix_mono d (show l ≤ x.val by omega)
      have hhi := prefix_mono d (show x.val ≤ r by omega)
      have hbd := prefix_mono d hrn.le
      rcases (crit x).mp hx with h|h <;> change lossSum d n = n at hd <;> omega
    · intro hx; by_contra hh
      have hx' : x.val ∈ holes := (H _).mpr ⟨x.val_lt,by simpa using hh⟩
      have := holes.min'_le x.val hx'
      have := holes.le_max' x.val hx'
      omega
  let a := ((r+1 : ℕ) : ZMod n)
  have hArc : fixedSet (rotate a f) = arc n (n-(r+1-l)) := by
    ext x; rw [rotated_fixed,no,crossing_index hlr hrn]
    simp [arc]
  have hsize := congrArg Finset.card hArc
  rw [shift_card,hc,arc_card (by omega)] at hsize
  exact ⟨a,hsize ▸ hArc⟩


private theorem stabilizer {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k < n)
    (f : Map n) (hf : fixedSet f = arc n k) (a : ZMod n)
    (ha : fixedSet (rotate a f) = arc n k) : a = 0 := by
  have shift (x : ZMod n) : x.val < k ↔ (x+a).val < k := by
    have e := rotated_fixed a f x
    rw [ha,hf] at e
    simpa [arc] using e
  have ha0 : a.val < k := by simpa using (shift 0).mp (by simpa using hk)
  by_contra hn
  have hap : 0 < a.val := by
    by_contra h
    have hh : a.val = 0 := by omega
    apply hn
    rw [← ZMod.natCast_zmod_val a,hh]; simp
  let pred := ((n-1 : ℕ) : ZMod n)
  have he : pred+1 = 0 := by
    change ((n-1 : ℕ) : ZMod n)+1=0
    rw [← Nat.cast_succ,show (n-1).succ=n by omega,ZMod.natCast_self]
  have add : pred+a = ((a.val-1 : ℕ) : ZMod n) := by
    have e : ((a.val-1 : ℕ) : ZMod n)+1 = a := by
      rw [← Nat.cast_succ,show (a.val-1).succ=a.val by omega,ZMod.natCast_zmod_val]
    linear_combination he-e
  have good : (pred+a).val < k := by
    rw [add,ZMod.val_natCast_of_lt (by omega : a.val-1<n)]; omega
  have bad := (shift pred).mpr good
  dsimp [pred] at bad
  rw [ZMod.val_natCast_of_lt (by omega : n-1<n)] at bad; omega

theorem unique_arc {n k : ℕ} [NeZero n] (hk : 3 ≤ k) (hkn : k < n) (f : Map n)
    (hf : (fixedSet f).card = k) : ∃! a : ZMod n, fixedSet (rotate a f) = arc n k := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<(fixedSet f).card by omega)
  let g := rotate u f
  have h0 : g.val 0 = 0 := by
    have h : f.val u = u := (Finset.mem_filter.mp hu).2
    simp [g,rotate,h]
  obtain ⟨b,hb⟩ := rooted_arc g h0 ((shift_card u f).trans hf) hkn
    (neutral_degree g h0 ((shift_card u f).trans hf) hk hkn)
  change fixedSet (rotate b (rotate u f)) = _ at hb
  rw [rotate_rotate] at hb
  refine ⟨b+u,hb,?_⟩
  intro a ha
  have id := stabilizer (by omega) hkn (rotate (b+u) f) hb (a-(b+u)) (by simpa using ha)
  exact sub_eq_zero.mp id

def allMapsEquiv {n k : ℕ} [NeZero n] (hk : 3 ≤ k) (hkn : k < n) :
    {f : Map n // (fixedSet f).card = k} ≃ ZMod n × {g : Map n // fixedSet g = arc n k} where
  toFun f :=
    let h := unique_arc hk hkn f.val f.property
    (h.exists.choose,⟨rotate h.exists.choose f.val,h.exists.choose_spec⟩)
  invFun v := ⟨rotate (-v.1) v.2.val,by rw [shift_card,v.2.property,arc_card hkn.le]⟩
  left_inv f := by apply Subtype.ext; simp
  right_inv v := by
    let f := rotate (-v.1) v.2.val
    have hf : (fixedSet f).card=k := by rw [shift_card,v.2.property,arc_card hkn.le]
    let h := unique_arc hk hkn f hf
    have hv : fixedSet (rotate v.1 f) = arc n k := by simpa [f] using v.2.property
    have eq := h.unique h.exists.choose_spec hv
    apply Prod.ext
    · exact eq
    · apply Subtype.ext
      change rotate h.exists.choose f = v.2.val
      rw [eq]; simp [f]

/-- Every choice of the beginning of a proper fixed arc contributes exactly
the coefficient computed for the normalized arc. -/
theorem labelled_cycle_count (s t : ℕ) (hs : 2 ≤ s) (h : s ≤ t+2) :
    Nat.card {f : Map (N s t) // (fixedSet f).card = s+1} =
    N s t * (((1+Polynomial.X)^2*(1+Polynomial.X+Polynomial.X^2)^t : Polynomial ℕ).coeff (t+2-s)) := by
  rw [Nat.card_congr (allMapsEquiv (show 3≤s+1 by omega) (show s+1<N s t by unfold N; omega)),
    Nat.card_prod,prescribed_arc_count s t (by omega) h,Nat.card_eq_fintype_card,ZMod.card]

theorem labelled_cycle_zero (s t : ℕ) (hs : 2 ≤ s) (h : t+2 < s) :
    Nat.card {f : Map (N s t) // (fixedSet f).card = s+1} = 0 := by
  rw [Nat.card_congr (allMapsEquiv (show 3≤s+1 by omega) (show s+1<N s t by unfold N; omega)),
    Nat.card_prod,Nat.card_congr (mapsNormalized (show 3≤N s t by unfold N; omega) (by omega)
    (show s+1<N s t by unfold N; omega)),Nat.card_congr (normalizedCodes s t)]
  letI : IsEmpty {w : Code t // (∑ j, (w j).val)+s=t+2} := ⟨fun w => by have := w.property; omega⟩
  have hz : Nat.card {w : Code t // (∑ j, (w j).val)+s=t+2} = 0 := Nat.card_of_isEmpty
  rw [hz,mul_zero]



/-- Maps of Mathlib's standard labelled cycle with exactly k fixed vertices. -/
abbrev Exactly (n k : ℕ) :=
  {f : {g : Fin n → Fin n // ContinuousMap (SimpleGraph.cycleGraph n) g} //
    (Finset.univ.filter fun i => f.val i = i).card = k}

/-- Closed count for actual cycle maps, including the zero coefficient when
the required exponent is negative. -/
theorem cycle_count (n k : ℕ) (hk : 3 ≤ k) (hkn : k < n) :
    Nat.card (Exactly n k) = if 2*k ≤ n+2 then n *
      (((1+Polynomial.X)^2*(1+Polynomial.X+Polynomial.X^2)^(n-k-1) : Polynomial ℕ).coeff
        (n+2-2*k)) else 0 := by
  obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, n=N s t := ⟨n-(s+1)-1,by unfold N; omega⟩
  change Nat.card {f : Map (N s t) // (fixedSet f).card = s+1} = _
  by_cases h : s ≤ t+2
  · rw [if_pos (show 2*(s+1) ≤ N s t+2 by unfold N; omega),
      show N s t-(s+1)-1=t by unfold N; omega,
      show N s t+2-2*(s+1)=t+2-s by unfold N; omega]
    exact labelled_cycle_count s t (by omega) h
  · rw [if_neg (show ¬2*(s+1) ≤ N s t+2 by unfold N; omega)]
    exact labelled_cycle_zero s t (by omega) (by omega)

end
end MOResearchNotes.CycleMapCounts
