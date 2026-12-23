import ShortGroups.Span

/-!
A circuit for the defining ideal. Split the bit factors into consecutive
blocks in the order of the original product. Distributivity then gives the
exact polynomial for each sign in the free noncommutative algebra, before
any relations have been imposed. This avoids changing the ideal when a
short circuit takes the place of the expanded phase sum.
-/

noncomputable section

namespace ShortGroups.Span.Presentation

open Selector Phases Transfer

variable {R : Type} [Ring R] {S T U : Set R} {n m k : ℕ}

private theorem keep (h : Built S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | add _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | budget _ _ ih => exact ih

private theorem restart {B : Set R} (h : Built S m U) (t : Built B n T) (ht : B ⊆ U) :
    ∃ V, Built S (m+n) V ∧ U ⊆ V ∧ T ⊆ V := by
  induction t with
  | start => exact ⟨_, h, Set.Subset.rfl, ht⟩
  | add _ hx hy ih =>
    obtain ⟨V,hv,hu,htv⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨_, hv.add (htv hx) (htv hy), hu.trans (Set.subset_insert _ _),
      Set.insert_subset_insert htv⟩
  | mul _ hx hy ih =>
    obtain ⟨V,hv,hu,htv⟩ := ih
    rw [← Nat.add_assoc]
    exact ⟨_, hv.mul (htv hx) (htv hy), hu.trans (Set.subset_insert _ _),
      Set.insert_subset_insert htv⟩
  | budget _ hn ih =>
    obtain ⟨V,hv,hu,htv⟩ := ih
    exact ⟨_, hv.budget (Nat.add_le_add_left hn _), hu, htv⟩

private def Wire (S : Set R) (n : ℕ) (x : R) := ∃ U, Built S n U ∧ x ∈ U

namespace Wire

variable {x y : R}

private theorem input (h : x ∈ S) : Wire S 0 x := ⟨S, .start, h⟩

private theorem extend (hx : Wire S n x) (le : n ≤ m) : Wire S m x := by
  obtain ⟨U,hu,h⟩ := hx
  exact ⟨_, hu.budget le, h⟩

private theorem add (hx : Wire S n x) (hy : Wire S m y) : Wire S (n+m+1) (x+y) := by
  obtain ⟨U,hu,hx⟩ := hx
  obtain ⟨V,hv,hy⟩ := hy
  obtain ⟨W,hw,hw₁,hw₂⟩ := restart hu hv (keep hu)
  exact ⟨_, hw.add (hw₁ hx) (hw₂ hy), Set.mem_insert _ _⟩

private theorem mul (hx : Wire S n x) (hy : Wire S m y) : Wire S (n+m+1) (x*y) := by
  obtain ⟨U,hu,hx⟩ := hx
  obtain ⟨V,hv,hy⟩ := hy
  obtain ⟨W,hw,hw₁,hw₂⟩ := restart hu hv (keep hu)
  exact ⟨_, hw.mul (hw₁ hx) (hw₂ hy), Set.mem_insert _ _⟩

private theorem collect {ι : Type} [Fintype ι] (f : ι → R)
    (h : ∀ i, Wire S n (f i)) :
    ∃ U, Built S (Fintype.card ι * n) U ∧ ∀ i, f i ∈ U := by
  classical
  suffices hh : ∀ s : Finset ι, ∃ U, Built S (s.card * n) U ∧ ∀ i ∈ s, f i ∈ U by
    simpa using hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by rw [Finset.card_empty,Nat.zero_mul]; exact .start, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨U,hu,hf⟩ := ih
    obtain ⟨V,hv,hv'⟩ := h i
    obtain ⟨W,hw,huw,hvw⟩ := restart hu hv (keep hu)
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨W, hw, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hvw hv'
    · exact huw (hf _ hj)

end Wire

/-- Splitting a product in order. The column has the last b factors, so
the equality does not assume commutativity. -/
private theorem split_atom {a b : ℕ} (width : a+b=k)
    (x : Fin k → Bool → R) (h : ∀ i v, x i v ∈ S) :
    ∃ (e : Bits a × Bits b ≃ Bits k) (p : Fin a → Bool → R) (q : Fin b → Bool → R),
      (∀ i v, p i v ∈ S) ∧ (∀ i v, q i v ∈ S) ∧
      ∀ u v, atom x (e (u,v)) = atom p u * atom q v := by
  induction a generalizing k with
  | zero =>
    rw [Nat.zero_add] at width
    subst k
    let e : Bits 0 × Bits b ≃ Bits b :=
      ⟨Prod.snd, fun v => (Fin.elim0,v),
        fun u => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
    exact ⟨e, Fin.elim0, x, fun i => Fin.elim0 i, h, fun u v => (one_mul (atom x v)).symm⟩
  | succ a ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨e,p,q,hp,hq,eq⟩ := ih (k := k) (by omega) (Fin.tail x)
        (fun i => h i.succ)
      let d : Bits (a+1) × Bits b ≃ Bits (k+1) :=
        ((Fin.consEquiv (n := a) (fun _ => Bool)).symm.prodCongr (Equiv.refl (Bits b))).trans
          ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl Bool).prodCongr e).trans
            (Fin.consEquiv (n := k) (fun _ => Bool))))
      refine ⟨d, Fin.cons (x 0) p, q, ?_, hq, ?_⟩
      · intro i v
        cases i using Fin.cases with
        | zero => exact h 0 v
        | succ i => exact hp i v
      intro u v
      change atom x (Fin.cons (u 0) (e (Fin.tail u,v))) = _
      rw [atom, Fin.cons_zero, Fin.tail_cons, eq, atom, Fin.cons_zero, Fin.tail_cons,
        mul_assoc]

/-- Every subset of full atoms can be selected in the same gate budget. -/
private theorem select {a b : ℕ} (width : a+b=k)
    (x : Fin k → Bool → R) (h : ∀ i v, x i v ∈ S)
    (hz : 0 ∈ S) (ho : 1 ∈ S) (test : ZMod (2^k) → Prop) [DecidablePred test] :
    Wire S (budget a b) (∑ s, if test s then atom x (digits s) else 0) := by
  classical
  obtain ⟨e,p,q,hp,hq,he⟩ := split_atom width x h
  let d := e.trans (Equiv.ofBijective _ (digits_bijective k)).symm
  let rows (i : Bits a) := Finset.univ.filter (fun j : Bits b => test (d (i,j)))
  obtain ⟨V,hv,hw⟩ := build_lookup p q rows hz ho hp hq
  refine ⟨V, hv, ?_⟩
  have hd (i : Bits a) (j : Bits b) : digits (d (i,j)) = e (i,j) :=
    (Equiv.ofBijective _ (digits_bijective k)).apply_symm_apply _
  rw [← d.sum_comp (fun s => if test s then atom x (digits s) else 0), Fintype.sum_prod_type]
  suffices hh : lookup p q rows = ∑ i, ∑ j, if test (d (i,j))
      then atom x (digits (d (i,j))) else 0 by rwa [← hh]
  simp only [lookup, rows, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, hd, he]

section

variable {A : Type} {S : Set (Free A k)} (hz : 0 ∈ S) (ho : 1 ∈ S)
  (inputs : ∀ i : A ⊕ Fin k, FreeAlgebra.ι (ZMod 2) i ∈ S)

private theorem Wire.sub {x y : Free A k} (hx : Wire S n x) (hy : Wire S m y) :
    Wire S (n+m+1) (x-y) := by
  have two : (2 : Free A k) = 0 := by
    have hh := congrArg (algebraMap (ZMod 2) (Free A k)) (CharTwo.two_eq_zero (R := ZMod 2))
    rwa [map_ofNat, map_zero] at hh
  have neg : -y = y := by rw [neg_eq_iff_add_eq_zero, ← two_mul, two, zero_mul]
  rw [sub_eq_add_neg, neg]
  exact hx.add hy

include inputs in
private theorem letter (c : A) : Wire S 0 (letterVar k c) := Wire.input (inputs (.inl c))

include inputs in
private theorem bit (i : ℕ) (hi : i < k) : Wire S 0 (bitVar A k i) := by
  rw [bitVar, dif_pos hi]
  exact Wire.input (inputs (.inr ⟨i,hi⟩))

include inputs ho in
private theorem carry_wire (i : ℕ) (hi : i ≤ k) :
    Wire S i (Phases.lower (bitVar A k) i) := by
  induction i with
  | zero => simpa [Phases.lower] using Wire.input ho
  | succ i ih =>
    rw [show Phases.lower (bitVar A k) (i+1) = Phases.lower (bitVar A k) i * bitVar A k i by
      simp [Phases.lower, List.range_succ]]
    exact (ih (by omega)).mul (bit inputs i hi)

include inputs hz ho in
private theorem select_mask (ok : ZMod (2^k) → A → Prop) (c : A) :
    Wire S (k + budget (k-low k) (low k)) (mask (bitVar A k) ok c) := by
  classical
  obtain ⟨V,hv,hv'⟩ := Wire.collect (n := 1) (S := S)
    (fun i : Fin k => 1 + bitVar A k i.val)
    (fun i => (Wire.input ho).add (bit inputs i i.isLt))
  rw [Fintype.card_fin, Nat.mul_one] at hv
  have hchoice (i : Fin k) (v : Bool) : choice (bitVar A k i.val) v ∈ V := by
    cases v
    · exact hv' i
    · apply keep hv
      change bitVar A k i.val ∈ S
      rw [bitVar, dif_pos i.isLt]
      exact inputs (.inr i)
  have hl : low k ≤ k := (Nat.log_le_self 2 (k / 2)).trans (Nat.div_le_self _ _)
  obtain ⟨W,hw,hw'⟩ := select (Nat.sub_add_cancel hl)
    (fun i : Fin k => choice (bitVar A k i.val)) hchoice (keep hv hz) (keep hv ho)
    (fun s => ok s c)
  obtain ⟨U,hu,_,hwu⟩ := restart hv hw Set.Subset.rfl
  exact ⟨_,hu,hwu hw'⟩

private abbrev Short (A : Type) := A ⊕ (A × A)

private def word (k : ℕ) : Short A → Free A k
  | .inl c => letterVar k c
  | .inr (c,d) => letterVar k c * letterVar k d

private theorem word_cases {u : List A} (h₁ : 1 ≤ u.length) (h₂ : u.length ≤ 2) :
    ∃ i : Short A, word k i = (u.map (letterVar k)).prod := by
  match u with
  | [] => simp at h₁
  | [c] => exact ⟨.inl c, by simp [word]⟩
  | [c,d] => exact ⟨.inr (c,d), by simp [word]⟩
  | _::_::_::_ => simp at h₂

include inputs in
private theorem word_wire (i : Short A) : Wire S 1 (word k i) := by
  rcases i with c | ⟨c,d⟩
  · exact (letter inputs c).extend (by decide)
  · exact (letter inputs c).mul (letter inputs d)

/-- Candidates for all equations other than the lookup equations. -/
private abbrev Plain (A : Type) (k : ℕ) :=
  (Short A × Short A) ⊕ Short A ⊕ Fin k ⊕ (Fin k × Fin k) ⊕ (A × Fin k)

private def plain : Plain A k → Free A k
  | .inl (u,v) => word k u - word k v
  | .inr (.inl u) => word k u - 0
  | .inr (.inr (.inl i)) => bitVar A k i.val * bitVar A k i.val - bitVar A k i.val
  | .inr (.inr (.inr (.inl (i,j)))) =>
    bitVar A k i.val * bitVar A k j.val - bitVar A k j.val * bitVar A k i.val
  | .inr (.inr (.inr (.inr (c,i)))) =>
    letterVar k c * bitVar A k i.val -
      (bitVar A k i.val + Phases.lower (bitVar A k) i.val) * letterVar k c

private def signed (ok : ZMod (2^k) → A → Prop) (c : A) : Free A k :=
  mask (bitVar A k) ok c * letterVar k c - letterVar k c

include inputs ho in
private theorem plain_wire (i : Plain A k) : Wire S (k+4) (plain i) := by
  rcases i with ⟨u,v⟩ | u | i | ⟨i,j⟩ | ⟨c,i⟩
  · exact ((word_wire inputs u).sub (word_wire inputs v)).extend (by omega)
  · rw [plain, sub_zero]
    exact (word_wire inputs u).extend (by omega)
  · have x := bit inputs i.val i.isLt
    exact ((x.mul x).sub x).extend (by omega)
  · have x := bit inputs i.val i.isLt
    have y := bit inputs j.val j.isLt
    exact ((x.mul y).sub (y.mul x)).extend (by omega)
  · have x := bit inputs i.val i.isLt
    have y := letter inputs c
    have z := carry_wire ho inputs i.val i.isLt.le
    exact ((y.mul x).sub ((x.add z).mul y)).extend (by omega)

include inputs hz ho in
private theorem signed_wire (ok : ZMod (2^k) → A → Prop) (c : A) :
    Wire S (k + budget (k-low k) (low k) + 2) (signed ok c) :=
  let v := letter inputs c
  ((select_mask hz ho inputs ok c).mul v).sub v

private theorem covered (T : Table A) (ok : ZMod (2^k) → A → Prop) :
    relations T ok ⊆ Set.range plain ∪ Set.range (signed ok) := by
  rintro _ ⟨l,r,h,rfl⟩
  cases h with
  | replace e =>
    obtain ⟨h₁,h₂,_⟩ := T.size e
    obtain ⟨h₃,h₄,_⟩ := T.size (T.reverse e)
    obtain ⟨u,hu⟩ := word_cases (k := k) h₁ h₂
    obtain ⟨v,hv⟩ := word_cases (k := k) h₃ h₄
    exact Or.inl ⟨.inl (u,v),by rw [plain,hu,hv]⟩
  | zero e =>
    obtain ⟨u,hu⟩ := word_cases (k := k) (T.zero_size e).1 (T.zero_size e).2
    exact Or.inl ⟨.inr (.inl u),by rw [plain,hu]⟩
  | idem i hi => exact Or.inl ⟨.inr (.inr (.inl ⟨i,hi⟩)),rfl⟩
  | commute i j hi hj => exact Or.inl ⟨.inr (.inr (.inr (.inl (⟨i,hi⟩,⟨j,hj⟩)))),rfl⟩
  | increment c i hi => exact Or.inl ⟨.inr (.inr (.inr (.inr (c,⟨i,hi⟩)))),rfl⟩
  | sign c => exact Or.inr ⟨c,rfl⟩

/-- Count candidate outputs for the short words, bits and carries. -/
def ordinary (r k : ℕ) : ℕ :=
  let d := r + r*r
  d*d + d + k + k*k + r*k

def outputs (r k : ℕ) : ℕ := ordinary r k + r

def gates (r k : ℕ) : ℕ :=
  ordinary r k * (k+4) + r * (k + budget (k-low k) (low k) + 2)

private theorem count [Fintype A] : Fintype.card (Plain A k) = ordinary (Fintype.card A) k := by
  simp only [Plain, Short, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ordinary]
  omega

/-- A single finite circuit from the named letters, bits, zero and one.
The output set equals the actual relations, with repeated polynomials
counted only once. There is no change of ideal. -/
theorem compile [Fintype A] (T : Table A) (ok : ZMod (2^k) → A → Prop)
    (S : Set (Free A k)) (hz : 0 ∈ S) (ho : 1 ∈ S)
    (inputs : ∀ i : A ⊕ Fin k, FreeAlgebra.ι (ZMod 2) i ∈ S) :
    ∃ (U : Set (Free A k)) (s : Finset (Free A k)),
      Built S (gates (Fintype.card A) k) U ∧ (s : Set (Free A k)) = relations T ok ∧
      s.card ≤ outputs (Fintype.card A) k ∧ (s : Set (Free A k)) ⊆ U := by
  classical
  obtain ⟨V,hv,hv'⟩ := Wire.collect plain (plain_wire ho inputs)
  obtain ⟨W,hw,hw'⟩ := Wire.collect (signed ok) (signed_wire hz ho inputs ok)
  obtain ⟨U,hu,hvu,hwu⟩ := restart hv hw (keep hv)
  let pre := (Finset.univ.image (plain (A := A) (k := k))) ∪ Finset.univ.image (signed ok)
  let s := pre.filter (fun x => x ∈ relations T ok)
  have contain : (s : Set (Free A k)) = relations T ok := by
    ext x
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    rcases covered T ok h with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨U,s,by simpa only [gates, count] using hu,contain,?_,?_⟩
  · apply (Finset.card_filter_le _ _).trans
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    rw [Finset.card_univ, Finset.card_univ, count, outputs]
  · rw [contain]
    intro x h
    rcases covered T ok h with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact hvu (hv' i)
    · exact hwu (hw' i)

end

end ShortGroups.Span.Presentation
