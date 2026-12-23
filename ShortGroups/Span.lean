import ShortGroups.Transfer
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.FreeAlgebra
import ShortGroups.Paths
import Mathlib.Algebra.Ring.Subring.Basic

/-!
The binary increment and sign relations give the normal forms used in
`Assembly.lean`. Each element is a finite sum of terms consisting of a
starting phase followed by letters. Repeated terms cancel in characteristic
two. No linear independence of these terms is needed.
-/

noncomputable section

namespace ShortGroups.Span

open Phases

variable {A R : Type} [Ring R] [CharP R 2] {k : ℕ}
    {z : ℕ → R} {a : A → R}

/-- The letter generators and the first k bits generate the unital ring. -/
def Generates (k : ℕ) (z : ℕ → R) (a : A → R) : Prop :=
  Subring.closure (Set.range a ∪ Set.range (fun i : Fin k => z i.val)) = ⊤

/-- All the short carry relations, with one relation per letter and bit. -/
def Increments (k : ℕ) (z : ℕ → R) (a : A → R) : Prop :=
  ∀ c i, i < k → a c * z i = (z i + Phases.lower z i) * a c

/-- The diagonal of the phases allowed for the letter c. -/
def mask (z : ℕ → R) (ok : ZMod (2 ^ k) → A → Prop) (c : A) : R := by
  classical
  exact ∑ s, if ok s c then phase z s else 0

/-- The only sign relation needed for each letter. -/
def Allowed (z : ℕ → R) (a : A → R) (ok : ZMod (2 ^ k) → A → Prop) : Prop :=
  ∀ c, mask z ok c * a c = a c

variable (hz : Projections k z) (ha : Increments k z a)

include hz ha in
theorem move (s : ZMod (2^k)) (w : List A) :
    phase z s * (w.map a).prod = (w.map a).prod * phase z (s + (w.length : ZMod (2^k))) := by
  induction w generalizing s with
  | nil => simp
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, Phases.shift hz (ha c), mul_assoc,
      ih, ← mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm (w.length : ZMod (2^k)), add_assoc]

include hz ha in
/-- Multiplication concatenates paths when their endpoints coincide. -/
theorem term_mul (s t : ZMod (2^k)) (u v : List A) :
    term (phase z) a (s,u) * term (phase z) a (t,v) =
      if s + u.length = t then term (phase z) a (s,u ++ v) else 0 := by
  simp only [term, List.map_append, List.prod_append]
  rw [← mul_assoc, move hz ha s u, mul_assoc (u.map a).prod, orthogonal hz]
  split
  · rw [← move hz ha s u, mul_assoc]
  · rw [mul_zero, zero_mul]

private def Spanned (k : ℕ) (z : ℕ → R) (a : A → R) (r : R) : Prop :=
  ∃ s : Finset (ZMod (2^k) × List A), ∑ p ∈ s, term (phase z) a p = r

omit [CharP R 2] in
private theorem zero_span : Spanned k z a 0 :=
  ⟨∅, Finset.sum_empty⟩

omit [CharP R 2] in
private theorem singleton_span (p : ZMod (2^k) × List A) :
    Spanned k z a (term (phase z) a p) :=
  ⟨{p}, Finset.sum_singleton _ _⟩

private theorem add_span {r s : R} (hr : Spanned k z a r) (hs : Spanned k z a s) :
    Spanned k z a (r+s) := by
  classical
  obtain ⟨t,rfl⟩ := hr
  obtain ⟨u,rfl⟩ := hs
  refine ⟨(t ∪ u) \ (t ∩ u), ?_⟩
  have sub : t ∩ u ⊆ t ∪ u := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [Finset.sum_sdiff_eq_sub sub, sub_eq_add_neg, CharTwo.neg_eq,
    Finset.sum_union_inter]

private theorem sum_span {ι : Type} (s : Finset ι) (f : ι → R)
    (hf : ∀ i, Spanned k z a (f i)) : Spanned k z a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_span
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_span (hf i) ih

omit [CharP R 2] in
private theorem phase_span (s : ZMod (2^k)) : Spanned k z a (phase z s) := by
  simpa [term] using singleton_span (a := a) (z := z) (s, [])

private theorem one_span : Spanned k z a 1 := by
  rw [← sum_phases z k]
  exact sum_span _ _ phase_span

private theorem letter_span (c : A) : Spanned k z a (a c) := by
  rw [← one_mul (a c), ← sum_phases z k, Finset.sum_mul]
  exact sum_span _ _ fun s => by
    simpa [term] using singleton_span (a := a) (z := z) (s, [c])

include hz in
private theorem bit_span (i : Fin k) : Spanned k z a (z i.val) := by
  rw [← one_mul (z i.val), ← sum_phases z k, Finset.sum_mul]
  apply sum_span
  intro s
  change Spanned k z a (phase z s * choice (z i.val) true)
  rw [phase_choice hz]
  split
  · exact phase_span _
  · exact zero_span

include hz ha in
private theorem mul_span {r s : R} (hr : Spanned k z a r) (hs : Spanned k z a s) :
    Spanned k z a (r*s) := by
  obtain ⟨t,rfl⟩ := hr
  obtain ⟨u,rfl⟩ := hs
  rw [Finset.sum_mul]
  apply sum_span
  rintro ⟨i,w⟩
  rw [Finset.mul_sum]
  apply sum_span
  rintro ⟨j,v⟩
  rw [term_mul hz ha]
  split
  · exact singleton_span _
  · exact zero_span

include hz ha in
/-- The spanning premise of `ShortGroups.realize` follows from generation
and the bit relations. Neither the sign equations nor the word rules are
needed to obtain the span. -/
theorem spanning (hg : Generates k z a) (r : R) :
    ∃ s : Finset (ZMod (2^k) × List A), ∑ p ∈ s, term (phase z) a p = r := by
  have h : r ∈ Subring.closure (Set.range a ∪ Set.range (fun i : Fin k => z i.val)) := by
    rw [show Subring.closure _ = ⊤ from hg]
    exact Subring.mem_top r
  refine Subring.closure_induction (p := fun x _ => Spanned k z a x) ?_ zero_span
    one_span (fun _ _ _ _ => add_span) ?_ (fun _ _ _ _ => mul_span hz ha) h
  · rintro _ (⟨c,rfl⟩ | ⟨i,rfl⟩)
    · exact letter_span c
    · exact bit_span hz i
  · intro x _ hx
    rwa [CharTwo.neg_eq]

variable {ok : ZMod (2^k) → A → Prop} (hok : Allowed z a ok)

include hz in
theorem read_mask (s : ZMod (2^k)) (c : A) [Decidable (ok s c)] :
    phase z s * mask z ok c = if ok s c then phase z s else 0 := by
  classical
  rw [mask, Finset.mul_sum, Finset.sum_eq_single s]
  · by_cases h : ok s c <;> simp [h, orthogonal hz]
  · intro t _ ht
    split <;> simp [orthogonal hz, Ne.symm ht]
  · simp

include hz hok in
theorem forbidden {s : ZMod (2^k)} {c : A} (h : ¬ok s c) :
    phase z s * a c = 0 := by
  classical
  rw [← hok c, ← mul_assoc, read_mask hz, if_neg h, zero_mul]

include hz ha hok in
/-- If the letter at any position has the wrong sign, the entire term vanishes. -/
theorem incompatible_zero {s : ZMod (2^k)} {w : List A}
    (h : ¬Paths.compatible ok s w) : term (phase z) a (s,w) = 0 := by
  induction w generalizing s with
  | nil => exact (h trivial).elim
  | cons c w ih =>
    change phase z s * (List.map a (c::w)).prod = 0
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases hc : ok s c
    · have htail : ¬ Paths.compatible ok (s+1) w := fun hw => h ⟨hc,hw⟩
      have hh : phase z (s+1) * (w.map a).prod = 0 := ih htail
      rw [Phases.shift hz (ha c), mul_assoc, hh, mul_zero]
    · rw [forbidden hz hok hc, zero_mul]

end ShortGroups.Span

namespace ShortGroups.Span

open Transfer

variable {A : Type}

/-- Satisfaction of just the word equations. -/
structure Rules (T : Table A) {R : Type} [Ring R] (a : A → R) : Prop where
  replace : ∀ {u v}, T.replace u v → (u.map a).prod = (v.map a).prod
  zero : ∀ {u}, T.zero u → (u.map a).prod = 0

/-- A nonzero word in any realization survives every local derivation. -/
theorem Rules.survives {T : Table A} {R : Type} [Ring R] {a : A → R}
    (h : Rules T a) {w : List A} (hw : (w.map a).prod ≠ 0) : T.Survives w := by
  intro u e
  have he : (w.map a).prod = (u.map a).prod := by
    induction e with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨p,x,y,s,rfl,rfl,hxy⟩ := step
      exact ih.trans (by simp only [List.map_append, List.prod_append, h.replace hxy])
  rintro ⟨p,x,s,rfl,hx⟩
  apply hw
  rw [he]
  simp [h.zero hx]

namespace Words

variable (T : Table A)

/-- A test function is constant on replacement paths and vanishes on each
word with an exposed zero. Appending a letter preserves both requirements. -/
def tests : AddSubgroup (List A → ZMod 2) where
  carrier := {f | (∀ u v, T.Reach u v → f u = f v) ∧ (∀ u, T.Exposed u → f u = 0)}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun u v h => by simp [hf.1 u v h, hg.1 u v h],
      fun u h => by simp [hf.2 u h, hg.2 u h]⟩
  neg_mem' := by
    intro f hf
    exact ⟨fun u v h => by simp [hf.1 u v h], fun u h => by simp [hf.2 u h]⟩

/-- The survivor indicator is a test. It will separate every live word from zero. -/
def detector : tests T := by
  classical
  refine ⟨fun w => if T.Survives w then 1 else 0, ?_, ?_⟩
  · intro u v e
    have hh : T.Survives u ↔ T.Survives v :=
      ⟨fun h => h.follow e, fun h => h.follow (Table.reverse_path e)⟩
    simp only [hh]
  · intro u e
    exact if_neg (fun h => h.unexposed e)

abbrev B := AddMonoid.End (tests T)

instance char : CharP (B T) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero
  · intro h
    have hh := congrArg (fun x : B T => (x (detector T)).val []) h
    change (detector T).val [] = 0 at hh
    simp [detector, Table.empty] at hh
  · rw [show (2 : B T) = 1 + 1 from one_add_one_eq_two.symm]
    apply AddMonoidHom.ext
    intro f
    apply Subtype.ext
    funext w
    exact CharTwo.add_self_eq_zero _

/-- Right translation on tests makes the product of the operators read
letters from left to right. -/
def value (c : A) : B T where
  toFun f := ⟨fun u => f.val (u ++ [c]),
    fun _ _ h => f.property.1 _ _ (Table.path_append h .refl),
    fun _ h => f.property.2 _ (h.context [] [c])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem apply_word (w : List A) (f : tests T) (u : List A) :
    (((w.map (value T)).prod) f).val u = f.val (u ++ w) := by
  induction w generalizing u with
  | nil => simp
  | cons c w ih =>
    rw [List.map_cons, List.prod_cons]
    change (((w.map (value T)).prod) f).val (u ++ [c]) = _
    rw [ih, List.append_assoc]
    rfl

theorem rules : Rules T (value T) where
  replace {u v} h := by
    apply AddMonoidHom.ext
    intro f
    apply Subtype.ext
    funext p
    rw [apply_word, apply_word]
    exact f.property.1 _ _ (.single ⟨p,u,v,[],by simp,by simp,h⟩)
  zero {u} h := by
    apply AddMonoidHom.ext
    intro f
    apply Subtype.ext
    funext p
    rw [apply_word]
    exact f.property.2 _ ⟨p,u,[],by simp,h⟩

/-- No independence or basis theorem for a presented algebra is needed. -/
theorem nonzero_iff (w : List A) : (w.map (value T)).prod ≠ 0 ↔ T.Survives w := by
  refine ⟨(rules T).survives, ?_⟩
  intro hw h
  have hh := apply_word T w (detector T) []
  rw [h] at hh
  change (0 : ZMod 2) = _ at hh
  simp [detector, hw] at hh

end Words
end ShortGroups.Span

namespace ShortGroups.Span.Presentation

open Transfer Phases

variable {A R : Type} [Ring R] {k : ℕ}

abbrev Free (A : Type) (k : ℕ) := FreeAlgebra (ZMod 2) (A ⊕ Fin k)

def letterVar (k : ℕ) (c : A) : Free A k := FreeAlgebra.ι (ZMod 2) (Sum.inl c)

def bitVar (A : Type) (k : ℕ) (i : ℕ) : Free A k :=
  if hi : i < k then FreeAlgebra.ι (ZMod 2) (Sum.inr ⟨i,hi⟩) else 0

/-- The two sides of each defining relation before taking the quotient. -/
inductive Equation (T : Table A) (ok : ZMod (2^k) → A → Prop) :
    Free A k → Free A k → Prop
  | replace {u v} (h : T.replace u v) :
      Equation T ok (u.map (letterVar k)).prod (v.map (letterVar k)).prod
  | zero {u} (h : T.zero u) : Equation T ok (u.map (letterVar k)).prod 0
  | idem (i : ℕ) (hi : i < k) : Equation T ok (bitVar A k i * bitVar A k i) (bitVar A k i)
  | commute (i j : ℕ) (hi : i < k) (hj : j < k) :
      Equation T ok (bitVar A k i * bitVar A k j) (bitVar A k j * bitVar A k i)
  | increment (c : A) (i : ℕ) (hi : i < k) :
      Equation T ok (letterVar k c * bitVar A k i)
        ((bitVar A k i + Phases.lower (bitVar A k) i) * letterVar k c)
  | sign (c : A) : Equation T ok (mask (bitVar A k) ok c * letterVar k c) (letterVar k c)

variable (T : Table A) (ok : ZMod (2^k) → A → Prop)

def relations : Set (Free A k) :=
  {x | ∃ l r, Equation T ok l r ∧ x = l-r}

abbrev Q := (TwoSidedIdeal.span (relations T ok)).ringCon.Quotient

def π : Free A k →+* Q T ok := (TwoSidedIdeal.span (relations T ok)).ringCon.mk'

def letters (c : A) := π T ok (letterVar k c)
def bits (i : ℕ) := π T ok (bitVar A k i)

variable {T ok}

theorem equal {l r : Free A k} (h : Equation T ok l r) : π T ok l = π T ok r := by
  apply (RingCon.eq _).mpr
  exact ((TwoSidedIdeal.span (relations T ok)).rel_iff l r).mpr
    (TwoSidedIdeal.subset_span ⟨l,r,h,rfl⟩)

private theorem map_word {S : Type} [Ring S] (f : R →+* S) (x : A → R) (y : A → S)
    (h : ∀ c, f (x c) = y c) (w : List A) : f (w.map x).prod = (w.map y).prod := by
  simp only [map_list_prod, List.map_map, show f ∘ x = y from funext h]

private theorem map_low {S : Type} [Ring S] (f : R →+* S) (x : ℕ → R) (y : ℕ → S)
    (h : ∀ i < k, f (x i) = y i) {j : ℕ} (hj : j ≤ k) :
    f (Phases.lower x j) = Phases.lower y j := by
  rw [Phases.lower, Phases.lower, map_list_prod, List.map_map]
  apply congrArg List.prod
  exact List.map_congr_left fun i hi => h i ((List.mem_range.mp hi).trans_le hj)

private theorem map_atom {S : Type} [Ring S] (f : R →+* S)
    (x : Fin k → Bool → R) (y : Fin k → Bool → S)
    (h : ∀ i v, f (x i v) = y i v) (w : Selector.Bits k) :
    f (Selector.atom x w) = Selector.atom y w := by
  induction k with
  | zero => exact map_one f
  | succ k ih =>
    rw [Selector.atom, Selector.atom, map_mul, h,
      ih (Fin.tail x) (Fin.tail y) (fun i => h i.succ)]

private theorem map_phase {S : Type} [Ring S] (f : R →+* S)
    (x : ℕ → R) (y : ℕ → S) (h : ∀ i < k, f (x i) = y i) (s : ZMod (2^k)) :
    f (phase x s) = phase y s := by
  unfold phase
  apply map_atom
  intro i v
  cases v <;> simp [choice, h i i.isLt]

private theorem map_mask {S : Type} [Ring S] (f : R →+* S)
    (x : ℕ → R) (y : ℕ → S) (h : ∀ i < k, f (x i) = y i) (c : A) :
    f (mask x ok c) = mask y ok c := by
  classical
  rw [mask, mask, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · exact map_phase f x y h i
  · exact map_zero f

variable (T ok)

theorem rules : Rules T (letters T ok) where
  replace {u v} h := by
    have e := equal (Equation.replace (ok := ok) h)
    rwa [map_word _ _ (letters T ok) (fun _ => rfl),
      map_word _ _ (letters T ok) (fun _ => rfl)] at e
  zero {u} h := by
    have e := equal (Equation.zero (ok := ok) h)
    rwa [map_word _ _ (letters T ok) (fun _ => rfl), map_zero] at e

theorem projections : Projections k (bits T ok) where
  commute i hi j hj := by
    have e := equal (Equation.commute (T := T) (ok := ok) i j hi hj)
    rw [map_mul, map_mul] at e
    exact e
  idem i hi := by
    have e := equal (Equation.idem (T := T) (ok := ok) i hi)
    rw [map_mul] at e
    exact e

theorem increments : Increments k (bits T ok) (letters T ok) := by
  intro c i hi
  have e := equal (Equation.increment (T := T) (ok := ok) c i hi)
  rw [map_mul, map_mul, map_add, map_low _ _ (bits T ok) (fun _ _ => rfl) hi.le] at e
  exact e

theorem allowed : Allowed (bits T ok) (letters T ok) ok := by
  intro c
  have e := equal (Equation.sign (T := T) (ok := ok) c)
  rw [map_mul, map_mask _ _ (bits T ok) (fun _ _ => rfl)] at e
  exact e

theorem generates : Generates k (bits T ok) (letters T ok) := by
  apply top_unique
  rintro ⟨x⟩ -
  let S := Subring.closure
    (Set.range (letters T ok) ∪ Set.range (fun i : Fin k => bits T ok i.val))
  change π T ok x ∈ S
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
    exact natCast_mem S _
  | grade1 i =>
    apply Subring.subset_closure
    cases i with
    | inl c => exact Or.inl ⟨c,rfl⟩
    | inr j =>
      refine Or.inr ⟨j, ?_⟩
      simp only [bits, bitVar, dif_pos j.isLt]
  | mul x y hx hy => rw [map_mul]; exact S.mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy

section Universal

variable [CharP R 2] (z : ℕ → R) (a : A → R)

private def eval : Free A k →+* R := by
  letI := ZMod.algebra R 2
  exact (FreeAlgebra.lift (ZMod 2) (Sum.elim a (fun i : Fin k => z i.val))).toRingHom

private theorem eval_letter (c : A) : eval z a (letterVar k c) = a c := by
  letI := ZMod.algebra R 2
  exact FreeAlgebra.lift_ι_apply (Sum.elim a (fun i : Fin k => z i.val)) (Sum.inl c)

private theorem eval_bit (i : ℕ) (hi : i < k) : eval z a (bitVar A k i) = z i := by
  letI := ZMod.algebra R 2
  rw [bitVar, dif_pos hi]
  exact FreeAlgebra.lift_ι_apply (Sum.elim a (fun i : Fin k => z i.val)) (Sum.inr ⟨i,hi⟩)

variable {T ok z a} (hr : Rules T a) (hz : Projections k z) (ha : Increments k z a)
    (hok : Allowed z a ok)

include hr hz ha hok in
private theorem eval_equal {x y : Free A k} (h : Equation T ok x y) :
    eval z a x = eval z a y := by
  cases h with
  | replace h =>
    rw [map_word _ _ a (eval_letter z a), map_word _ _ a (eval_letter z a)]
    exact hr.replace h
  | zero h => rw [map_word _ _ a (eval_letter z a), map_zero, hr.zero h]
  | idem i hi => rw [map_mul, eval_bit z a i hi, hz.idem i hi]
  | commute i j hi hj =>
    rw [map_mul, map_mul, eval_bit z a i hi, eval_bit z a j hj, (hz.commute i hi j hj).eq]
  | increment c i hi =>
    rw [map_mul, map_mul, map_add, eval_bit z a i hi, eval_letter,
      map_low _ _ z (eval_bit z a) hi.le, ha c i hi]
  | sign c =>
    rw [map_mul, map_mask _ _ z (eval_bit z a), eval_letter, hok c]

include hr hz ha hok in
private theorem eval_zero {x : Free A k} (h : x ∈ TwoSidedIdeal.span (relations T ok)) :
    eval z a x = 0 := by
  induction h using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨l,r,h,rfl⟩ := hx
    rw [map_sub, eval_equal hr hz ha hok h, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | left_absorb l x _ hx => rw [map_mul, hx, mul_zero]
  | right_absorb l x _ hx => rw [map_mul, hx, zero_mul]

/-- Every realization of the displayed equations gives a homomorphism
from the actual quotient of the free algebra by the relation ideal. -/
def lift (hr : Rules T a) (hz : Projections k z) (ha : Increments k z a)
    (hok : Allowed z a ok) : Q T ok →+* R where
  toFun := Quotient.lift (eval z a) (by
    intro x y he
    have e := eval_zero hr hz ha hok (((TwoSidedIdeal.span (relations T ok)).rel_iff x y).mp he)
    rwa [map_sub, sub_eq_zero] at e)
  map_one' := map_one (eval (k := k) z a)
  map_zero' := map_zero (eval (k := k) z a)
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_mul (eval z a) x y
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_add (eval z a) x y

theorem lift_letter (c : A) : lift hr hz ha hok (letters T ok c) = a c :=
  eval_letter z a c

theorem lift_bit (i : ℕ) (hi : i < k) : lift hr hz ha hok (bits T ok i) = z i :=
  eval_bit z a i hi

end Universal

/-- Compatibility of whole replacement sides. This follows, for example,
from equality of their sign sequences by `Paths.immutable`. -/
def Preserves : Prop :=
  ∀ u v, T.replace u v → ∀ s, Paths.compatible ok s u ↔ Paths.compatible ok s v

open Polynomial Classical

abbrev Target := Paths.Mat (2^k) (Polynomial (Words.B T))

def image (c : A) : Target (k := k) T := Paths.counted ok (Words.value T) c

def diagonal (i : ℕ) : Target (k := k) T := Paths.bit k (Polynomial (Words.B T)) i

theorem image_rules (h : Preserves T ok) : Rules T (image T ok) where
  replace {u v} e := by
    classical
    ext s t
    unfold image
    simp only [Paths.counted_entry, (T.size e).2.2, h u v e, (Words.rules T).replace e]
  zero {u} e := Paths.counted_zero _ _ ((Words.rules T).zero e)

theorem image_increments : Increments k (diagonal (k := k) T) (image T ok) :=
  fun c i hi => Paths.edge_bit (ok := ok) (v := fun d => monomial 1 (Words.value T d)) c i hi

theorem image_allowed : Allowed (diagonal (k := k) T) (image T ok) ok := by
  classical
  intro c
  rw [mask, Finset.sum_mul]
  calc
    _ = ∑ s : ZMod (2^k), Paths.phase (Polynomial (Words.B T)) s * image T ok c := by
      apply Finset.sum_congr rfl
      intro s _
      unfold diagonal
      rw [Paths.phase_of_bits]
      by_cases h : ok s c
      · rw [if_pos h]
      · rw [if_neg h, zero_mul]
        exact (Paths.forbidden ok (fun d => monomial 1 (Words.value T d)) h).symm
    _ = _ := by rw [← Finset.sum_mul, Paths.sum_phase, one_mul]

variable {T ok} (h : Preserves T ok)

def model (h : Preserves T ok) : Q T ok →+* Target (k := k) T :=
  lift (image_rules T ok h) Paths.bit_projections (image_increments T ok) (image_allowed T ok)

theorem model_letter (c : A) : model h (letters T ok c) = image T ok c :=
  lift_letter _ _ _ _ _

theorem model_phase (s : ZMod (2^k)) :
    model h (phase (bits T ok) s) = Paths.phase (Polynomial (Words.B T)) s := by
  rw [map_phase (model h) (bits T ok) (diagonal (k := k) T) (fun i hi => lift_bit _ _ _ _ i hi)]
  exact Paths.phase_of_bits _

include h in
theorem characteristic : CharP (Q T ok) 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero
  · intro he
    have hh := congrArg (model h) he
    rw [map_one, map_zero] at hh
    haveI : Nontrivial (Target (k := k) T) := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
    exact one_ne_zero hh
  · have hh : (2 : Free A k) = 0 := by
      have hh := congrArg (algebraMap (ZMod 2) (Free A k)) (CharTwo.two_eq_zero (R := ZMod 2))
      rwa [map_ofNat, map_zero] at hh
    have hq := congrArg (π T ok) hh
    rwa [map_ofNat, map_zero] at hq

/-- The selected matrix row reads the whole original word, even if the
final column has already been visited by a shorter prefix. -/
theorem entry (s t : ZMod (2^k)) (w : List A) :
    model h (term (phase (bits T ok)) (letters T ok) (s,w)) s t =
      if Paths.compatible ok s w ∧ s + w.length = t then
        monomial w.length (w.map (Words.value T)).prod else 0 := by
  classical
  simp only [term, map_mul, model_phase h, map_word (model h) (letters T ok) (image T ok) (model_letter h)]
  rw [Paths.phase, Matrix.diagonal_mul, if_pos rfl, one_mul]
  exact Paths.counted_entry ok (Words.value T) w s t

include h in
theorem spanning (r : Q T ok) :
    ∃ S : Finset (ZMod (2^k) × List A),
      ∑ p ∈ S, term (phase (bits T ok)) (letters T ok) p = r := by
  letI := characteristic h
  exact Span.spanning (projections T ok) (increments T ok) (generates T ok) r

include h in
/-- The quotient gives exactly the desired nonzero terms. -/
theorem nonzero_iff (s : ZMod (2^k)) (w : List A) :
    term (phase (bits T ok)) (letters T ok) (s,w) ≠ 0 ↔
      Paths.compatible ok s w ∧ T.Survives w := by
  classical
  letI := characteristic h
  constructor
  · intro hn
    refine ⟨by
      by_contra hc
      exact hn (incompatible_zero (projections T ok) (increments T ok) (allowed T ok) hc),
      (rules T ok).survives ?_⟩
    intro he
    exact hn (by simp [term, he])
  · rintro ⟨hc,hw⟩ hz
    have he := entry h s (s + w.length) w
    rw [hz, map_zero, Matrix.zero_apply, if_pos ⟨hc,rfl⟩] at he
    have eq := congrArg (fun q : Polynomial (Words.B T) => q.coeff w.length) he.symm
    exact (Words.nonzero_iff T w).mpr hw (by simpa using eq)

include h in
theorem graded (s : ZMod (2^k)) (u v : List A)
    (hu : term (phase (bits T ok)) (letters T ok) (s,u) ≠ 0)
    (e : term (phase (bits T ok)) (letters T ok) (s,u) =
      term (phase (bits T ok)) (letters T ok) (s,v)) :
    u.length = v.length := by
  classical
  obtain ⟨hc,hs⟩ := (nonzero_iff h s u).mp hu
  by_contra hne
  have he := entry h s (s + u.length) u
  rw [if_pos ⟨hc,rfl⟩, e, entry] at he
  have eq := congrArg (fun q : Polynomial (Words.B T) => q.coeff u.length) he.symm
  apply (Words.nonzero_iff T u).mpr hs
  split at eq <;> simpa [coeff_monomial, Ne.symm hne] using eq

include h in
theorem bottom (l : ℕ) :
    T.live (fun w => ∃ s, Paths.compatible ok s w) l ↔
      ∃ (s : ZMod (2^k)) (w : List A), w.length = l ∧
        term (phase (bits T ok)) (letters T ok) (s,w) ≠ 0 := by
  constructor
  · rintro ⟨w,hw,⟨s,hc⟩,hs⟩
    exact ⟨s,w,hw,(nonzero_iff h s w).mpr ⟨hc,hs⟩⟩
  · rintro ⟨s,w,hw,hn⟩
    obtain ⟨hc,hs⟩ := (nonzero_iff h s w).mp hn
    exact ⟨w,hw,⟨s,hc⟩,hs⟩

end ShortGroups.Span.Presentation
