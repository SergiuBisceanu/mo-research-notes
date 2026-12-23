import ShortGroups.FiniteRing
import ShortGroups.FixedRules
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Subring
import Mathlib.RingTheory.Nilpotent.Defs

/-!
The order of a product of two transvections. Apply the matrix to the
first coordinate vector, and test its leading term with an additive
map. A single nonzero coefficient at degree t excludes all returns
through time t. A nilpotent parameter belongs to a finite subring in
characteristic two, giving finite order even in the Steinberg group.
-/

noncomputable section

namespace ShortGroups.PowerWitness
open Steinberg

variable {R : Type} [Ring R]

def upper : Root 5 := ⟨0,1,by decide⟩
def lower : Root 5 := ⟨1,0,by decide⟩

def element (y : R) : St 5 R :=
  (roots 5 R).x upper y * (roots 5 R).x lower 1

/-- The actual matrix action, viewed as a permutation of column vectors. -/
def matrix (y : R) := (action 5 R).lift (element y)

def column (y : R) (n : ℕ) : Fin 5 → R :=
  (matrix y ^ n) (fun i => if i = 0 then 1 else 0)

theorem column_succ (y : R) (n : ℕ) :
    column y (n+1) 0 = column y n 0 + y * (column y n 1 + column y n 0) ∧
    column y (n+1) 1 = column y n 1 + column y n 0 := by
  have step : column y (n+1) = shear upper y (shear lower 1 (column y n)) := by
    unfold column
    rw [pow_succ',Equiv.Perm.mul_apply]
    unfold matrix element
    rw [map_mul,Family.lift_x,Family.lift_x]
    rfl
  simp [step,shear_apply,upper,lower]

variable {B : Type} [AddCommMonoid B]

/-- Every additive test killing the lower powers reads exactly y^n in
the first coordinate. The second coordinate has smaller degree. -/
theorem top_term (y : R) (n : ℕ) (f : R →+ B)
    (low : ∀ i < n, f (y^i) = 0) :
    f (column y n 0) = f (y^n) ∧ f (column y n 1) = 0 := by
  induction n generalizing f with
  | zero => simp [column]
  | succ n ih =>
    let g := f.comp (AddMonoidHom.mulLeft y)
    have shift (x : R) : g x = f (y * x) := rfl
    have a := ih f (fun i hi => low i (by omega))
    have b := ih g (fun i hi => by rw [shift,← pow_succ']; exact low _ (by omega))
    simp only [shift] at b
    rw [(column_succ y n).1,(column_succ y n).2,mul_add,map_add,map_add,map_add,
      a.1,a.2,b.1,b.2,low n (by omega),pow_succ']
    simp

/-- A nonzero leading term at time t excludes *every* shorter period. -/
theorem matrix_no_return {y : R} {t d : ℕ} (f : R →+ B)
    (low : ∀ i < t, f (y^i) = 0) (hit : f (y^t) ≠ 0)
    (hd : 0 < d) (le : d ≤ t) : matrix y ^ d ≠ 1 := by
  intro e
  have eq : column y t = column y (t-d) := by
    unfold column
    rw [show matrix y ^ t = matrix y ^ (t-d) from
      calc
        _ = matrix y ^ (d + (t - d)) := by rw [Nat.add_sub_of_le le]
        _ = _ := by rw [pow_add,e,one_mul]]
  apply hit
  rw [← (top_term y t f low).1,eq,(top_term y (t-d) f (fun i hi => low i (by omega))).1]
  exact low _ (by omega)

theorem no_return {y : R} {t d : ℕ} (f : R →+ B)
    (low : ∀ i < t, f (y^i) = 0) (hit : f (y^t) ≠ 0)
    (hd : 0 < d) (le : d ≤ t) : element y ^ d ≠ 1 := by
  intro e
  apply matrix_no_return f low hit hd le
  rw [matrix,← map_pow,e,map_one]

theorem order_gt {y : R} {t : ℕ} (f : R →+ B)
    (low : ∀ i < t, f (y^i) = 0) (hit : f (y^t) ≠ 0)
    (fin : IsOfFinOrder (element y)) : t < orderOf (element y) :=
  lt_of_not_ge fun h => no_return f low hit fin.orderOf_pos h (pow_orderOf_eq_one _)

section Nilpotent
variable [CharP R 2]

/-- Finite sums of the powers below a vanishing power suffice. -/
theorem finite_subring {y : R} (nil : IsNilpotent y) :
    Finite (Subring.closure ({y} : Set R)) := by
  let S := Subring.closure ({y} : Set R)
  let x : S := ⟨y,Subring.subset_closure (Set.mem_singleton y)⟩
  let a := Function.const Unit x
  let z : ℕ → S := fun _ => 0
  have hz : Phases.Projections 0 z :=
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have ha : Span.Increments 0 z a := fun _ _ h => (Nat.not_lt_zero _ h).elim
  have hg : Span.Generates 0 z a := by
    let T := Subring.closure (Set.range a ∪ Set.range (fun i : Fin 0 => z i.val))
    have le : S ≤ T.map S.subtype := by
      apply Subring.closure_le.mpr
      rintro _ rfl
      exact ⟨x,Subring.subset_closure (Or.inl ⟨(),rfl⟩),rfl⟩
    apply top_le_iff.mp
    intro b _
    obtain ⟨c,hc,e⟩ := le b.property
    exact (Subtype.ext e : c = b) ▸ hc
  obtain ⟨n,hn⟩ := nil
  apply finite_span (Phases.phase z) a (Span.spanning hz ha hg) n
  rintro ⟨s,w⟩ h
  by_contra! hlen
  have vanish : x ^ w.length = 0 := by
    apply Subtype.ext
    rw [Subring.coe_pow]
    exact pow_eq_zero_of_le hlen.le hn
  apply h
  simp only [term,a,List.map_const,List.prod_replicate,vanish,mul_zero]

theorem finite_order {y : R} (nil : IsNilpotent y) : IsOfFinOrder (element y) := by
  let S := Subring.closure ({y} : Set R)
  let x : S := ⟨y,Subring.subset_closure (Set.mem_singleton y)⟩
  haveI : Finite S := finite_subring nil
  haveI : Finite (St 5 S) := finite_ring (by decide)
  let f := (roots 5 R).pull S.subtype
  have e : f.lift (element x) = element y := by
    rw [element,map_mul,Family.lift_x,Family.lift_x]
    rfl
  exact e ▸ f.lift.isOfFinOrder (isOfFinOrder_of_finite (element x))

theorem matrix_finite_order {y : R} (nil : IsNilpotent y) : IsOfFinOrder (matrix y) :=
  (action 5 R).lift.isOfFinOrder (finite_order nil)

end Nilpotent


/-- Separation of the powers is the only use of a grading. -/
def Separated (y : R) (B : Type) [AddCommMonoid B] : Prop :=
  ∀ d : ℕ, y^d ≠ 0 → ∃ f : R →+ B, (∀ i < d, f (y^i) = 0) ∧ f (y^d) ≠ 0

theorem finite_order_iff [CharP R 2] {y : R} (h : Separated y B) :
    IsOfFinOrder (element y) ↔ IsNilpotent y := by
  refine ⟨fun fin => ?_,finite_order⟩
  refine ⟨orderOf (element y),?_⟩
  by_contra hn
  obtain ⟨f,low,hit⟩ := h _ hn
  exact lt_irrefl _ (order_gt f low hit fin)

theorem matrix_finite_order_iff [CharP R 2] {y : R} (h : Separated y B) :
    IsOfFinOrder (matrix y) ↔ IsNilpotent y := by
  refine ⟨fun fin => ?_,matrix_finite_order⟩
  refine ⟨orderOf (matrix y),?_⟩
  by_contra hn
  obtain ⟨f,low,hit⟩ := h _ hn
  exact matrix_no_return f low hit fin.orderOf_pos le_rfl (pow_orderOf_eq_one _)

section Bottom

variable {A L : Type}

/-- A fresh free word records the entire choice of letters. Coefficients
are allowed to lie in a noncommutative ring. -/
abbrev Rows (A R : Type) [Ring R] := MonoidAlgebra R (FreeMonoid A)

def read (w : List A) : Rows A R →+ R where
  toFun x := x (FreeMonoid.ofList w)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rows_char [CharP R 2] : CharP (Rows A R) 2 := by
  letI : Nontrivial R := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  apply CharTwo.of_one_ne_zero_of_two_eq_zero
  · exact one_ne_zero
  · have h := congrArg (MonoidAlgebra.singleOneRingHom (R := R) (M := FreeMonoid A))
      (CharTwo.two_eq_zero (R := R))
    rwa [map_ofNat,map_zero] at h

variable [Fintype A] (v : A → R) (symbol : A → L)
open Classical

/-- All choices of the next top letter with the prescribed symbol. -/
def choose (l : L) : Rows A R :=
  ∑ a : A, MonoidAlgebra.single (FreeMonoid.of a) (if symbol a = l then v a else 0)

def packet (w : List L) : Rows A R := (w.map (choose v symbol)).prod

private theorem read_first (a : A) (w : List A) (l : L) (x : Rows A R) :
    read (a::w) (choose v symbol l * x) =
      (if symbol a = l then v a else 0) * read w x := by
  rw [choose,Finset.sum_mul,map_sum,Finset.sum_eq_single a]
  · apply MonoidAlgebra.single_mul_apply_aux
    intro m _
    rw [FreeMonoid.ofList_cons]
    exact mul_left_cancel_iff
  · intro b _ hba
    apply MonoidAlgebra.single_mul_apply_of_not_exists_mul
    rintro ⟨d,hd⟩
    have := congrArg FreeMonoid.toList hd
    exact hba (List.cons.inj (show a::w = b::d.toList from this)).1.symm
  · simp

private theorem read_empty (l : L) (x : Rows A R) :
    read [] (choose v symbol l * x) = 0 := by
  rw [choose,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro b _
  apply MonoidAlgebra.single_mul_apply_of_not_exists_mul
  rintro ⟨d,hd⟩
  have : ([] : List A) = b :: d.toList := congrArg FreeMonoid.toList hd
  contradiction

/-- Distinct choices of a top word cannot cancel. Each has a different
bottom word, including when several top words represent the same element. -/
theorem read_packet (s : List L) (w : List A) :
    read w (packet v symbol s) =
      if w.map symbol = s then (w.map v).prod else 0 := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil =>
      rw [packet,List.map_nil,List.prod_nil,MonoidAlgebra.one_def]
      change MonoidAlgebra.single (1 : FreeMonoid A) (1 : R) (FreeMonoid.ofList []) = _
      simp
    | cons a w =>
      rw [packet,List.map_nil,List.prod_nil,MonoidAlgebra.one_def]
      change MonoidAlgebra.single (1 : FreeMonoid A) (1 : R) (FreeMonoid.ofList (a::w)) = _
      rw [MonoidAlgebra.single_apply]
      have h : (1 : FreeMonoid A) ≠ FreeMonoid.ofList (a::w) := fun e =>
        List.noConfusion (show ([] : List A) = a::w from congrArg FreeMonoid.toList e)
      rw [if_neg h]
      simp
  | cons l s ih =>
    rw [packet,List.map_cons,List.prod_cons]
    cases w with
    | nil => simp [read_empty]
    | cons a w =>
      rw [read_first]
      change _ * read w (packet v symbol s) = _
      by_cases e : symbol a = l <;> simp [ih,e,mul_ite]

theorem packet_ne_zero (s : List L) : packet v symbol s ≠ 0 ↔
    ∃ w : List A, w.map symbol = s ∧ (w.map v).prod ≠ 0 := by
  constructor
  · intro h
    by_contra! no
    apply h
    apply MonoidAlgebra.ext
    intro m
    change read m.toList (packet v symbol s) = 0
    rw [read_packet]
    split
    · exact no _ (by assumption)
    · rfl
  · rintro ⟨w,hw,hv⟩ zero
    have h := read_packet v symbol s w
    rw [zero,map_zero,if_pos hw] at h
    exact hv h.symm

def turns (s : List L) (d : ℕ) := (List.replicate d s).flatten

theorem turns_length (s : List L) (d : ℕ) : (turns s d).length = d*s.length := by
  induction d with
  | zero => simp [turns]
  | succ d ih =>
    rw [show turns s (d+1) = s ++ turns s d by simp [turns,List.replicate_succ],
      List.length_append,ih,Nat.succ_mul,add_comm]

theorem packet_pow (s : List L) (d : ℕ) :
    packet v symbol s ^ d = packet v symbol (turns s d) := by
  simp [packet,turns,List.map_flatten,List.prod_flatten,List.prod_replicate]

theorem packet_separated {s : List L} (hs : 0 < s.length) :
    Separated (packet v symbol s) R := by
  intro d hd
  rw [packet_pow] at hd
  obtain ⟨w,hw,hv⟩ := (packet_ne_zero v symbol _).mp hd
  refine ⟨read w,?_,?_⟩
  · intro i hi
    rw [packet_pow,read_packet,hw,if_neg]
    intro h
    have hl := congrArg List.length h
    rw [turns_length,turns_length] at hl
    exact (Nat.mul_lt_mul_of_pos_right hi hs).ne hl.symm
  · rw [packet_pow,read_packet,if_pos hw]
    exact hv

end Bottom

section Period

open Transfer Span.Presentation
variable {A L : Type} {k : ℕ} (T : Table A)

/-- The original quotient without a counter or a sign restriction. -/
def unrestricted (_ : ZMod (2^0)) (_ : A) := True

abbrev Base := Q T unrestricted

def letter := letters T unrestricted

private theorem all_paths (w : List A) (s : ZMod (2^0)) :
    Paths.compatible unrestricted s w := by
  induction w generalizing s with
  | nil => trivial
  | cons a w ih => exact ⟨trivial,ih _⟩

theorem base_preserves : Preserves T unrestricted :=
  fun _ _ _ _ => iff_of_true (all_paths _ _) (all_paths _ _)

theorem letter_product (w : List A) :
    (w.map (letter T)).prod ≠ 0 ↔ T.Survives w := by
  refine ⟨(rules T unrestricted).survives, fun h e => ?_⟩
  apply (nonzero_iff (base_preserves T) 0 w).mpr ⟨all_paths _ _,h⟩
  unfold letter at e
  simp only [term,e,mul_zero]

variable (symbol : A → L) (tag : ZMod (2^k) → L)

/-- One period, in counter order. -/
def period := (List.range (2^k)).map fun i : ℕ => tag i

theorem period_length : (period tag).length = 2^k := by simp [period]

theorem period_turns (d : ℕ) :
    turns (period tag) d = (List.range (d*2^k)).map fun i : ℕ => tag i := by
  induction d with
  | zero => simp [turns]
  | succ d ih =>
    rw [show turns (period tag) (d+1) = period tag ++ turns (period tag) d by
      simp [turns,List.replicate_succ],ih,Nat.succ_mul,add_comm,List.range_add]
    simp [period,List.map_map,Function.comp_def]

variable {f : Transfer.Tape A k}

theorem reads_turns (one : f.jump = 1)
    (test : ∀ s a, f.ok s a ↔ symbol a = tag s) (w : List A) (d : ℕ) :
    w.map symbol = turns (period tag) d ↔ w.length = d * 2^k ∧ f.Fits 0 w := by
  rw [period_turns]
  constructor
  · intro h
    refine ⟨by simpa using congrArg List.length h, fun i hi => (test _ _).mpr ?_⟩
    have e := List.getElem_of_eq (i := i) h (by simpa using hi)
    simpa [one] using e
  · rintro ⟨len,hw⟩
    apply List.ext_getElem (by simp [len])
    intro i hi _
    simpa [one] using (test _ _).mp (hw i (by simpa using hi))


variable [Fintype A]

theorem packet_turns (one : f.jump = 1)
    (test : ∀ s a, f.ok s a ↔ symbol a = tag s) (d : ℕ) :
    packet (letter T) symbol (period tag) ^ d ≠ 0 ↔
      T.live (f.Fits 0) (d * 2^k) := by
  rw [packet_pow,packet_ne_zero]
  simp only [Table.live,letter_product,reads_turns symbol tag one test,and_assoc]

omit [Fintype A] in
/-- Drop fewer than one period to align the counter. Both cuts preserve survival. -/
theorem align (one : f.jump = 1) {n d : ℕ} (long : (d+1) * 2^k ≤ n)
    (h : T.live (fun w => ∃ s, f.Fits s w) n) :
    T.live (f.Fits 0) (d * 2^k) := by
  obtain ⟨w,hw,⟨s,hs⟩,surv⟩ := h
  let j := (-s).val
  have hj : j < 2^k := ZMod.val_lt _
  rw [Nat.succ_mul] at long
  have eql : (w.take j).length = j := by rw [List.length_take]; omega
  rw [← List.take_append_drop j w,f.append] at hs
  have eqs : s + f.jump * ↑(w.take j).length = 0 := by
    rw [one,one_mul,eql,ZMod.natCast_zmod_val,add_neg_cancel]
  rw [eqs] at hs
  rw [← List.take_append_drop j w] at surv
  have live := surv.suffix
  have fits := hs.2
  rw [← List.take_append_drop (d*2^k) (w.drop j)] at live fits
  refine ⟨_,?_,(f.append.mp fits).1,live.prefix⟩
  rw [List.length_take,List.length_drop]
  omega

theorem packet_nilpotent (one : f.jump = 1)
    (test : ∀ s a, f.ok s a ↔ symbol a = tag s) :
    IsNilpotent (packet (letter T) symbol (period tag)) ↔
      ∃ B, ∀ n, T.live (fun w => ∃ s, f.Fits s w) n → n ≤ B := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨(d+1) * 2^k,fun n h => le_of_not_gt fun long => ?_⟩
    exact (packet_turns T symbol tag one test d).mpr (align T one long.le h) hd
  · rintro ⟨b,hb⟩
    refine ⟨b+1,?_⟩
    by_contra hn
    obtain ⟨w,hw,hw',hs⟩ := (packet_turns T symbol tag one test (b+1)).mp hn
    have le := hb _ ⟨w,hw,⟨0,hw'⟩,hs⟩
    exact Nat.not_succ_le_self b ((Nat.le_mul_of_pos_right _ (by positivity)).trans le)

end Period

section Fixed

open Transfer Input Sampling
variable {M : Machine} (r : Rules M) (p : List Bool) (k : ℕ)

/-- The two rows of the fixed algebra. The program changes only the word
in the fixed finite family of sums indexed by signs. -/
abbrev Algebra := Rows (r.cell 0) (Base (r.T 0))

def program : Algebra r :=
  letI := r.finite 0
  packet (letter (r.T 0)) (fun a => r.view 0 a 0)
    (period (encode r.height (Input.packet p k)))

variable {r p k}

theorem program_nilpotent (I : r.Implements) (fit : p.length+2 ≤ 2^k) (hk : 4 ≤ k) :
    IsNilpotent (program r p k) ↔ ∃ t, M p = some t := by
  letI := r.finite 0
  let f := r.track p k 0
  have one : f.jump = 1 := by simp [f,Rules.track,Packet.tape,stride]
  have ok (s : ZMod (2^k)) (a : r.cell 0) :
      f.ok s a ↔ r.view 0 a 0 = encode r.height (Input.packet p k) s := by
    simp [f,Rules.track,Packet.tape,Packet.window,Packet.slots]
  obtain ⟨D,hD⟩ := Rules.build I fit hk
  rw [← D.bounded_iff,Tower.boundedAt,hD]
  exact packet_nilpotent (r.T 0) (fun a => r.view 0 a 0) _ one ok

theorem program_separated : Separated (program r p k) (Base (r.T 0)) := by
  letI := r.finite 0
  apply packet_separated
  rw [period_length]
  positivity

theorem program_order (I : r.Implements) (fit : p.length+2 ≤ 2^k) (hk : 4 ≤ k) :
    (IsOfFinOrder (element (program r p k)) ↔ ∃ t, M p = some t) ∧
    (IsOfFinOrder (matrix (program r p k)) ↔ ∃ t, M p = some t) := by
  letI := Span.Presentation.characteristic (base_preserves (r.T 0))
  letI : CharP (Algebra r) 2 := rows_char
  rw [finite_order_iff program_separated,matrix_finite_order_iff program_separated,
    program_nilpotent I fit hk]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A fixed pair of groups for all programs. The counter width is a function
of the input length and the counter does not occur in either group. -/
def witness (p : List Bool) := program universalRules.levels p (p.length+4)

theorem witness_order (p : List Bool) :
    (IsOfFinOrder (element (witness p)) ↔ ∃ t, Interpreter.U p = some t) ∧
    (IsOfFinOrder (matrix (witness p)) ↔ ∃ t, Interpreter.U p = some t) := by
  have fit : p.length+2 ≤ 2^(p.length+4) :=
    le_trans (by omega : p.length+2 ≤ p.length+4) Nat.lt_two_pow_self.le
  have h : universalRules.M p = none ↔ Interpreter.U p = none :=
    Raw.Standard.Wiring.exists_rules.choose_spec p
  have e : (∃ t, Interpreter.U p = some t) ↔ ∃ t, universalRules.M p = some t := by
    cases e : universalRules.M p <;> cases f : Interpreter.U p <;> simp_all
  rw [e]
  exact program_order universalRules.implements fit (by omega)

end Fixed

end ShortGroups.PowerWitness
