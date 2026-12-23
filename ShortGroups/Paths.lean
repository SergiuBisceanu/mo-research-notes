import ShortGroups.Phases
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A labelled path on a finite cycle. The edge from phase s carries the value of the
letter when it is allowed at s, and zero otherwise. A central indeterminate records
the length so that different prefixes remain distinct after any number of turns.
-/

namespace ShortGroups.Paths

open Matrix

variable {P : ℕ} [NeZero P] {A B : Type*} [Semiring B]

abbrev Mat (P : ℕ) (B : Type*) := Matrix (ZMod P) (ZMod P) B

noncomputable section

open Classical

/-- The diagonal projection at one phase. -/
def phase (B : Type*) [Semiring B] (s : ZMod P) : Mat P B :=
  diagonal fun i => if i = s then 1 else 0

theorem phase_mul (s t : ZMod P) :
    phase B s * phase B t = if s = t then phase B s else 0 := by
  ext i j
  rw [phase, phase, diagonal_mul]
  by_cases h : s = t
  · subst t
    by_cases hi : i = s <;> simp [diagonal_apply, hi]
  · by_cases hi : i = s
    · subst i
      simp [diagonal_apply, h]
    · simp [hi, h]

theorem sum_phase : ∑ s : ZMod P, phase B s = (1 : Mat P B) := by
  ext i j
  simp [phase, sum_apply, diagonal_apply, one_apply]

variable (ok : ZMod P → A → Prop) (v : A → B)

/-- A single step, read from row to column. -/
def edge (a : A) : Mat P B :=
  Matrix.of fun s t => if ok s a ∧ s + 1 = t then v a else 0

theorem phase_step (s : ZMod P) (a : A) :
    phase B s * edge ok v a = edge ok v a * phase B (s + 1) := by
  ext i j
  rw [phase, phase, diagonal_mul, mul_diagonal, edge, Matrix.of_apply]
  by_cases h : i + 1 = j
  · subst j
    by_cases hi : i = s <;> simp [hi]
  · simp [h]

theorem forbidden {s : ZMod P} {a : A} (h : ¬ok s a) :
    phase B s * edge ok v a = 0 := by
  ext i j
  rw [phase, diagonal_mul, edge, Matrix.of_apply]
  by_cases hi : i = s <;> simp [hi, h]

noncomputable def compatible : ZMod P → List A → Prop
  | _, [] => True
  | s, a :: w => ok s a ∧ compatible (s + 1) w

omit [NeZero P] in
theorem compatible_take {s : ZMod P} {w : List A} (hw : compatible ok s w) (i : ℕ) :
    compatible ok s (w.take i) := by
  induction w generalizing s i with
  | nil => simp [compatible]
  | cons a w ih =>
    cases i with
    | zero => simp [compatible]
    | succ i => exact ⟨hw.1, ih hw.2 i⟩

theorem path_entry (w : List A) (s t : ZMod P) :
    (w.map (edge ok v)).prod s t =
      if compatible ok s w ∧ s + w.length = t then (w.map v).prod else 0 := by
  induction w generalizing s with
  | nil => simp [compatible, one_apply]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_eq_single (s + 1)]
    · rw [ih, edge, Matrix.of_apply, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_comm (w.length : ZMod P), ← add_assoc]
      by_cases h : ok s a
      · simp [compatible, h, mul_ite]
      · simp [compatible, h]
    · intro k _ h
      simp [edge, Ne.symm h]
    · simp

theorem path_ne_zero {s : ZMod P} {w : List A} (hw : compatible ok s w)
    (hv : (w.map v).prod ≠ 0) : (w.map (edge ok v)).prod ≠ 0 := by
  intro h
  have e := path_entry ok v w s (s + w.length)
  rw [h, Matrix.zero_apply, if_pos ⟨hw, rfl⟩] at e
  exact hv e.symm

theorem path_zero {w : List A} (hv : (w.map v).prod = 0) :
    (w.map (edge ok v)).prod = 0 := by
  ext s t
  simp [path_entry, hv]

theorem path_equal {u w : List A} (hlen : u.length = w.length)
    (hc : ∀ s, compatible ok s u ↔ compatible ok s w) (hv : (u.map v).prod = (w.map v).prod) :
    (u.map (edge ok v)).prod = (w.map (edge ok v)).prod := by
  ext s t
  simp only [path_entry, hc, hlen, hv]

omit [NeZero P] in
/-- Admissibility depends only on the immutable symbol carried by each letter. -/
theorem immutable {D : Type*} (symbol : A → D) (test : ZMod P → D → Prop)
    {u w : List A} (h : u.map symbol = w.map symbol) (s : ZMod P) :
    compatible (fun i a => test i (symbol a)) s u ↔
      compatible (fun i a => test i (symbol a)) s w := by
  induction u generalizing w s with
  | nil =>
    have : w = [] := by simpa using h.symm
    rw [this]
  | cons a u ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      rw [compatible, compatible, he, ih ht]

open Polynomial

/-- A degree-one edge for each letter. -/
def counted (a : A) : Mat P (Polynomial B) :=
  edge ok (fun b => monomial 1 (v b)) a

theorem counted_entry (w : List A) (s t : ZMod P) :
    (w.map (counted ok v)).prod s t =
      if compatible ok s w ∧ s + w.length = t then
        monomial w.length (w.map v).prod else 0 := by
  unfold counted
  rw [path_entry]
  suffices h : (w.map (fun b => monomial 1 (v b))).prod = monomial w.length (w.map v).prod by
    rw [h]
  induction w with
  | nil => simp
  | cons a w ih => rw [List.map_cons, List.prod_cons, ih, monomial_mul_monomial,
      Nat.add_comm, List.length_cons, List.map_cons, List.prod_cons]

theorem counted_zero {w : List A} (hz : (w.map v).prod = 0) :
    (w.map (counted ok v)).prod = 0 := by
  ext s t
  simp [counted_entry, hz]

theorem counted_replacement {D : Type*} (symbol : A → D) (test : ZMod P → D → Prop)
    {u w : List A} (h : u.map symbol = w.map symbol) (hv : (u.map v).prod = (w.map v).prod) :
    (u.map (counted (fun i a => test i (symbol a)) v)).prod =
      (w.map (counted (fun i a => test i (symbol a)) v)).prod := by
  have hlen : u.length = w.length := by simpa using congrArg List.length h
  ext s t
  simp only [counted_entry, immutable symbol test h, hlen, hv]

theorem counted_ne_zero {s : ZMod P} {w : List A} (hw : compatible ok s w)
    (hv : (w.map v).prod ≠ 0) : (w.map (counted ok v)).prod ≠ 0 := by
  intro h
  have e := counted_entry ok v w s (s + w.length)
  rw [h, Matrix.zero_apply, if_pos ⟨hw, rfl⟩] at e
  have := congrArg (fun q : Polynomial B => q.coeff w.length) e.symm
  exact hv (by simpa using this)

/-- Different turns around the same cycle can terminate at the same column.
Taking a coefficient distinguishes them even then. -/
theorem prefix_injective {s : ZMod P} {w : List A} (hw : compatible ok s w)
    (hv : (w.map v).prod ≠ 0) :
    Function.Injective (fun i : Fin (w.length + 1) =>
      ((w.take i.val).map (counted ok v)).prod) := by
  intro i j hij
  apply Fin.ext
  by_contra hne
  have hi : (w.take i.val).length = i.val := List.length_take_of_le (by omega)
  have hj : (w.take j.val).length = j.val := List.length_take_of_le (by omega)
  have hentry := congrArg (fun M : Mat P (Polynomial B) => M s (s + i.val)) hij
  change ((w.take i.val).map (counted ok v)).prod s (s + i.val) =
    ((w.take j.val).map (counted ok v)).prod s (s + i.val) at hentry
  rw [counted_entry, counted_entry, hi, hj, if_pos ⟨compatible_take ok hw _, rfl⟩] at hentry
  have he := congrArg (fun q : Polynomial B => q.coeff i.val) hentry
  have hz : ((w.take i.val).map v).prod = 0 := by
    split at he <;> simpa [coeff_monomial, Ne.symm hne] using he
  apply hv
  calc
    _ = ((w.take i.val ++ w.drop i.val).map v).prod := by rw [List.take_append_drop]
    _ = 0 := by rw [List.map_append, List.prod_append, hz, zero_mul]

/-- Pull the distinct prefixes back through any realization of the relations. -/
theorem size_bound {R : Type*} [Semiring R] [Finite R] (x : A → R)
    (φ : R →+* Mat P (Polynomial B)) (hφ : ∀ a, φ (x a) = counted ok v a)
    {s : ZMod P} {w : List A} (hw : compatible ok s w) (hv : (w.map v).prod ≠ 0) :
    w.length + 1 ≤ Nat.card R := by
  have hinj : Function.Injective (fun i : Fin (w.length + 1) => ((w.take i.val).map x).prod) := by
    intro i j h
    apply prefix_injective ok v hw hv
    have := congrArg φ h
    simpa [map_list_prod, List.map_map, Function.comp_def, hφ] using this
  simpa using Nat.card_le_card_of_injective _ hinj

section Binary

variable {k : ℕ} (ok : ZMod (2 ^ k) → A → Prop)

/-- The i-th bit projection in the matrix model. -/
def bit (k : ℕ) (B : Type*) [Semiring B] (i : ℕ) : Mat (2 ^ k) B :=
  diagonal fun s => if s.val.testBit i then 1 else 0

theorem bit_projections : Phases.Projections k (bit k B) where
  commute i _ j _ := by
    rw [Commute, SemiconjBy, bit, bit, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext s
    split <;> simp
  idem i _ := by
    rw [bit, diagonal_mul_diagonal]
    congr 1
    funext s
    split <;> simp

private theorem phase_bit (s : ZMod (2 ^ k)) (i : Fin k) :
    phase B s * bit k B i.val = if Phases.digits s i then phase B s else 0 := by
  rw [phase, bit, diagonal_mul_diagonal, Phases.digits]
  cases h : s.val.testBit i.val
  · rw [if_neg (by decide), ← diagonal_zero]
    congr 1
    funext t
    by_cases ht : t = s <;> simp [ht, h]
  · rw [if_pos rfl]
    congr 1
    funext t
    by_cases ht : t = s <;> simp [ht, h]

private theorem rows_ext {M N : Mat (2 ^ k) B}
    (h : ∀ s, phase B s * M = phase B s * N) : M = N := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => h s)
  rwa [← Finset.sum_mul, ← Finset.sum_mul, sum_phase, one_mul, one_mul] at e

variable [CharP B 2]

theorem bit_choice (s : ZMod (2 ^ k)) (i : Fin k) (b : Bool) :
    phase B s * Phases.choice (bit k B i.val) b =
      if Phases.digits s i = b then phase B s else 0 := by
  cases b
  · rw [Phases.choice, if_neg (by decide), mul_add, mul_one, phase_bit]
    cases Phases.digits s i <;> simp [CharTwo.add_self_eq_zero]
  · exact phase_bit s i

/-- The product selecting one binary address gives exactly its diagonal projection. -/
theorem phase_of_bits (s : ZMod (2 ^ k)) :
    Phases.phase (bit k B) s = phase B s := by
  apply rows_ext
  intro t
  rw [phase_mul]
  simpa only [Phases.phase, (Phases.digits_bijective k).injective.eq_iff] using
    Selector.read_atom (phase B t) _ (Phases.digits t) (Phases.digits s) (bit_choice t)

/-- Thus the same matrices satisfy the presentation's short increment relations. -/
theorem edge_bit (a : A) (i : ℕ) (hi : i < k) :
    edge ok v a * bit k B i = (bit k B i + Phases.lower (bit k B) i) * edge ok v a := by
  apply rows_ext
  intro s
  let j : Fin k := ⟨i,hi⟩
  have lo := Phases.eval_lower (bit_projections (k := k) (B := B)) s i hi.le
  rw [phase_of_bits] at lo
  rw [← mul_assoc, phase_step, mul_assoc, phase_bit _ j, ← mul_assoc, mul_add,
    phase_bit _ j, lo, Phases.digits_next]
  change _ = ((_ + if Phases.carry s.val j.val then phase B s else 0) * _)
  cases Phases.digits s j <;> cases Phases.carry s.val j.val <;>
    simp [phase_step, CharTwo.add_self_eq_zero]

end Binary

end

end ShortGroups.Paths
