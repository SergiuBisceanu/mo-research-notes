import ShortGroups.StabilityLine
import Mathlib.Data.ZMod.Basic

/-!
A column is unimodular as soon as its reduction is nonzero. We use
one of its coordinates to make the distinguished coordinate a unit.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

abbrev index (i : Fin n) := coordinateIndex n i
abbrev top (n : ℕ) := spareCoordinate n

theorem split_index (i : Fin (n+1)) : i = top n ∨ ∃ j, i = index j := by
  obtain ⟨j,rfl⟩ := (coordinateEquiv n).surjective i
  cases j with
  | inl j => exact Or.inr ⟨j,rfl⟩
  | inr j =>
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    exact Or.inl rfl

theorem index_ne (i : Fin n) : index i ≠ top n := coordinateIndex_ne_spare i
theorem index_inj : Function.Injective (@index n) := coordinateIndex_injective n

structure Data (n : ℕ) (R : Type) [Ring R] where
  large : 12 ≤ n
  reduce : R →+* ZMod 2
  unit : ∀ a, reduce a = 1 → IsUnit a

namespace Data
variable (D : Data n R)

def Point := {v : Fin (n+1) → R // ∃ i, D.reduce (v i) = 1}

def origin : D.Point :=
  ⟨basis R (top n),top n,by simp⟩

theorem primitive (g : St (n+1) R) (v : D.Point) :
    ∃ i, D.reduce (act g v.val i) = 1 := by
  by_contra neg
  have zero (i) : D.reduce (act g v.val i) = 0 :=
    ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _).resolve_right (fun h => neg ⟨i,h⟩)
  obtain ⟨i,hi⟩ := v.property
  have e : D.reduce (act g⁻¹ (act g v.val) i) = 0 := by
    change D.reduce (∑ j, mat g⁻¹ i j * act g v.val j) = 0
    simp [map_sum,zero]
  rw [←act_mul,inv_mul_cancel,act_one,hi] at e
  exact one_ne_zero e

def go (g : St (n+1) R) (v : D.Point) : D.Point := ⟨_,D.primitive g v⟩

@[simp] theorem go_one (v : D.Point) : D.go 1 v = v := Subtype.ext (act_one _)
theorem go_mul (g h : St (n+1) R) (v : D.Point) :
    D.go (g*h) v = D.go g (D.go h v) := Subtype.ext (act_mul _ _ _)

theorem go_root (p : Root (n+1)) (a : R) (v : D.Point) (i : Fin (n+1)) :
    (D.go (x p a) v).val i =
      v.val i + if i = p.row then a * v.val p.col else 0 := act_root p a _ i

theorem good (v : D.Point) :
    ∃ (j : Fin n) (d : R) (u : Rˣ),
      u.val = v.val (top n) + d * v.val (index j) ∧ (v = D.origin → d = 0) := by
  by_cases e : D.reduce (v.val (top n)) = 1
  · have hn := D.large
    obtain ⟨u,hu⟩ := D.unit _ e
    exact ⟨⟨0,by omega⟩,0,u,by simp [hu],fun _ => rfl⟩
  obtain ⟨i,hi⟩ := v.property
  rcases split_index i with rfl | ⟨j,rfl⟩
  · exact (e hi).elim
  have hz : D.reduce (v.val (top n)) = 0 :=
    ((show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _).resolve_right e
  obtain ⟨u,hu⟩ := D.unit (v.val (top n) + (1 : R)*v.val (index j)) (by simp [hz,hi])
  refine ⟨j,1,u,hu,?_⟩
  intro eq
  subst v
  simp [origin] at e

def pivot (v : D.Point) : Fin n := (D.good v).choose
def coeff (v : D.Point) : R := (D.good v).choose_spec.choose
def scale (v : D.Point) : Rˣ := (D.good v).choose_spec.choose_spec.choose

theorem scale_eq (v : D.Point) :
    (D.scale v).val = v.val (top n) + D.coeff v * v.val (index (D.pivot v)) :=
  (D.good v).choose_spec.choose_spec.choose_spec.1

theorem coeff_zero : D.coeff D.origin = 0 :=
  (D.good D.origin).choose_spec.choose_spec.choose_spec.2 rfl

theorem scale_one : D.scale D.origin = 1 := by
  apply Units.ext
  rw [scale_eq,coeff_zero]
  simp [origin]

end Data

def put (s : Fin n) (i : Fin (n+1)) :=
  Sum.elim id (fun _ => s) ((coordinateEquiv n).symm i)

def read (s j : Fin n) := if j = s then top n else index j

@[simp] theorem put_top (s : Fin n) : put s (top n) = s :=
  congrArg (Sum.elim id (fun _ => s)) ((coordinateEquiv n).symm_apply_apply _)

@[simp] theorem put_index (s i : Fin n) : put s (index i) = i :=
  congrArg (Sum.elim id (fun _ => s)) ((coordinateEquiv n).symm_apply_apply _)

theorem read_put {s : Fin n} {i : Fin (n+1)} (hi : i ≠ index s) :
    read s (put s i) = i := by
  rcases split_index i with rfl | ⟨j,rfl⟩
  · simp [read]
  · have e : j ≠ s := fun h => hi (congrArg index h)
    simp [read,e]

@[simp] theorem put_read (s j : Fin n) : put s (read s j) = j := by
  unfold read
  split_ifs with h
  · simp [h]
  · simp

theorem put_iff {s : Fin n} {i : Fin (n+1)} (hi : i ≠ index s) (j : Fin n) :
    read s j = i ↔ j = put s i := by
  constructor
  · rintro rfl
    exact (put_read s j).symm
  · rintro rfl
    exact read_put hi

theorem put_away {s t : Fin n} (st : s ≠ t) {i : Fin (n+1)} (hi : i ≠ index t) :
    put s i ≠ t := by
  rcases split_index i with rfl | ⟨j,rfl⟩
  · simpa using st
  · simpa using (fun h : j = t => hi (congrArg index h))

def Clean (s : Fin n) (p : Root (n+1)) := p.row ≠ index s ∧ p.col ≠ index s

def compressed (s : Fin n) (p : Root (n+1)) (a : R) : St n R :=
  elem (put s p.row) (put s p.col) a

variable {s t : Fin n} {p : Root (n+1)}
theorem clean_ne (h : Clean s p) : put s p.row ≠ put s p.col := by
  intro eq
  apply p.ne
  rw [←read_put h.1,eq,read_put h.2]

theorem compressed_away (st : s ≠ t) (h : Clean s p) (e : Clean t p) (a : R) :
    compressed s p a ∈ away t := by
  rw [compressed,elem_eq (clean_ne h)]
  exact root_away _ _ (put_away st e.1) (put_away st e.2)

theorem erase_action (st : s ≠ t) (h : Clean s p) (e : Clean t p)
    (a : R) (v : Fin n → R) :
    act (compressed s p a) (erase t v) = erase t (act (compressed s p a) v) := by
  rw [compressed,elem_eq (clean_ne h)]
  funext i
  rcases eq_or_ne i t with rfl | hi
  · simp [act_root,erase,(put_away st e.1).symm]
  · simp [act_root,erase,hi,put_away st e.2]

theorem compressed_action (D : Data n R) (h : Clean s p) (a : R) (v : D.Point) :
    act (compressed s p a) (v.val ∘ read s) = (D.go (x p a) v).val ∘ read s := by
  rw [compressed,elem_eq (clean_ne h)]
  funext i
  simp [Function.comp_def,act_root,read_put h.2,D.go_root,put_iff h.1]

theorem exchange_compressed [CharP R 2] (st : s ≠ t) (h : Clean s p) (e : Clean t p)
    (a : R) : exchange st (compressed s p a) = compressed t p a := by
  rcases p with ⟨i,j,hij⟩
  change i ≠ index s ∧ j ≠ index s at h
  change i ≠ index t ∧ j ≠ index t at e
  change exchange st (elem (put s i) (put s j) a) = elem (put t i) (put t j) a
  rcases split_index i with rfl | ⟨k,rfl⟩ <;> rcases split_index j with rfl | ⟨l,rfl⟩
  · exact (hij rfl).elim
  · have hs : l ≠ s := fun z => h.2 (congrArg index z)
    have ht : l ≠ t := fun z => e.2 (congrArg index z)
    simp [elem_eq hs.symm,elem_eq ht.symm,exchange_row st hs.symm ht.symm]
  · have hs : k ≠ s := fun z => h.1 (congrArg index z)
    have ht : k ≠ t := fun z => e.1 (congrArg index z)
    simp [elem_eq hs,elem_eq ht,exchange_column st hs ht]
  · have kl : k ≠ l := fun z => hij (congrArg index z)
    simp only [put_index,elem_eq kl]
    exact exchange_other st _ _ (fun z => h.1 (congrArg index z))
      (fun z => e.1 (congrArg index z)) (fun z => h.2 (congrArg index z))
      (fun z => e.2 (congrArg index z))


end
end ShortGroups.Stability
