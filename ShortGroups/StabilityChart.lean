import ShortGroups.StabilityColumns

/-!
A section over the unimodular columns. Three elementary operations
scale the chosen basis vector, then a vertical strip fills all the
remaining entries. Undo the operation that made the pivot invertible.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

variable {s t j : Fin n}

def scaleAt (s j : Fin n) (u : Rˣ) : St n R :=
  elem j s (-u.inv) * elem s j (u.val-1) * elem j s 1

theorem scaleAt_one (s j : Fin n) : scaleAt s j (1 : Rˣ) = 1 := by
  rcases eq_or_ne s j with rfl | e
  · simp [scaleAt]
  · simp [scaleAt,elem_eq e.symm]

theorem scaleAt_apply (hs : s ≠ j) (u : Rˣ) (i : Fin n) :
    act (scaleAt s j u) (basis R s) i = if i = s then u.val else 0 := by
  simp only [scaleAt,elem_eq hs.symm,elem_eq hs,act_mul,act_root,basis_apply]
  rcases eq_or_ne i s with rfl | a
  · simp [hs,hs.symm]
  rcases eq_or_ne i j with rfl | b
  · simp [hs,hs.symm]
  · simp [a,b]

namespace Data
variable (D : Data n R)

def entries (v : D.Point) (i : Fin n) := v.val (index i) * (D.scale v).inv

def chart (s : Fin n) (v : D.Point) (r : Fin n → R) : St n R :=
  elem s (D.pivot v) (-D.coeff v) * line s r * scaleAt s (D.pivot v) (D.scale v)

theorem entries_mul (v : D.Point) (i : Fin n) :
    D.entries v i * (D.scale v).val = v.val (index i) := by
  simp [entries,mul_assoc]

theorem chart_apply (v : D.Point) (hs : s ≠ D.pivot v)
    (r : Fin n → R) (h : r (D.pivot v) = D.entries v (D.pivot v)) (i : Fin n) :
    act (D.chart s v r) (basis R s) i =
      if i = s then v.val (top n) else r i * (D.scale v).val := by
  rw [chart,act_mul,act_mul,elem_eq hs,act_root,line_apply,line_apply]
  simp only [scaleAt_apply hs,if_neg hs.symm,zero_add,h]
  rcases eq_or_ne i s with rfl | hi
  · simp [entries_mul,neg_mul]
    rw [D.scale_eq,add_neg_cancel_right]
  · simp [hi]

def sectionAt (s : Fin n) (v : D.Point) := D.chart s v (D.entries v)
def short (s t : Fin n) (v : D.Point) := D.chart s v (erase t (D.entries v))

theorem section_apply (v : D.Point) (hs : s ≠ D.pivot v) :
    act (D.sectionAt s v) (basis R s) = v.val ∘ read s := by
  funext i
  rw [sectionAt,chart_apply D v hs _ rfl,entries_mul]
  rw [Function.comp_apply,read]
  split_ifs <;> rfl

theorem short_apply (v : D.Point) (st : s ≠ t)
    (hs : s ≠ D.pivot v) (ht : t ≠ D.pivot v) :
    act (D.short s t v) (basis R s) = erase t (v.val ∘ read s) := by
  funext i
  rw [short,chart_apply D v hs _ (by simp [erase,ht.symm])]
  rcases eq_or_ne i s with rfl | hi
  · simp [erase,read,st]
  rcases eq_or_ne i t with rfl | hj
  · simp [erase,hi]
  · simp [erase,hi,hj,entries_mul,read]

theorem section_origin (s : Fin n) : D.sectionAt s D.origin = 1 := by
  have E : D.entries D.origin = 0 := by
    funext i
    simp [entries,origin,index_ne]
  simp [sectionAt,chart,E,D.coeff_zero,D.scale_one,scaleAt_one]
theorem short_away (v : D.Point) (st : s ≠ t)
    (hs : s ≠ D.pivot v) (ht : t ≠ D.pivot v) :
    D.short s t v ∈ away t := by
  have E (a : R) : elem s (D.pivot v) a ∈ away t := by
    rw [elem_eq hs]
    exact root_away _ _ st ht.symm
  have F (a : R) : elem (D.pivot v) s a ∈ away t := by
    rw [elem_eq hs.symm]
    exact root_away _ _ ht.symm st
  exact (away t).mul_mem ((away t).mul_mem (E _) (line_away st _))
    ((away t).mul_mem ((away t).mul_mem (F _) (E _)) (F _))

theorem section_agree (v : D.Point) (st : s ≠ t)
    (hs : s ≠ D.pivot v) (ht : t ≠ D.pivot v) :
    Agree t (D.sectionAt s v) (D.short s t v) := by
  have hf : elem s (D.pivot v) (-D.coeff v) ∈ away t := by
    rw [elem_eq hs]
    exact root_away _ _ st ht.symm
  apply Agree.mul _ (Agree.refl _ _) (normalizes_of_away
    ((away t).mul_mem hf (line_away st _)))
  exact (Agree.refl _ _).mul (line_agree st _) (normalizes_of_away hf)

theorem exchange_short [CharP R 2] (v : D.Point) (st : s ≠ t)
    (hs : s ≠ D.pivot v) (ht : t ≠ D.pivot v) :
    exchange st (D.short s t v) = D.short t s v := by
  simp only [short,chart,scaleAt,map_mul,exchange_line,elem_eq hs,elem_eq ht,
    elem_eq hs.symm,elem_eq ht.symm,exchange_row st hs ht,exchange_column st hs.symm ht.symm]
end Data


end
end ShortGroups.Stability
