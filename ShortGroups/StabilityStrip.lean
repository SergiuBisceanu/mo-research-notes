import ShortGroups.Vendor.Steinberg.BlockEmbeddings
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two

/-!
A single row strip is detected by its matrix. We use this to compare
lifts obtained by omitting different coordinates.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

abbrev St := Steinberg

def mat (g : St n R) := (Elementary.representation g).val

@[simp] theorem mat_one : mat (1 : St n R) = 1 := by simp [mat]
theorem mat_mul (g h : St n R) : mat (g*h) = mat g * mat h := by simp [mat]
theorem mat_root (p : Root n) (a : R) : mat (x p a) = 1 + Matrix.single p.row p.col a := by
  simp [mat]

def act (g : St n R) (v : Fin n → R) := mat g *ᵥ v
@[simp] theorem act_one (v : Fin n → R) : act (1 : St n R) v = v := by simp [act]
theorem act_mul (g h : St n R) (v : Fin n → R) : act (g*h) v = act g (act h v) := by
  rw [act,act,act,mat_mul,Matrix.mulVec_mulVec]

theorem act_root (p : Root n) (a : R) (v : Fin n → R) (i : Fin n) :
    act (x p a) v i = v i + if i = p.row then a * v p.col else 0 := by
  rw [act,mat_root,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec,Pi.add_apply]
  rcases eq_or_ne i p.row with rfl | h
  · simp
  · simp [h]

def basis (R : Type) [Ring R] (s : Fin n) : Fin n → R := Pi.single s 1

@[simp] theorem basis_apply (s i : Fin n) : basis R s i = if i = s then 1 else 0 := by
  simp [basis,Pi.single_apply]

theorem act_basis (g : St n R) (s i : Fin n) : act g (basis R s) i = mat g i s := by
  simp [act,basis,Matrix.mulVec,dotProduct,Pi.single_apply]

def Fix (s : Fin n) (g : St n R) : Prop := act g (basis R s) = basis R s

variable {s t : Fin n} {g h : St n R}

theorem Fix.col (hg : Fix s g) (i : Fin n) :
    mat g i s = (1 : Matrix (Fin n) (Fin n) R) i s := by
  rw [←act_basis,hg,basis_apply,Matrix.one_apply]

theorem Fix.mul (hg : Fix s g) (hh : Fix s h) : Fix s (g*h) := by
  unfold Fix at *
  rw [act_mul,hh,hg]

theorem Fix.inv (hg : Fix s g) : Fix s g⁻¹ := by
  unfold Fix at *
  calc
    _ = act g⁻¹ (act g (basis R s)) := by rw [hg]
    _ = _ := by rw [←act_mul,inv_mul_cancel,act_one]

theorem away_row (hg : g ∈ away s) : Elementary.representation g ∈ rowFixed s := by
  have H : away (R := R) s ≤ (rowFixed s).comap Elementary.representation := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨p,a,hp,_,rfl⟩
    exact root_rowFixed s p hp a
  exact H hg

theorem away_fix (hg : g ∈ away s) : Fix s g := by
  induction hg using Subgroup.closure_induction with
  | one => exact act_one _
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv
  | mem _ ha =>
    obtain ⟨p,a,_,hp,rfl⟩ := ha
    unfold Fix
    funext i
    simp [act_root,hp]

theorem root_away (p : Root n) (a : R) (i : p.row ≠ s) (j : p.col ≠ s) : x p a ∈ away s :=
  Subgroup.subset_closure ⟨p,a,i,j,rfl⟩

theorem row_fixed_else (hg : g ∈ rowStrip t) (hst : s ≠ t) :
    Elementary.representation g ∈ rowFixed s := by
  have H : rowStrip (R := R) t ≤ (rowFixed s).comap Elementary.representation := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,a,rfl⟩
    exact root_rowFixed _ _ ((Finset.mem_singleton.mp hi).symm ▸ hst.symm) a
  exact H hg

variable {A B : Finset (Fin n)}

theorem rect_in (d : Disjoint A B) (v : RectIndex A B → Multiplicative R)
    {H : Subgroup (St n R)}
    (h : ∀ i, x (rectPosition A B d i) (v i).toAdd ∈ H) :
    rectRoot A B d v ∈ H := by
  classical
  have P (u : Finset (RectIndex A B)) :
      rectRoot A B d (∏ i ∈ u, Pi.mulSingle i (v i)) ∈ H := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      rw [Finset.prod_insert hi,map_mul]
      apply H.mul_mem _ ih
      rw [show v i = Multiplicative.ofAdd (v i).toAdd from rfl,rectRoot_single]
      exact h i
  simpa only [Finset.univ_prod_mulSingle] using P Finset.univ

theorem rect_mat (d : Disjoint A B) (v : RectIndex A B → Multiplicative R) :
    mat (rectRoot A B d v) = 1 + rectMatrix A B v := by
  unfold mat
  rw [←MonoidHom.comp_apply,representation_rectRoot]
  rfl

def row (s : Fin n) (r : Fin n → R) : St n R :=
  rectRoot {s} (awayCoordinates s) (away_disjoint s).symm
    (fun p => Multiplicative.ofAdd (r p.2.val))

theorem row_mem (s : Fin n) (r : Fin n → R) : row s r ∈ rowStrip s := by
  apply rect_in
  intro i
  exact Subgroup.subset_closure ⟨i,_,rfl⟩

theorem row_away (hst : s ≠ t) {r : Fin n → R} (h : r t = 0) : row s r ∈ away t := by
  apply rect_in
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have he := Finset.mem_singleton.mp hi
  by_cases ej : j = t
  · have c : (Multiplicative.ofAdd (r j)).toAdd = 0 := ej ▸ h
    rw [c,x_zero]
    exact (away t).one_mem
  · exact root_away _ _ (he ▸ hst) ej

theorem row_at (s : Fin n) {r : Fin n → R} (h : r s = 1) (j : Fin n) :
    mat (row s r) s j = r j := by
  unfold row
  rw [rect_mat]
  by_cases e : j = s
  · subst j
    simp [rectMatrix,awayCoordinates,h]
  · simp [rectMatrix,awayCoordinates,e,Ne.symm e]

theorem row_one (hg : g ∈ rowStrip s) (hf : Elementary.representation g ∈ rowFixed s) :
    g = 1 :=
  strip_eq_one_of_rows _ _ _ hg (fun _ hi => (Finset.mem_singleton.mp hi).symm ▸ hf)

theorem row_eq (hg : g ∈ rowStrip s) (hh : h ∈ rowStrip s)
    (e : ∀ j, mat g s j = mat h s j) : g = h := by
  apply mul_inv_eq_one.mp
  apply row_one ((rowStrip s).mul_mem hg ((rowStrip s).inv_mem hh))
  intro j
  change mat (g*h⁻¹) s j = _
  rw [mat_mul]
  have he : (mat g * mat h⁻¹) s j = (mat h * mat h⁻¹) s j := by
    simp only [Matrix.mul_apply,e]
  rw [he,←mat_mul,mul_inv_cancel,mat_one]

theorem row_self (hg : g ∈ rowStrip s) : Fix s g := by
  induction hg using Subgroup.closure_induction with
  | one => exact act_one _
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv
  | mem _ ha =>
    obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,a,rfl⟩ := ha
    have e : j ≠ s := by simpa [awayCoordinates] using hj
    unfold Fix
    funext l
    simp [act_root,rectPosition,e]

theorem row_away_of_fix (hg : g ∈ rowStrip s) (hst : s ≠ t) (hf : Fix t g) :
    g ∈ away t := by
  have hs : mat g s s = 1 := by rw [(row_self hg).col,Matrix.one_apply_eq]
  have ht : mat g s t = 0 := by rw [hf.col,Matrix.one_apply_ne hst]
  have e : row s (mat g s) = g := row_eq (row_mem _ _) hg (row_at s hs)
  rw [←e]
  exact row_away hst ht

theorem row_clear (hst : s ≠ t) (hg : g ∈ away t) (hf : Fix s g) :
    ∃ r : St n R, r ∈ rowStrip s ∧ r ∈ away t ∧
      Elementary.representation (r*g) ∈ rowFixed s := by
  let v := mat g⁻¹ s
  have hs : v s = 1 := by rw [show v s = mat g⁻¹ s s from rfl,hf.inv.col,Matrix.one_apply_eq]
  have ht : v t = 0 := by
    change mat g⁻¹ s t = 0
    rw [(away_fix hg).inv.col,Matrix.one_apply_ne hst]
  refine ⟨row s v,row_mem _ _,row_away hst ht,?_⟩
  intro j
  change mat (row s v * g) s j = _
  rw [mat_mul]
  have he : (mat (row s v) * mat g) s j = (mat g⁻¹ * mat g) s j := by
    simp only [Matrix.mul_apply,row_at s hs,v]
  rw [he,←mat_mul,inv_mul_cancel,mat_one]

theorem matrix_commute (hst : s ≠ t) (hc : Fix s g)
    (hr : Elementary.representation g ∈ rowFixed t) (a : R) :
    Commute (Elementary.representation g) (Elementary.representation (x ⟨s,t,hst⟩ a)) := by
  rw [commute_iff_eq]
  apply Units.ext
  change mat g * mat (x ⟨s,t,hst⟩ a) = mat (x ⟨s,t,hst⟩ a) * mat g
  rw [mat_root,mul_add,mul_one,add_mul,one_mul]
  congr 1
  change mat g * Matrix.single s t a = Matrix.single s t a * mat g
  have e (j) : mat g t j = (1 : Matrix (Fin n) (Fin n) R) t j := hr j
  ext i j
  rcases eq_or_ne i s with rfl | hi <;> rcases eq_or_ne j t with rfl | hj
  · rw [Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,hc.col,e]
    simp
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,Matrix.single_mul_apply_same,e,
      Matrix.one_apply_ne hj.symm,mul_zero]
  · rw [Matrix.mul_single_apply_same,hc.col,Matrix.one_apply_ne hi,zero_mul,
      Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]

theorem column_commute (hst : s ≠ t) (hg : g ∈ away t) (hc : Fix s g) (a : R) :
    Commute g (x ⟨s,t,hst⟩ a) := by
  let b := x ⟨s,t,hst⟩ a
  have hb : b ∈ columnStrip t := column_root_mem _ _ hst _
  have he := (Subgroup.mem_normalizer_iff.mp (away_le_column_normalizer t hg) b).mp hb
  have hm := matrix_commute hst hc (away_row hg) a
  have hv : Elementary.representation (g*b*g⁻¹*b⁻¹) = 1 := by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hm.eq,mul_inv_cancel_right,mul_inv_cancel]
  have h := strip_faithful _ _ _ ((columnStrip t).mul_mem he ((columnStrip t).inv_mem hb)) hv
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

theorem row_commute (hst : s ≠ t) (hg : g ∈ away t)
    (hr : Elementary.representation g ∈ rowFixed s) (a : R) :
    Commute g (x ⟨t,s,hst.symm⟩ a) := by
  let b := x ⟨t,s,hst.symm⟩ a
  have hb : b ∈ rowStrip t := row_root_mem _ _ hst.symm _
  have he := (Subgroup.mem_normalizer_iff.mp (away_le_row_normalizer t hg) b).mp hb
  have hm := matrix_commute hst.symm (away_fix hg) hr a
  have hv : Elementary.representation (g*b*g⁻¹*b⁻¹) = 1 := by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hm.eq,mul_inv_cancel_right,mul_inv_cancel]
  have h := strip_faithful _ _ _ ((rowStrip t).mul_mem he ((rowStrip t).inv_mem hb)) hv
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)


end
end ShortGroups.Stability
