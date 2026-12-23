import ShortGroups.PhaseProjection
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
Relocation by phases. A numerical change of basis and two faithful
subgroups compare a single copy of a root word with its offset-zero copy.
-/

namespace ShortGroups.Steinberg.Congruence.Offsets

open OAI.SourceBurnside OAI.SourceBurnside.Steinberg OAI.SourceBurnside.Kernel
open OddPhases

noncomputable section

variable {R : Type} [Ring R] {A : Type} {T : Transfer.Table A} {L n : ℕ}
    {a : A → R}

theorem collect_errors {I G : Type} [Group G] (H : Subgroup G) (f g : I → G) (w : List I)
    (diff : ∀ i ∈ w, f i * (g i)⁻¹ ∈ H)
    (norm : ∀ i ∈ w, ∀ h ∈ H, g i * h * (g i)⁻¹ ∈ H) :
    (w.map f).prod * (w.map g).prod⁻¹ ∈ H := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h := ih (fun j hj => diff j (List.mem_cons_of_mem _ hj))
      (fun j hj => norm j (List.mem_cons_of_mem _ hj))
    have e := H.mul_mem (diff i (List.mem_cons_self ..)) (norm i (List.mem_cons_self ..) _ h)
    simpa [mul_assoc] using e

theorem pad_kernel {z : St n R} (h : Elementary.representation z = 1) :
    Elementary.representation (padSteinberg z) = 1 := by
  rw [← MonoidHom.comp_apply,pad_representation,MonoidHom.comp_apply,h,map_one]

theorem two_spares {z : St n R} (h : Elementary.representation z = 1) :
    matrix (n+2) R (enlarge (show n ≤ n+2 by omega) z) = 1 := by
  rw [← Elementary.to_matrix,← enlarge_enlarge (Nat.le_succ n) (Nat.le_succ (n+1))]
  exact congrArg Units.val (pad_kernel (pad_kernel h))

theorem column_split (j s : Fin L) (c : R) :
    column j c = (∑ r ∈ Finset.univ.erase s, Matrix.single r j c) + Matrix.single s j c := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  ext i k
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · simp [column,OAI.SourceBurnside.single_apply]
  · intro l _ h
    simp [h]
  simp

theorem sum_mem {G : Type} [Group G] (H : Subgroup G) (e : St (n*L) R →* G)
    (p : Root n) (w : Finset (Fin L)) (j : Fin L) (c : R)
    (h : ∀ r ∈ w, e (x (blockPosition p (r,j)) c) ∈ H) :
    e (blockRoot p (∑ r ∈ w, Matrix.single r j c)) ∈ H := by
  induction w using Finset.induction_on with
  | empty => rw [Finset.sum_empty,blockRoot_zero,map_one]; exact H.one_mem
  | insert i w hi ih =>
    rw [Finset.sum_insert hi,blockRoot_add,blockRoot_single,map_mul]
    exact H.mul_mem (h i (Finset.mem_insert_self _ _))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

variable [NeZero L]

def label (q : Fin (n*L)) : ZMod L := ↑(finProdFinEquiv.symm q).2.val

theorem label_idx (i : Fin n) (s : ZMod L) : label (blockIndex i (idx s)) = s := by
  simp [label,blockIndex,idx]

variable (t : OddPhases.Phases (rulebook T) L)

def repeatedRoot (a : A → R) (p : Root n × List A) : St (n*L) R :=
  blockRoot p.1 (repeated t a p.2)

theorem allRows_eq (w : List (Root n × List A)) :
    allRows t a w = (w.map (repeatedRoot t a)).prod := by
  rw [allRows,Projection.liftWord,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  exact blockMap_x _ _

theorem root_error (ha : Span.Rules T a) (p : Root n × List A)
    (hp : 2*t.n + 2 ≤ p.2.length) :
    let e := enlarge (R:=R) (show n*L ≤ n*L+2 by omega)
    e (repeatedRoot t a p) * (e (term t.toLiteral a 0 p))⁻¹ ∈
      Cut.wrongRows t (label (n:=n)) a := by
  simp only [repeatedRoot,repeated,term,site,add_zero]
  rw [column_split _ (idx (t.start p.2)),blockRoot_add,blockRoot_single,
    map_mul,mul_inv_cancel_right]
  apply sum_mem
  intro r hr
  apply Cut.off_mem ha hp
  · have ne := (Finset.mem_erase.mp hr).1
    change t.start p.2 ≠ label (blockIndex p.1.row r)
    intro e
    apply ne
    rw [e]
    simp [idx,label,blockIndex,ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
  exact (label_idx _ _).symm

variable [CharP R 2]

theorem remove_rows (ha : Span.Rules T a) (ht : Cut.Tests T a)
    (w : List (Root n × List A)) (hw : ∀ p ∈ w, 2*t.n + 2 ≤ p.2.length)
    (h₁ : Elementary.representation (allRows t a w) = 1)
    (h₂ : Elementary.representation (relocated t.toLiteral a 0 w) = 1) :
    stable (allRows t a w) = stable (relocated t.toLiteral a 0 w) := by
  let e := enlarge (R:=R) (show n*L ≤ n*L+2 by omega)
  have he : e (allRows t a w) * (e (relocated t.toLiteral a 0 w))⁻¹ ∈
      Cut.wrongRows t (label (n:=n)) a := by
    rw [allRows_eq,relocated,map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply collect_errors
    · exact fun p hp => root_error t ha p (hw p hp)
    intro p hp g hg
    simp only [Function.comp_apply,term,site,add_zero]
    exact Cut.normalizes ha (p:=blockPosition p.1 (idx (t.start p.2),idx (t.finish p.2)))
      (by have := hw p hp; omega) (label_idx _ _).symm hg
  rw [← map_inv,← map_mul] at he
  have hm := two_spares (show Elementary.representation
      (allRows t a w * (relocated t.toLiteral a 0 w)⁻¹) = 1 by rw [map_mul,map_inv,h₁,h₂];simp)
  have h := Cut.faithful ha ht he hm
  have hs := congrArg stable h
  rw [map_one,stable_enlarge,map_mul,map_inv,mul_inv_eq_one] at hs
  exact hs

omit [NeZero L] [CharP R 2] in
theorem single_column (i j k : Fin L) (c d : R) :
    Matrix.single i j c * column k d = Matrix.single i k (c*d) := by
  ext r s
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · by_cases hr : i = r <;> by_cases hs : k = s <;>
      simp [column,hr,hs]
  · intro l _ h
    rw [OAI.SourceBurnside.single_apply,if_neg (fun e => h e.2.symm),zero_mul]
  simp

/-- Add the distinguished row to every other row. In characteristic two
this operation is its own inverse. -/
def shear (c : Fin L) (R : Type) [Ring R] : Mat L R :=
  1 + (column c 1 + Matrix.single c c 1)

theorem shear_sq (c : Fin L) : shear c R * shear c R = 1 := by
  have E : column c (1 : R) * Matrix.single c c 1 = column c 1 := by
    ext r s
    rw [Matrix.mul_apply,Finset.sum_eq_single c]
    · simp [OAI.SourceBurnside.single_apply,column]
    · intro l _ h
      simp [column,Ne.symm h]
    simp
  rw [shear,add_mul,one_mul,mul_add,mul_one,add_mul,mul_add,mul_add,column_mul,
    single_column,E,Matrix.single_mul_single_same,one_mul,CharTwo.add_self_eq_zero,
    CharTwo.add_self_eq_zero,add_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]

def shearUnits (c : Fin L) : (Mat L (ZMod 2))ˣ :=
  ⟨shear c _,shear c _,shear_sq _,shear_sq _⟩

omit [NeZero L] [CharP R 2] in
theorem shear_map [Algebra (ZMod 2) R] (c : Fin L) :
    (algebraMap (ZMod 2) R).mapMatrix (shear c (ZMod 2)) = shear c R := by
  rw [shear,map_add,map_add,map_one,shear]
  congr 2
  · ext i j
    by_cases h : c = j <;> simp [column,h]
  · ext i j
    by_cases hi : c = i <;> by_cases hj : c = j <;>
      simp [OAI.SourceBurnside.single_apply,hi,hj]

def firstRow (c j : Fin L) (b : R) : Mat L R :=
  (if j = c then 0 else Matrix.single c j b) + Matrix.single c c b

theorem shear_column (c j : Fin L) (b : R) :
    shear c R * column j b * shear c R = firstRow c j b := by
  rw [shear,add_mul,one_mul,add_mul _ _ (column j b),column_mul,single_column,one_mul,← add_assoc,
    CharTwo.add_self_eq_zero,zero_add,mul_add,mul_one,mul_add,single_column,mul_one,firstRow]
  by_cases h : j = c
  · subst j
    rw [if_pos rfl,Matrix.single_mul_single_same,mul_one,CharTwo.add_self_eq_zero,add_zero,zero_add]
  rw [if_neg h,Matrix.single_mul_single_of_ne _ _ _ _ h,add_zero]

variable [Algebra (ZMod 2) R]

theorem conj_column (c j : Fin L) (b : R) :
    coefficientConj (numericUnits (shearUnits c)) (column j b) = firstRow c j b := by
  change (algebraMap (ZMod 2) R).mapMatrix (shear c (ZMod 2)) * column j b *
    (algebraMap (ZMod 2) R).mapMatrix (shear c (ZMod 2)) = _
  rw [shear_map,shear_column]

def first (c : Fin L) (a : A → R) (p : Root n × List A) : St (n*L) R :=
  blockRoot p.1 (firstRow c (idx (t.finish p.2)) (value a p.2))

theorem basis (hn : 3 ≤ n) (c : Fin L) (w : List (Root n × List A))
    (h : Elementary.representation (Projection.liftWord (repeated t a) w) = 1) :
    stable (allRows t a w) = stable (w.map (first t c a)).prod ∧
    Elementary.representation (w.map (first t c a)).prod = 1 := by
  let P := numericUnits (R:=R) (shearUnits c)
  let u := Projection.liftWord (repeated t a) w
  have he : blockMap (OAI.SourceBurnside.Steinberg.map (coefficientConj P) u) =
      (w.map (first t c a)).prod := by
    simp only [u,Projection.liftWord,map_list_prod,List.map_map,Function.comp_def,map_x,
      blockMap_x,P,repeated,conj_column]
    rfl
  obtain ⟨b,hb⟩ := numerical_big_lift (R:=R) (n:=n) (shearUnits c)
  have hc := stable_basis_change hn P b hb u
  rw [he,map_mul,map_mul,map_inv,
    CommutatorCalculus.conj_of_commute (show Commute (padSteinberg b) (padSteinberg (blockMap u))
      from Subgroup.mem_center_iff.mp
        (stabilized_kernel_central _ (blockMap_kernel u h)) _)] at hc
  constructor
  · exact (stable_pad _).symm.trans ((congrArg stable hc).trans (stable_pad _))
  rw [← he]
  exact blockMap_kernel _ (Elementary.map_kernel _ _ h)

def plane (n : ℕ) (c : Fin L) : Finset (Fin (n*L)) :=
  Finset.univ.filter fun q => (finProdFinEquiv.symm q).2 = c

omit [CharP R 2] [Algebra (ZMod 2) R] [NeZero L] in
theorem in_plane (i : Fin n) (c : Fin L) : blockIndex i c ∈ plane n c := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Prod.snd (Equiv.symm_apply_apply _ _)⟩

omit [CharP R 2] [Algebra (ZMod 2) R] in
theorem strip_compare (c : Fin L) (w : List (Root n × List A))
    (h : Elementary.representation (w.map (first t c a)).prod = 1)
    (h₀ : Elementary.representation (word a w) = 1) :
    (w.map (first t c a)).prod = copyMap c (word a w) := by
  let H := plane n c
  have hd : Disjoint H Hᶜ := disjoint_compl_right
  have hm : (w.map (first t c a)).prod * (copyMap c (word a w))⁻¹ ∈ Strip H Hᶜ hd := by
    rw [word,map_list_prod,List.map_map]
    apply collect_errors
    · intro p _
      simp only [first,firstRow,blockRoot_add,blockRoot_single,Function.comp_apply,copyMap_x,
        mul_inv_cancel_right]
      by_cases e : idx (t.finish p.2) = c
      · rw [if_pos e,blockRoot_zero]; exact Subgroup.one_mem _
      rw [if_neg e,blockRoot_single]
      have hcol : blockIndex p.1.col (idx (t.finish p.2)) ∈ Hᶜ := by
        apply Finset.mem_compl.mpr
        intro h
        have h' := (Finset.mem_filter.mp h).2
        rw [blockIndex,Equiv.symm_apply_apply] at h'
        exact e h'
      exact Subgroup.subset_closure ⟨(⟨_,in_plane p.1.row c⟩,⟨_,hcol⟩),value a p.2,rfl⟩
    intro p _ z hz
    exact left_conjugate_strip H Hᶜ hd (blockPosition p.1 (c,c)) (in_plane ..)
      (in_plane ..) (value a p.2) hz
  apply mul_inv_eq_one.mp
  apply strip_faithful _ _ _ hm
  rw [map_mul,map_inv,h,copy_kernel c _ h₀,inv_one,mul_one]

theorem relocate (hn : 3 ≤ n) (ha : Span.Rules T a) (ht : Cut.Tests T a) :
    Relocation n t a := by
  refine ⟨2*t.n + 2,by omega,?_⟩
  intro w hw h
  have len (p) (hp : p ∈ w) : t.n ≤ p.2.length := by have := hw p hp; omega
  have hr := (repeated_projection t ha).kernel ha ht w len h
  have hm : Elementary.representation (relocated t.toLiteral a 0 w) = 1 := by
    rw [← marked_word]
    exact blockMap_kernel _ ((marked_projection t ha).kernel ha ht w len h)
  refine ⟨hm,?_⟩
  let c : Fin L := ⟨0,NeZero.pos L⟩
  obtain ⟨hb,hk⟩ := basis t hn c w hr
  rw [← remove_rows t ha ht w hw (blockMap_kernel _ hr) hm,hb,strip_compare t c w hk h,
    ← stable_pad,stable_copy_to_standard hn (NeZero.pos L) c _ h,stable_pad]
  exact stable_enlarge (Nat.le_mul_of_pos_right _ (NeZero.pos L)) _

omit [NeZero L] in
theorem oddComparison (hn : 3 ≤ n) (ha : Span.Rules T a) (ht : Cut.Tests T a)
    (grade : R →+* Polynomial R)
    (hg : ∀ w, grade (value a w) = Polynomial.C (value a w) * Polynomial.X ^ w.length)
    {Q : ℕ → Type} [∀ i, Ring (Q i)] (tr : ∀ i, R →+* Q i)
    (htr : ∀ i, Truncates a i (tr i))
    (phases : ∀ N, ∃ L, N < L ∧ Odd L ∧ Nonempty (OddPhases.Phases (rulebook T) L))
    (f : R →+* ZMod 2) : OddComparison n f grade tr :=
  odd_of_relocation hn ha grade hg tr htr phases
    (fun _ _ t => relocate t (hn.trans (Nat.le_succ n)) ha ht) f

end
end ShortGroups.Steinberg.Congruence.Offsets
