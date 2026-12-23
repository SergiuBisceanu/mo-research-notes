import ShortGroups.WordGrading

/-!
The degree filtration is a two-sided ideal filtration. A word of degree
j can be detected in the (j+1)st finite quotient, as can any nonzero
sum of words of that degree.
-/
namespace ShortGroups.WordGrading
noncomputable section
open Transfer PowerWitness Steinberg.Congruence Steinberg.Congruence.Offsets
open Polynomial
variable {A : Type} (T : Table A)

def High (d : ℕ) (b : Base T) : Prop :=
  ∃ u : List (List A), (∀ w ∈ u, d ≤ w.length) ∧ (u.map (value (letter T))).sum = b

variable {T} {d : ℕ} {x y : Base T}

theorem high_zero : High T d 0 := ⟨[],by simp, rfl⟩
theorem High.add (h : High T d x) (g : High T d y) : High T d (x+y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  refine ⟨u++v,fun w hw => ?_,by rw [List.map_append,List.sum_append]⟩
  exact (List.mem_append.mp hw).elim (hu w) (hv w)

theorem High.left (h : High T d y) (u : List A) : High T d (value (letter T) u * y) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨v.map (u ++ ·),?_,?_⟩
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    rw [List.length_append]
    exact (hv _ hr).trans (Nat.le_add_left _ _)
  · rw [←List.sum_map_mul_left]
    simp only [List.map_map,Function.comp_def,value,List.map_append,List.prod_append]

theorem High.right (h : High T d x) (u : List A) : High T d (x * value (letter T) u) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨v.map (· ++ u),?_,?_⟩
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    rw [List.length_append]
    exact (hv _ hr).trans (Nat.le_add_right _ _)
  · rw [←List.sum_map_mul_right]
    simp only [List.map_map,Function.comp_def,value,List.map_append,List.prod_append]

theorem high_sum {ι : Type} {s : Finset ι} {f : ι → Base T} (h : ∀ i, High T d (f i)) :
    High T d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact high_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (T d)
def high : TwoSidedIdeal (Base T) := by
  letI := Span.Presentation.characteristic (base_preserves T)
  refine TwoSidedIdeal.mk' {x | High T d x} high_zero (fun h g => High.add h g) ?_ ?_ ?_
  · intro x hx
    rw [CharTwo.neg_eq]
    exact hx
  · intro x y hy
    obtain ⟨s,rfl⟩ := span T x
    rw [Finset.sum_mul]
    exact high_sum fun i => High.left hy i.2
  · intro x y hx
    obtain ⟨s,rfl⟩ := span T y
    rw [Finset.mul_sum]
    exact high_sum fun i => High.right hx i.2

abbrev Trunc := (high T d).ringCon.Quotient
def cut : Base T →+* Trunc T d := (high T d).ringCon.mk'

theorem cut_zero (b : Base T) : cut T d b = 0 ↔ High T d b := by
  refine ((high T d).ringCon.eq (a := b) (b := 0)).trans ?_
  rw [TwoSidedIdeal.rel_iff,sub_zero,high,TwoSidedIdeal.mem_mk']
  rfl

theorem truncates : Truncates (letter T) d (cut T d) where
  onto b := Quotient.exists_rep b
  kill w h := (cut_zero T d _).mpr ⟨[w],by simpa using h, by simp⟩
  expand b h := (cut_zero T d b).mp h

instance [Finite A] : Finite (Trunc T d) := by
  let a := cut T d ∘ letter T
  apply finite_span (fun _ : ZMod (2^0) => 1) a _ d
  · intro p h
    by_contra! h'
    apply h
    have e := (truncates T d).kill p.2 h'.le
    simp only [value,map_list_prod,List.map_map] at e
    rw [term,one_mul]
    exact e
  · intro b
    obtain ⟨r,rfl⟩ := (truncates T d).onto b
    obtain ⟨s,rfl⟩ := span T r
    refine ⟨s,?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [value,term,one_mul,map_list_prod,List.map_map,a]

theorem low_coeff (b : Base T) (h : cut T d b = 0) (j : ℕ) (hj : j < d) :
    (degreeMap T b).coeff j = 0 := by
  obtain ⟨u,hu,rfl⟩ := (cut_zero T d b).mp h
  clear h
  induction u with
  | nil => simp
  | cons w u ih =>
    rw [List.map_cons,List.sum_cons,map_add,coeff_add,degree_word,coeff_C_mul_X_pow,
      if_neg (hj.trans_le (hu w (by simp))).ne,zero_add]
    exact ih fun r hr => hu r (List.mem_cons_of_mem _ hr)

theorem separated (b : Base T) (h : ∀ i, cut T i b = 0) : b = 0 := by
  have e : degreeMap T b = 0 := by
    ext j
    rw [coeff_zero]
    exact low_coeff T (j+1) b (h _) j j.lt_succ_self
  have eq := DFunLike.congr_fun (grading T).atOne b
  rw [RingHom.comp_apply,e,map_zero,RingHom.id_apply] at eq
  exact eq.symm

end
end ShortGroups.WordGrading
