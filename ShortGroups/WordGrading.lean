import ShortGroups.LongEntries
import ShortGroups.PowerWitness
import ShortGroups.Truncations

/-!
The degree map on the word algebra sends a letter a to aX.
Truncation at d kills exactly the sums of words of length at least d.
No choice of normal forms is involved.
-/
namespace ShortGroups.WordGrading
noncomputable section
open Transfer Span Span.Presentation PowerWitness Steinberg.Congruence
open Steinberg.Congruence.Offsets
open OAI.SourceBurnside.Kernel
open Polynomial
variable {A : Type} (T : Table A)

local instance baseChar : CharP (Base T) 2 := characteristic (base_preserves T)

theorem span (b : Base T) :
    ∃ s : Finset (ZMod (2^0) × List A), ∑ p ∈ s, value (letter T) p.2 = b := by
  obtain ⟨s,hs⟩ := Presentation.spanning (base_preserves T) b
  refine ⟨s,Eq.trans (Finset.sum_congr rfl ?_) hs⟩
  intro p _
  change _ = (1 : Base T) * _
  exact (one_mul _).symm

theorem on_letters {R : Type} [Ring R] (f g : Base T →+* R)
    (h : ∀ i, f (letter T i) = g (letter T i)) : f = g := by
  ext1 b
  obtain ⟨s,rfl⟩ := span T b
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [value,map_list_prod,List.map_map,Function.comp_def,h]

variable {T} {R : Type} [Ring R] [CharP R 2] {a : A → R}

def extend (h : Span.Rules T a) : Base T →+* R :=
  Presentation.lift h (z := fun _ => 0)
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    (fun _ _ hi => (Nat.not_lt_zero _ hi).elim)
    (fun c => by simp [mask,unrestricted]; exact one_mul _)

theorem extend_letter (h : Span.Rules T a) (i : A) : extend h (letter T i) = a i :=
  by unfold extend letter; rw [lift_letter]

variable (T)

theorem aug_rules : Span.Rules T (fun _ => (0 : ZMod 2)) where
  replace {u v} e := by
    have hu := (T.size e).1
    have hv := (T.size e).2.2
    cases u <;> cases v <;> simp_all
  zero {u} e := by
    have hu := (T.zero_size e).1
    cases u <;> simp_all

def aug := extend (aug_rules T)

def weighted (i : A) : Polynomial (Base T) := C (letter T i) * X

theorem weighted_word (w : List A) :
    (w.map (weighted T)).prod = C (value (letter T) w) * X ^ w.length := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,ih,List.length_cons,weighted,mul_assoc,←mul_assoc X,
      (commute_X _).eq,mul_assoc,←mul_assoc,pow_succ',value,value,List.map_cons,List.prod_cons,map_mul]

theorem weighted_rules : Span.Rules T (weighted T) where
  replace {u v} e := by
    rw [weighted_word,weighted_word,(T.size e).2.2]
    have h : value (letter T) u = value (letter T) v := (rules T unrestricted).replace e
    rw [h]
  zero {u} e := by
    have h : value (letter T) u = 0 := (rules T unrestricted).zero e
    rw [weighted_word,h,map_zero,zero_mul]

def degreeMap := extend (weighted_rules T)

theorem degree_word (w : List A) :
    degreeMap T (value (letter T) w) = C (value (letter T) w) * X ^ w.length := by
  rw [←weighted_word]
  simp only [value,degreeMap,map_list_prod,List.map_map,Function.comp_def,extend_letter]

theorem grading : Grading (aug T) (degreeMap T) := by
  constructor <;> apply on_letters <;> intro i <;>
    simp [degreeMap,aug,extend_letter,weighted,scalarEval,eval₂RingHom']

end
end ShortGroups.WordGrading
