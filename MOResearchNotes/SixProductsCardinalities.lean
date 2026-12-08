import MOResearchNotes.SixProductsCounts
import MOResearchNotes.SixProductsValues

/-! The two counting functions as cardinalities of sets of ordered quadruples. -/
namespace MOResearchNotes.SixProducts

open Finset SixProductsValues

def detNat (u : Quad) : ℕ :=
  let (a,b,c,d) := u
  a*b+a*c+b*c+a*d+b*d+c*d

private def box (l n : ℕ) : Finset Quad :=
  (Icc l n) ×ˢ ((Icc l n) ×ˢ ((Icc l n) ×ˢ Icc l n))

private theorem box_card (l n : ℕ) :
    ((box l n).filter (fun u => detNat u=n)).card =
    ∑ a ∈ Icc l n, ∑ b ∈ Icc l n, ∑ c ∈ Icc l n, ∑ d ∈ Icc l n,
      if a*b+a*c+b*c+a*d+b*d+c*d=n then 1 else 0 := by
  simp only [Finset.card_filter,box,Finset.sum_product,detNat]

theorem solutions_card (n : ℕ) (hn : 0<n) :
    (solutions n).card = positiveCount n 4 n := by
  rw [quaternary_expansion,← box_card]
  congr 1
  ext ⟨a,b,c,d⟩
  simp only [mem_solutions,Represents,box,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,detNat]
  have eq : a*b+(a+b)*c+(a+b+c)*d = a*b+a*c+b*c+a*d+b*d+c*d := by ring
  rw [eq]
  constructor
  · rintro ⟨ha,hb,hc,hd,h⟩
    obtain ⟨am,bm,cm,dm⟩ := coordinate_bounds hn h
    exact ⟨⟨⟨ha,am⟩,⟨hb,bm⟩,⟨hc,cm⟩,hd,dm⟩,h⟩
  · tauto

private theorem allWords_succ (n k : ℕ) (f : CountState) (h e : ℕ) :
    allWords n (k+1) f h e =
      ∑ a ∈ Icc 0 n, allWords n k f (h+a) (e+h*a) := by
  have split : Icc 0 n = insert 0 (Icc 1 n) := by ext a; simp; omega
  rw [split,Finset.sum_insert (by simp)]
  simp [allWords,prefixPositive]

/-- Every solution in nonnegative integers, with no bound in the type. -/
abbrev NonnegativeSolutions (n : ℕ) := {u : Quad // detNat u = n}

theorem nonnegative_solutions_card (n : ℕ) (hn : 0<n) :
    Nat.card (NonnegativeSolutions n) = closedCount n := by
  have eq : {u : Quad | detNat u = n} = ((box 0 n).filter (fun u => detNat u=n) : Set Quad) := by
    ext ⟨a,b,c,d⟩
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,box,Finset.mem_product,Finset.mem_Icc,
      Nat.zero_le,true_and,detNat]
    exact ⟨fun h => ⟨coordinate_bounds hn h,h⟩,And.right⟩
  change Nat.card {u : Quad | detNat u=n} = _
  rw [eq]
  change Nat.card {u // u ∈ (box 0 n).filter (fun u => detNat u=n)} = _
  rw [Nat.card_eq_finsetCard,box_card]
  simp only [closedCount, allWords_succ]
  simp only [allWords, accepts, Nat.zero_add,Nat.zero_mul, Nat.add_mul,Nat.add_assoc]

end MOResearchNotes.SixProducts
