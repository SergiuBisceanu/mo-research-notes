import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.Basic

namespace ShortGroups

variable {G : Type*} [Group G]

/-- A finite conjugation-invariant set of torsion generators generates a finite group. -/
theorem finite_of_normal_torsion (X : Set G) (fin : X.Finite)
    (normal : ∀ g : G, ∀ x ∈ X, g * x * g⁻¹ ∈ X)
    (torsion : ∀ x ∈ X, IsOfFinOrder x) (gen : Subgroup.closure X = ⊤) : Finite G := by
  classical
  letI := fin.fintype
  letI : BEq X := instBEqOfDecidableEq
  let val (w : List X) := (w.map (fun x => x.val)).prod
  have words (g : G) : ∃ w, val w = g := by
    have hg : g ∈ (Subgroup.closure X).toSubmonoid := by simp [gen]
    rw [Subgroup.closure_toSubmonoid] at hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨[⟨x,hx⟩],by simp [val]⟩
      · change x⁻¹ ∈ X at hx
        have pos := (torsion _ hx).orderOf_pos
        refine ⟨List.replicate (orderOf x⁻¹ - 1) ⟨x⁻¹,hx⟩, ?_⟩
        simp only [val, List.map_replicate, List.prod_replicate]
        apply mul_right_cancel (b := x⁻¹)
        rw [← pow_succ, Nat.sub_add_cancel pos, pow_orderOf_eq_one, mul_inv_cancel]
    | one => exact ⟨[],rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u ++ v,by simp [val]⟩
  -- Move every occurrence of x to the front, conjugating the other letters.
  have slide (x : X) (w : List X) : ∃ v, val w = x.val ^ w.count x * val v ∧
      w.length = w.count x + v.length := by
    induction w with
    | nil => exact ⟨[],by simp⟩
    | cons y w ih =>
      obtain ⟨v,eq,len⟩ := ih
      have step : val (y :: w) = y.val * val w := rfl
      by_cases h : y = x
      · subst y
        exact ⟨v,by rw [step,eq,List.count_cons_self,pow_succ',mul_assoc],
          by rw [List.length_cons,List.count_cons_self]; omega⟩
      · let a := x.val ^ w.count x
        let z : X := ⟨a⁻¹ * y.val * a, by simpa using normal a⁻¹ _ y.property⟩
        refine ⟨z :: v, ?_, by rw [List.count_cons_of_ne h,List.length_cons,List.length_cons]; omega⟩
        rw [step,eq,List.count_cons_of_ne h]
        change y.val * (a * val v) = a * (a⁻¹ * y.val * a * val v)
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  -- In a shortest representative every letter occurs fewer times than its order.
  apply Set.finite_univ_iff.mp
  refine ((List.finite_length_le X (∑ x : X, orderOf x.val)).image val).subset ?_
  intro g _
  have exists_len : ∃ n, ∃ w, val w = g ∧ w.length = n := by
    obtain ⟨w, hw⟩ := words g
    exact ⟨_,w,hw,rfl⟩
  obtain ⟨w,hw,minimal⟩ := Nat.find_spec exists_len
  have bound (x : X) : w.count x < orderOf x.val := by
    obtain ⟨v,he,len⟩ := slide x w
    let m := w.count x % orderOf x.val
    have lt : m < orderOf x.val := Nat.mod_lt _ (torsion _ x.property).orderOf_pos
    have short : val (List.replicate m x ++ v) = g := by
      rw [← hw, he]
      simp [val,m,pow_mod_orderOf]
    have := Nat.find_min' exists_len ⟨_,short,rfl⟩
    rw [List.length_append,List.length_replicate] at this
    omega
  refine ⟨w, ?_, hw⟩
  change w.length ≤ _
  rw [← List.sum_toFinset_count_eq_length]
  exact (Finset.sum_le_sum (fun x _ => (bound x).le)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

end ShortGroups
