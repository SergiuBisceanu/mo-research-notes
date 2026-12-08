import MOResearchNotes.SixProductsStabilizers
import MOResearchNotes.SixProductsCounts

/-! The finite chamber sum, with each point weighted by its actual stabilizer. -/
namespace MOResearchNotes.SixProducts.Groups

open Finset

abbrev Box (n k : ℕ) := Fin k → Fin (n+1)

def boxPoint {n : ℕ} (a : Box n 4) : Point := fun i => (a i : ℕ)

private def weight : ℕ → ℕ
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | _ => 0

private def wordValue (n : ℕ) : (k : ℕ) → Box n k → ℕ → CountState
  | 0, _, z, h, e => weight z * accepts n h e
  | k+1, x, z, h, e =>
    let a := (x 0).val
    wordValue n k (Fin.tail x) (z + if a=0 then 1 else 0) (h+a) (e+h*a)

private def weightedWords (n : ℕ) : ℕ → ℕ → CountState
  | 0, z => fun h e => weight z * accepts n h e
  | k+1, z => weightedWords n k (z+1) + prefixPositive n (weightedWords n k z)

private theorem sum_wordValue (n k z h e : ℕ) :
    ∑ x : Box n k, wordValue n k x z h e = weightedWords n k z h e := by
  induction k generalizing z h e with
  | zero => simp [wordValue, weightedWords]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin (n+1))).sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    have tail (a : Fin (n+1)) (b : Box n k) :
        Fin.tail ((Fin.consEquiv (fun _ : Fin (k+1) => Fin (n+1))) (a,b)) = b := by
      funext i
      rfl
    simp only [wordValue, Fin.consEquiv_apply, Fin.cons_zero, tail, Fin.val_zero,
      if_true, Nat.add_zero, Nat.mul_zero, Fin.val_succ, Nat.succ_ne_zero, if_false, ih,
      weightedWords, Pi.add_apply, prefixPositive]
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simpa [Nat.add_comm 1] using congrArg (weightedWords n k (z+1) h e + ·)
      (Fin.sum_univ_eq_sum_range (fun a => weightedWords n k z (h+(a+1)) (e+h*(a+1))) n)

private theorem weightedWords_four (n : ℕ) :
    weightedWords n 4 0 0 0 = chamberSix n := by
  unfold chamberSix
  simp only [weightedWords, weight, stratum]
  simp only [prefixPositive_add, prefixPositive_mul, Pi.add_apply]
  omega

private theorem boxes_weight (n : ℕ) (x : Box n 4) :
    wordValue n 4 x 0 0 0 =
      if products (boxPoint x) = n then weight (zeroFaces (boxPoint x)).card else 0 := by
  have hd : products (boxPoint x) = ((x 0).val*(x 1).val+(x 0).val*(x 2).val+
      (x 1).val*(x 2).val+(x 0).val*(x 3).val+(x 1).val*(x 3).val+(x 2).val*(x 3).val : ℕ) := by
    simp [products,boxPoint]; ring
  simp only [wordValue, Fin.tail, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.add_mul,
    accepts, zeroFaces, Finset.card_filter, Fin.sum_univ_four, boxPoint, hd, Nat.cast_inj,
    Nat.cast_eq_zero]
  simp only [mul_ite, mul_one, mul_zero, Nat.add_assoc]
  rfl

/-- The box is exhaustive for the reduced forms of positive determinant. -/
theorem chamber_point_in_box {x : Point} {n : ℕ} (hc : Chamber x) (hp : products x = n)
    (hn : 0 < n) : ∃! a : Box n 4, boxPoint a = x := by
  have back (i : Fin 4) : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (hc i)
  have he : (x 0).toNat*(x 1).toNat+(x 0).toNat*(x 2).toNat+(x 1).toNat*(x 2).toNat+
      (x 0).toNat*(x 3).toNat+(x 1).toNat*(x 3).toNat+(x 2).toNat*(x 3).toNat = n := by
    zify
    simp only [back]
    unfold products at hp
    linarith
  obtain ⟨ha,hb,hc',hd⟩ := coordinate_bounds hn he
  have bounds (i : Fin 4) : (x i).toNat < n+1 := by
    fin_cases i <;> dsimp <;> omega
  refine ⟨fun i => ⟨_,bounds i⟩,funext back,?_⟩
  intro b he
  funext i
  apply Fin.ext
  change (b i).val = (x i).toNat
  have h : ((b i).val : ℤ) = ((x i).toNat : ℤ) := (congrFun he i).trans (back i).symm
  exact_mod_cast h

private theorem chamber_forward {x : Point} {n : ℕ} (hc : Chamber x) (hp : products x = n)
    (hn : 0 < n) : Forward x := by
  refine ⟨?_, by omega⟩
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  by_contra! h
  unfold height at h
  have ha : x 0 = 0 := by omega
  have hb : x 1 = 0 := by omega
  have hd : x 2 = 0 := by omega
  simp [products, ha, hb, hd] at hp
  omega

abbrev Reduced (n : ℕ) := {a : Box n 4 // products (boxPoint a) = n}

theorem reduced_forward {n : ℕ} (hn : 0 < n) (a : Reduced n) : Forward (boxPoint a.val) :=
  chamber_forward (fun _ => by simp [boxPoint]) a.property hn

private theorem at_most_two_zeros {x : Point} (hf : Forward x) : (zeroFaces x).card ≤ 2 := by
  have hp := hf.2
  simp only [zeroFaces, Finset.card_filter, Fin.sum_univ_four]
  by_cases a : x 0 = 0 <;> by_cases b : x 1 = 0 <;> by_cases c : x 2 = 0 <;>
    by_cases d : x 3 = 0 <;> simp_all [products]

/-- Six times the sum over the actual reduced integral forms of determinant n. -/
theorem chamberSix_eq_stabilizer_sum (n : ℕ) (hn : 0 < n) :
    (chamberSix n : ℚ) = 6 * ∑ a : Reduced n, 1 / (Nat.card (chamberStabilizer (boxPoint a.val)) : ℚ) := by
  classical
  have enum : chamberSix n = ∑ a : Reduced n, weight (zeroFaces (boxPoint a.val)).card := by
    rw [← weightedWords_four, ← sum_wordValue]
    simp_rw [boxes_weight]
    rw [← Finset.sum_filter]
    apply Finset.sum_subtype
    simp
  rw [enum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [chamber_stabilizer_order (reduced_forward hn a) (fun _ => by simp [boxPoint])]
  have hz := at_most_two_zeros (reduced_forward hn a)
  generalize (zeroFaces (boxPoint a.val)).card = k at hz ⊢
  interval_cases k <;> norm_num [weight]

end MOResearchNotes.SixProducts.Groups
