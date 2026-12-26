import Gauss.ThetaDefs

/-! Centering three binomial exponents produces the integral hexagonal
norm form on the plane where the three indices sum to 3k. -/

namespace Gauss.Products.Theta

private theorem twice_choose (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ)^2 - n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

theorem Q_cast (x : ℤ × ℤ) :
    (Q x : ℤ) = x.1^2 + x.1*x.2 + x.2^2 := by
  rw [Q, Int.toNat_of_nonneg]
  nlinarith [sq_nonneg x.1, sq_nonneg x.2, sq_nonneg (x.1+x.2)]

theorem center_choose {k i j : ℕ} (h : i+j ≤ 3*k) :
    i.choose 2 + (j.choose 2 + (3*k-i-j).choose 2) =
      3 * k.choose 2 + Q ((i:ℤ)-k, (j:ℤ)-k) := by
  have ht := twice_choose (3*k-i-j)
  rw [Nat.cast_sub (by omega : j ≤ 3*k-i), Nat.cast_sub (by omega : i ≤ 3*k),
    Nat.cast_mul, Nat.cast_ofNat] at ht
  apply Int.ofNat_inj.mp
  push_cast
  rw [Q_cast]
  dsimp only
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination twice_choose i + twice_choose j + ht - 3 * twice_choose k

open Finset in
/-- The finite triangle translated by (−k,−k) contains the hexagonal
support of the three centered Gaussian coefficients. -/
theorem center_reindex {k : ℕ} (f : ℤ × ℤ → ℂ)
    (hs : ∀ x, f x ≠ 0 → |x.1| ≤ k ∧ |x.2| ≤ k ∧ |x.1+x.2| ≤ k) :
    (∑ i ∈ range (3*k+1), ∑ j ∈ range (3*k-i+1), f ((i:ℤ)-k,(j:ℤ)-k)) =
      ∑' x, f x := by
  let g : (Σ _ : ℕ, ℕ) → ℤ × ℤ := fun p => ((p.1:ℤ)-k,(p.2:ℤ)-k)
  have hg : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    simp only [g,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ : i = u ∧ j = v := by omega
    rfl
  have hr : Function.support f ⊆ Set.range g := by
    rintro ⟨m,n⟩ h
    have ht := hs (m,n) h
    simp only [abs_le] at ht
    refine ⟨⟨(m+k).toNat,(n+k).toNat⟩, ?_⟩
    simp only [g, Prod.mk.injEq]
    omega
  rw [← hg.tsum_eq hr, sum_sigma' (σ := fun _ => ℕ)]
  symm
  apply tsum_eq_sum
  rintro ⟨i,j⟩ h
  by_contra hn
  have ht := hs _ hn
  simp only [g, abs_le] at ht
  simp only [mem_sigma, mem_range] at h
  omega

end Gauss.Products.Theta
