import Gauss.Optimal
import Gauss.Normalized

/-!
The finite comparison on integer data and the exact envelope on
arbitrary real coefficient triples of a prescribed size.
-/

namespace Gauss.FiniteRows
open Real Correction Optimal
noncomputable section

variable {ν n A B C D : ℝ}

/-- Constancy of the three corrections would express the irrational
cube root as a ratio of two integers. -/
theorem nonconstant {b c : ℤ} (hν : ν^3 = n) (hi : Irrational ν)
    (ha : A ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : D ≠ 0) :
    ¬ (D^2/(9*(b:ℝ)*(c:ℝ)^2) = D^2/(9*n*A*(b:ℝ)^2) ∧
       D^2/(9*n*A*(b:ℝ)^2) = D^2/(9*n*(c:ℝ)*A^2)) := by
  rintro ⟨h₁,h₂⟩
  have hn : n ≠ 0 := hν ▸ pow_ne_zero 3 hi.ne_zero
  have hB : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hC : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have h₃ : (c:ℝ)^2 = n*A*b := by
    rw [div_eq_mul_inv,div_eq_mul_inv] at h₁
    have he := inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hd) h₁)
    apply mul_left_cancel₀ (show 9*(b:ℝ) ≠ 0 by positivity)
    linear_combination he
  have h₄ : (b:ℝ)^2 = c*A := by
    rw [div_eq_mul_inv,div_eq_mul_inv] at h₂
    have he := inv_injective (mul_left_cancel₀ (pow_ne_zero 2 hd) h₂)
    apply mul_left_cancel₀ (show 9*n*A ≠ 0 by positivity)
    linear_combination he
  apply (hi.intCast_mul hb).ne_int c
  apply (show Odd 3 by decide).strictMono_pow.injective
  change ((b:ℝ)*ν)^3 = (c:ℝ)^3
  rw [mul_pow,hν]
  linear_combination n*b*h₄ - c*h₃

/-- At every admissible integer row the cyclic worst error has the
displayed quadratic lower bound, attained at uniform weights. -/
theorem finite_optimum {a b c : ℤ} {p q r : ℝ}
    (hν : ν^3 = n) (hi : Irrational ν)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : D ≠ 0) (hw : p+q+r = 1) :
    let x := D^2/(9*(b:ℝ)*(c:ℝ)^2)
    let y := D^2/(9*n*a*(b:ℝ)^2)
    let z := D^2/(9*n*c*(a:ℝ)^2)
    let M := G n a b c
    let V := M*(1-L n a b c D)
    let W := worst p q r x y z (M-ν)
    (V-ν)^2 + spread p q r * spread x y z / 18 ≤ W^2 ∧
    |V-ν| ≤ W ∧ (W = |V-ν| ↔ p = 1/3 ∧ q = 1/3 ∧ r = 1/3) := by
  have hn : n ≠ 0 := hν ▸ pow_ne_zero 3 hi.ne_zero
  have hA : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have hB : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hC : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have hne := nonconstant hν hi hA hb hc hd
  let x := D^2/(9*(b:ℝ)*(c:ℝ)^2)
  let y := D^2/(9*n*a*(b:ℝ)^2)
  let z := D^2/(9*n*c*(a:ℝ)^2)
  let M := G n a b c
  let V := M*(1-L n a b c D)
  have he : (x+y+z)/3-(M-ν) = -(V-ν) := by
    rw [show (x+y+z)/3 = M*L n a b c D from mean_correction hn hA hB hC D]
    unfold V
    ring
  have hu : worst (1/3) (1/3) (1/3) x y z (M-ν) = |V-ν| := by
    rw [equal_weights,he,abs_neg]
  have hq := quantitative hw x y z (M-ν)
  rw [he,neg_sq] at hq
  have hm := minimax hw x y z (M-ν)
  rw [hu] at hm
  have hs := minimax_eq hw x y z (M-ν)
  rw [hu,or_iff_left hne] at hs
  exact ⟨hq,hm,hs⟩

/-- The two relevant coefficients of the cubed row. -/
def cubeA (n A B C : ℝ) := 3*A*C^2+3*B^2*C+3*n*A^2*B
def cubeC (n A B C : ℝ) := C^3+n*B^3+n^2*A^3+6*n*A*B*C

theorem cube_coefficients (n : ℤ) (x : Descent.Triple) :
    let y := Descent.mul n (Descent.mul n x x) x
    (y.c:ℝ) = cubeA n x.c x.b x.a ∧ (y.a:ℝ) = cubeC n x.c x.b x.a := by
  simp only [Descent.mul,cubeA,cubeC]
  push_cast
  constructor <;> ring

/-- The radius condition is imposed directly on real coefficients.
No individual coefficient is required to be nonzero. -/
def shell (ν n k ρ A B C : ℝ) : Prop :=
  C+ν*B+ν^2*A = 3*k ∧ C^3+n*B^3+n^2*A^3-3*n*A*B*C = (3*k)^3*ρ^2

theorem norm_formula {k p q : ℝ} (hν : ν^3 = n) (hk : k ≠ 0)
    (hc : Coordinates ν A B C k p q) :
    C^3+n*B^3+n^2*A^3-3*n*A*B*C = (3*k)^3*R p q := by
  have he := cubic_norm p q
  unfold P at he
  rw [hc.x,hc.y,hc.z] at he
  field_simp at he
  rw [← hν]
  linear_combination he

theorem shell_iff {k ρ : ℝ} (hν : ν^3 = n) (hk : k ≠ 0) :
    shell ν n k ρ A B C ↔ ∃ p q, Coordinates ν A B C k p q ∧ R p q = ρ^2 := by
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨p,q,hc⟩ := coordinates_exist hk hs.symm
    rw [norm_formula hν hk hc] at hn
    exact ⟨p,q,hc,mul_left_cancel₀ (by positivity) hn⟩
  · rintro ⟨p,q,hc,he⟩
    refine ⟨?_,by rw [norm_formula hν hk hc,he]⟩
    have hh : X p q + Y p q + Z p = 3 := by unfold X Y Z; ring
    rw [hc.x,hc.y,hc.z] at hh
    field_simp at hh
    linear_combination hh

theorem cubeC_ne {k ρ : ℝ} (hν : ν^3 = n) (hk : k ≠ 0) (hs : 4*(ρ^2)^3 < 1)
    (hr : shell ν n k ρ A B C) : cubeC n A B C ≠ 0 := by
  obtain ⟨p,q,hc,he⟩ := (shell_iff hν hk).mp hr
  have hh : (p^3-3*p*q^2)^2 + (3*p^2*q-q^3)^2 = (ρ^2)^3 := by
    rw [← he,R]
    ring
  have ht : 1-2*(p^3-3*p*q^2) ≠ 0 := by
    nlinarith [sq_nonneg (3*p^2*q-q^3)]
  have hw : cubeC n A B C = 9*k^3*(1-2*(p^3-3*p*q^2)) := by
    have hP := hc.product hk hν
    rw [product,he] at hP
    unfold cubeC
    linear_combination hr.2 + 9*hP
  rw [hw]
  exact mul_ne_zero (by positivity) ht

/-- At any fixed nonzero scale the range is the entire closed interval.
This is the quotient of the cubed coefficients and includes zeros of A,B,C. -/
theorem finite_interval {k ρ e : ℝ} (hν : ν^3 = n) (hv : ν ≠ 0) (hk : k ≠ 0)
    (hs : 4*(ρ^2)^3 < 1) :
    let u := ρ^6
    (∃ A B C, shell ν n k ρ A B C ∧ n*cubeA n A B C / cubeC n A B C / ν - 1 = e) ↔
       (6*u - √(12*u*(1-u)))/(1-4*u) ≤ e ∧ e ≤ (6*u + √(12*u*(1-u)))/(1-4*u) := by
  have he : ρ^6 = (ρ^2)^3 := by ring
  dsimp only
  rw [he,← sharp_interval (sq_nonneg ρ) hs]
  constructor
  · rintro ⟨A,B,C,hr,hr'⟩
    obtain ⟨p,q,hc,hR⟩ := (shell_iff hν hk).mp hr
    exact ⟨p,q,hR,(hc.cubed hk hν hv (by rwa [hR])).symm.trans hr'⟩
  · rintro ⟨p,q,hR,hE⟩
    let A := k*Z p/ν^2
    let B := k*Y p q/ν
    let C := k*X p q
    have hc : Coordinates ν A B C k p q := by
      unfold A B C
      constructor <;> field_simp
    exact ⟨A,B,C,(shell_iff hν hk).mpr ⟨p,q,hc,hR⟩,
      (hc.cubed hk hν hv (by rwa [hR])).trans hE⟩

end
end Gauss.FiniteRows
