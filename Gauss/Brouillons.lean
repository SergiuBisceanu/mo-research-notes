import Gauss.Correction

/-!
The three two-term expansions in Handb. 5, p. 153. In this file alone
A, B, C are Gauss's letters on that page, in the order C, A, B of our paper.
Clear the denominators AB, AC and ABC before doing polynomial arithmetic.
-/
namespace Gauss.Brouillons

theorem expansions {ν n a b c A B C t : ℝ} (hν : ν^3 = n)
    (hA : A = a^2-n*b*c) (hB : B = b^2-a*c) (hC : C = n*c^2-a*b)
    (ht : t = a+b*ν+c*ν^2) :
    C*A = ν*A*B+(n*c*B-b*A)*t+ν*c*(a-ν*b)*t^2 ∧
    A^2 = ν*A*C+(a*A-n*c*C)*t+ν*c*(n*c-ν*a)*t^2 ∧
    n*B^2*C = ν*A*B*C+(b*C-a*B)*A*t+(a*B*(a-ν^2*c)-b*C*(a-ν*b))*t^2 := by
  rw [hA, hB, hC, ht, ← hν]
  constructor
  · ring
  constructor <;> ring

/-- The extra terms in the sum of the three remainders are multiples of
the two nonconstant coefficients of t F(t). -/
theorem sum_remainders {ν n a b c A B C : ℝ}
    (h1 : a*C+b*A+n*c*B = 0) (h2 : a*B+b*C+c*A = 0) :
    C*ν*c*(a-ν*b) + B*ν*c*(n*c-ν*a) + (a*B*(a-ν^2*c)-b*C*(a-ν*b)) =
      a*(a*B-b*C) + ν*b*(b*C-c*A) + ν^2*c*(c*A-a*B) := by
  linear_combination ν*c*h1 - ν^2*c*h2

theorem weighted_brace {ν a b c A B C : ℝ} :
    ν^2*(a*(a*B-b*C) + ν*b*(b*C-c*A) + ν^2*c*(c*A-a*B)) =
        ν^2*B*a*(a-ν^2*c) + ν*C*(ν*b)*(ν*b-a) + A*(ν^2*c)*(ν^2*c-ν*b) := by
  ring

theorem coefficient_sum {ν n a b c A B C : ℝ} (hν : ν^3 = n)
    (hA : A = a^2-n*b*c) (hB : B = b^2-a*c) (hC : C = n*c^2-a*b) :
    a*(a-ν^2*c) + (ν*b)*(ν*b-a) + (ν^2*c)*(ν^2*c-ν*b) = A+ν*C+ν^2*B := by
  rw [hA,hB,hC,← hν]
  ring

end Gauss.Brouillons
