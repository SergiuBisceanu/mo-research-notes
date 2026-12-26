import Gauss.Value
namespace Gauss.Cubic
noncomputable section

/-- On the lattice m+r√(-3), the two generators of an ideal prime
to 6 that are 1 modulo 2 have coordinates of opposite parity. -/
def weight (z : ℂ) (x : ℤ × ℤ) : ℂ :=
  if (3:ℤ) ∣ x.1 ∨ x.1 % 2 = x.2 % 2 then 0
  else if x.1 % 3 = 1 then z ^ x.2 else z ^ (-x.2)

end
end Gauss.Cubic
