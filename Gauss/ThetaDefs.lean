import Gauss.PaperCubic

/-! The hexagonal lattice and the centered Gaussian binomial coefficient. -/
namespace Gauss.Products.Theta
noncomputable section

def Q (x : ℤ × ℤ) := (x.1^2+x.1*x.2+x.2^2).toNat

def bTerm (q z : ℂ) (x : ℤ × ℤ) := z ^ (x.1 - x.2) * q ^ Q x

def b (q z : ℂ) := ∑' x, bTerm q z x

def bin (q : ℂ) (k : ℕ) (m : ℤ) :=
  if |m| ≤ (k:ℤ) then part q (2*k) /
    (part q ((k:ℤ)+m).toNat * part q ((k:ℤ)-m).toNat) else 0

end
end Gauss.Products.Theta
