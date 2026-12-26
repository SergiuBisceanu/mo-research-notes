import Mathlib

/-! Local polynomials in the proof of (6), written as reciprocal factors. -/
namespace Gauss.Cubic
noncomputable section
open scoped NumberField Classical
open Ideal IsDedekindDomain

def above (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  primesOverFinset (span {(p : ℤ)}) (𝓞 K)

def localK (K : Type) [Field K] [NumberField K] (p : ℕ) (s : ℝ) : ℝ :=
  ∏ P ∈ above K p, (1 - (absNorm P : ℝ) ^ (-s))

def localL (p : ℕ) (z : ℝ) : ℝ :=
  if p = 2 ∨ p = 3 then 1
  else if p % 3 = 2 then 1 - z^2
  else if ∃ x : ZMod p, x^3 = 2 then (1 - z)^2
  else 1 + z + z^2

end
end Gauss.Cubic
