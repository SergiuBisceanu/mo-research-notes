/- Syntax and evaluation extracted from openai/math, Machines/RegisterLoops
and Formulas/PredicateCompilation, rev. 25d68c071b4859f800ddbe07a3d51f37830104d2,
under the Apache-2.0 license. Separated for independent imports. -/
import Mathlib.Data.Nat.Size
noncomputable section
namespace OAI.SourceBurnside.Structured.Device
inductive Formula (ι : Type)
  | read : ι → Formula ι
  | constant : ℕ → Formula ι
  | add : Formula ι → Formula ι → Formula ι
  | sub : Formula ι → Formula ι → Formula ι
  | mul : Formula ι → Formula ι → Formula ι
  | div : Formula ι → Formula ι → Formula ι
  | mod : Formula ι → Formula ι → Formula ι
  | le : Formula ι → Formula ι → Formula ι
  | powTwo : Formula ι → Formula ι
  | bitLength : Formula ι → Formula ι
  | branch : Formula ι → Formula ι → Formula ι → Formula ι

namespace Formula
variable {ι : Type} [DecidableEq ι]
noncomputable def eval : Formula ι → (ι → ℕ) → ℕ
  | .read i,vs => vs i
  | .constant a,_ => a
  | .add x y,vs => x.eval vs+y.eval vs
  | .sub x y,vs => x.eval vs-y.eval vs
  | .mul x y,vs => x.eval vs*y.eval vs
  | .div x y,vs => x.eval vs/y.eval vs
  | .mod x y,vs => x.eval vs%y.eval vs
  | .le x y,vs => if x.eval vs≤y.eval vs then 1 else 0
  | .powTwo x,vs => 2^(x.eval vs)
  | .bitLength x,vs => if x.eval vs=0 then 1 else (x.eval vs).size
  | .branch c a b,vs => if c.eval vs=0 then b.eval vs else a.eval vs

noncomputable def Exponents (M : ℕ) (v : ι → ℕ) : Formula ι → Prop
  | .read _ | .constant _ => True
  | .add x y | .sub x y | .mul x y | .div x y | .mod x y | .le x y => x.Exponents M v ∧ y.Exponents M v
  | .powTwo x => x.Exponents M v ∧ x.eval v≤M
  | .bitLength x => x.Exponents M v
  | .branch c a b => c.Exponents M v ∧ (if c.eval v=0 then b.Exponents M v else a.Exponents M v)
end Formula
end OAI.SourceBurnside.Structured.Device
