import Gauss.Ledger

/-! Further independent arithmetic checks on pp. 154–155. -/
namespace Gauss.Checks
open Gauss.Descent Gauss.Ledger

def block (i n : ℕ) :=
  (((rows.drop (i-1)).take n).map Entry.v).foldl (mul 41) (const 1)

theorem side_note :
    block 12 5 = scale 148596 ⟨-217,25,11⟩ ∧
    norm 41 ⟨-217,25,11⟩ = -252 ∧
    block 14 4 = scale (-1 * (content (block 14 4))) ⟨5,2,-1⟩ := by
  decide +kernel

/-- Two readings in the overwritten passage, with the same product
after rational normalization. -/
theorem late_collision :
    mul 41 ⟨-9,1,1⟩ ⟨-38,5,1⟩ = scale 42 ⟨14,-1,-1⟩ ∧
    mul 41 ⟨-19,1,1⟩ ⟨-12,3,1⟩ = scale 28 ⟨14,-1,-1⟩ := by decide

def table : List (Triple × Triple) := [
  (⟨-1,1,0⟩, ⟨1,1,1⟩),
  (⟨1,-2,1⟩, ⟨5,4,3⟩),
  (⟨1,3,-3⟩, ⟨19,15,12⟩),
  (⟨-7,-2,6⟩, ⟨73,58,46⟩),
  (⟨19,-5,-8⟩, ⟨281,223,177⟩),
  (⟨-35,24,3⟩, ⟨1081,858,681⟩),
  (⟨41,-59,21⟩, ⟨4159,3301,2620⟩),
  (⟨1,100,-80⟩, ⟨16001,12700,10080⟩),
  (⟨-161,-99,180⟩, ⟨61561,48861,38781⟩)]

/-- Each pair is checked against its predecessor, starting at z. -/
def tabCheck (z : Triple) (xs : List (Triple × Triple)) : Bool :=
  (xs.zip (z :: xs.map Prod.fst)).all fun ((x,y),prev) =>
    decide (x = mul 2 prev ⟨-1,1,0⟩ ∧ norm 2 x = 1 ∧ y = adj 2 x)

theorem nine_powers : tabCheck (const 1) table = true := by decide +kernel

end Gauss.Checks
