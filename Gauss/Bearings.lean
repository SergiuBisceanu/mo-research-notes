import Gauss.Checks

/-! Independent tests of readings of the two leaves. The input lists fix signs
and transcribe digits. No assertion about the handwriting is formalized. -/
namespace Gauss.Bearings
open Gauss.Descent Gauss.Ledger Gauss.Checks

def states := rows.map Entry.t ++ [endpoint]
def state (i : ℕ) := (states[i-1]?).getD (const 0)
def margin : Triple := ⟨-217,25,11⟩
def matchingPairs := ((states.zipIdx 1).flatMap fun (x,i) =>
  (states.zipIdx 1).filterMap fun (y,j) =>
    if i < j ∧ mul 41 y (adj 41 x) = margin then some (i,j) else none)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem braces :
    states.length = 31 ∧ matchingPairs = [(12,17)] ∧
    mul 41 (state 17) (adj 41 (state 12)) = margin ∧
    mul 41 (state 20) (adj 41 (state 15)) = scale 2 margin ∧
    block 15 5 = scale (-119560) margin := by decide +kernel

theorem restart :
    block 3 2 = scale (-49) ⟨-15,1,1⟩ ∧
    mul 41 (state 3) ⟨-15,1,1⟩ = scale (-2) (state 5) ∧
    mul 41 (scale (-1) (state 5)) ⟨-10,3,1⟩ = ⟨170,730,-226⟩ ∧
    content ⟨170,730,-226⟩ = 2 := by decide +kernel

def digits (e : Triple) (d : ℕ) : Triple :=
  let k := (10:ℤ)^d
  ⟨k*e.b/e.c, k*e.a/e.b, k*2*e.c/e.a⟩

theorem twelve_fractions :
    ((table.take 4).zipIdx 3).map (fun (r,d) => digits r.2 d) =
      [⟨1000,1000,2000⟩,⟨13333,12500,12000⟩,⟨125000,126666,126315⟩,
       ⟨1260869,1258620,1260273⟩] ∧
    digits ⟨73,58,46⟩ 8 = ⟨126086956,125862068,126027397⟩ := by decide +kernel

def testEll (e : Entry) : Bool :=
  let L := e.M / e.g^2
  decide (|mid e| + err e < 10000 * L ∧
   (2*(|mid e| + err e) < 10000 * L ∨ 10000 * L < 2*(|mid e| - err e)))
def ellExcess := (rows.zipIdx 1).filterMap fun (e,i) =>
   if 10000*(e.M/e.g^2) < 2*(|mid e|-err e) then some i else none

theorem ell_test :
    rows.all testEll = true ∧ ellExcess = [4,15,25] ∧
    10000 * 7 < |10000 * (-12:ℤ)+34482 * 3 + 118902| - 4 ∧
    |10000 * (-12:ℤ)+34482 * 3 + 118902| + 4 < 10000 * 14 := by decide +kernel

end Gauss.Bearings
