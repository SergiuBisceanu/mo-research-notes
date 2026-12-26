import Gauss.Reconstruction

/-!
Computational certificates for page 155. Every universal quantifier in
the finite search is checked by reduction in the kernel. A table row
is indexed from one, in agreement with the numbering in the paper.
-/

namespace Gauss.Reconstruction
open Gauss.Descent Gauss.Ledger

def alt25 : Entry := ⟨⟨3113879708,-3888618059,865832221⟩,10,1,-10,1,-19⟩
def alt26 : Entry := ⟨⟨18309793381,-11249674389,1722555055⟩,28,2,-14,3,-12⟩
def stop : Entry := ⟨endpoint,1,1,1,0,0⟩

/-- 'true' selects the reading 28. Only the two factors at 25 and 26
change. The terminal entry supplies the triple and norm at index 31. -/
def record (alt : Bool) (i : ℕ) : Entry :=
  if alt && i == 25 then alt25 else
  if alt && i == 26 then alt26 else rows.getD (i-1) stop

def test (e : Entry) (m : ℤ) : Bool :=
  search e.t e.M m (fun v D => decide (v = e.v ∧ D = |e.d|))

def checkStep (alt : Bool) (i : ℕ) : Bool :=
  let e := record alt i
  let f := record alt (i+1)
  e.check f.t && separated e &&
    decide (e.M ≤ 72 ∧ 0 < f.t.a ∧ |norm 41 f.t| = f.M ∧ f.M ≤ 72 ∧
      (14 ≤ i → (if i = 29 then 2 else 3) ≤ |e.d|) ∧
      (10000 * |e.d| < 2*(|mid e|-err e) ↔ i = 4 ∨ i = 15 ∨ i = (if alt then 26 else 25)))

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000

theorem verify (alt : Bool) :
    (List.range 30).all (fun j => checkStep alt (j+1)) = true := by
  cases alt <;> decide +kernel

theorem primary :
    (List.range 30).all (fun j =>
      test (record false (j+1)) (record false (j+1+1)).M) = true := by
  decide +kernel

theorem alternative : test alt25 28 = true ∧ test alt26 56 = true := by
  decide +kernel

/-- Ignoring both congruences amounts to setting the auxiliary triple
to zero. These certificates thus hold independently of the input triple. -/
theorem first_tail :
    search ⟨0,0,0⟩ 4 72 (fun v D => decide (v = Ending.l ∧ D = 2)) = true := by
  decide +kernel

/-- Since N(v) ≡ a³ modulo 41, the absolute norm fixes the constant
coefficient modulo 41 up to sign. Filter constants first in this test. -/
def tailTest : Bool :=
  (List.range 72).all fun j =>
    let D := (j:ℤ)+1
    if 72 % D = 0 ∧ D^3 % 72 = 0 then
    (List.range 301).all fun i =>
      let a := (i:ℤ)-150
      if (72 * a^3 - D^3) % 41 = 0 ∨ (72 * a^3 + D^3) % 41 = 0 then
      (List.range (j+2)).all fun k =>
        let b := (k:ℤ)-D/2
        let v : Triple := ⟨a,b,1⟩
        if 2*|b| ≤ D ∧ 72 * |norm 41 v| = D^3 then
           decide (v = Ending.r ∧ D = 24)
        else true
      else true
    else true

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem second_tail : tailTest = true := by decide +kernel

/-- The undisplayed norm on line 26 is allowed to be any value below 84.
Three extra possibilities survive one step, but fail on the second. -/
def suspect (m : ℤ) (v : Triple) (D : ℤ) : Prop :=
  m = 21 ∨ m = 28 ∨ (v = ⟨1,1,1⟩ ∧ D = 10) ∨
    (v = ⟨11,1,1⟩ ∧ D = 10) ∨ (v = ⟨-14,1,1⟩ ∧ D = 5)
instance (m : ℤ) (v : Triple) (D : ℤ) : Decidable (suspect m v D) := by
  unfold suspect
  infer_instance

theorem deviations :
    (List.range 84).all (fun j => search alt25.t 10 j
      (fun v D => decide (suspect j v D))) = true := by
  decide +kernel

theorem discard :
  search ⟨12082033965, -3472438271, -9109387⟩ 16 56 (fun _ _ => false) = true ∧
  search ⟨8968154257, 416179788, -874941608⟩ 17 56 (fun _ _ => false) = true ∧
  search ⟨33505707054, -18610730719, 2579277889⟩ 56 56 (fun _ _ => false) = true := by
  decide +kernel
end Gauss.Reconstruction
