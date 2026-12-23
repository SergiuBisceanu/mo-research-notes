import ShortGroups.Acquire
import ShortGroups.Locality
import ShortGroups.Consequences

/-!
Static checks on short intervals imply the hypotheses of the reduction.
This interface isolates the obligations of the uniform rule compiler.
No paths of arbitrary length occur among the checks.
-/

namespace ShortGroups.Rules
open Transfer Ownership Acquire Locality
noncomputable section

variable {M : Machine} (R : Rules M)

structure LocalChecks (j : ℕ) where
  layout : Layout (R.cell j) (blockSize R.H j)
  mark : R.cell j → Mark
  grammar : Grammar (R.T j) layout mark
  parse : ∀ {a p b}, layout.cut a → Uncut layout.cut p → layout.cut b →
    ¬ (R.T j).Exposed (a :: (p ++ [b])) → Shape ((a :: p).map mark) →
    ((a :: p).length = blockSize R.H j ∨ (a :: p).length = 2 * blockSize R.H j) →
    ∃ y u, Spelling (R.T j) (a :: p) y ∧ (R.code j).enc y u
  change : ∀ {x u v}, (R.code j).enc x u → (R.T (j+1)).replace u v →
    ∃ y, Witness (R.T j) x (some y) ∧ (R.code j).enc y v
  detect : ∀ {x u}, (R.code j).enc x u → (R.T (j+1)).zero u → Witness (R.T j) x none

/-- A tile is one interval carrying one or two letters at the next level. -/
structure Readout (j : ℕ) (p : List Bool) (k : ℕ) where
  tile : List (R.cell j) → List (R.cell (j+1)) → Prop
  size : ∀ {x u}, tile x u → 1 ≤ u.length ∧ u.length ≤ 2 ∧
    x.length = blockSize R.H j * u.length
  seed : ∀ {x a}, R.block j x a → (R.level p k j).adm x → tile x [a]
  move : ∀ {x y u}, Tiles tile x u → x.length ≤ blockSize R.H j * 4 →
    (R.T j).Step x y → ∃ v, (u = v ∨ (R.T (j+1)).Step u v) ∧ Tiles tile y v
  zero : ∀ {x u}, Tiles tile x u → x.length ≤ blockSize R.H j * 4 →
    (R.T j).Exposed x → (R.T (j+1)).Exposed u

namespace Readout
variable {R} {j k : ℕ} {p : List Bool} (D : Readout R j p k)
theorem length {x u} (t : Tiles D.tile x u) : x.length = blockSize R.H j * u.length := by
  induction t with
  | nil => simp
  | cons h _ ih => rw [List.length_append,List.length_append,ih,(D.size h).2.2,Nat.mul_add]

def reading : Reading (R.T j) (R.T (j+1)) (R.block j) (R.level p k j).adm D.tile where
  size h := ⟨by
    rw [(D.size h).2.2]
    exact Nat.mul_pos (Nat.succ_pos _) (D.size h).1,(D.size h).2.1⟩
  factor := (R.level p k j).factor
  seed := D.seed
  update h l := D.move h (by rw [D.length h]; exact Nat.mul_le_mul_left _ l)
  guard h l := D.zero h (by rw [D.length h]; exact Nat.mul_le_mul_left _ l)

end Readout

/-- The two-block check for an upper rule and the four-block check for
arbitrary local changes imply the full unbounded simulation interface. -/
def assemble (checks : ∀ j, LocalChecks R j)
    (readout : ∀ p k, p.length + 2 ≤ 2 ^ k → 4 ≤ k → ∀ j, Readout R j p k) :
    R.Implements where
  simulate j := Acquire.simulation (checks j).change (checks j).detect
  projection p k h g j := (readout p k h g j).reading.projection (R.size j)
  cuts j := Acquire.cuts (checks j).grammar fun ha hm hb h =>
    (checks j).parse ha hm hb h.unexposed

end
end ShortGroups.Rules
