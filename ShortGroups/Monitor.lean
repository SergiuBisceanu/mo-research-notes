import ShortGroups.Block

/-!
The extra test for a halt can be added after proving the reading
invariant. Thus the rule compiler only has to check a single family of
local changes, with no quantification over programs or periods.
-/

namespace ShortGroups.Rules
open Transfer Sampling Input Locality
noncomputable section

variable {M : Machine} (R : Rules M) (j : ℕ)

/-- Forget the zeros at a single cell that can be explained entirely
by a successful bounded run. All other tests remain in force. -/
def sees (x : List (R.cell j)) :=
  ∃ a, x = [a] ∧ j ≠ 0 ∧ Trigger (byTime (run M) (width R.H j))
    none (width R.H j) (R.view j a)

def unchecked : Table (R.cell j) where
  replace := (R.T j).replace
  zero x := (R.T j).zero x ∧ ¬ R.sees j x
  reverse := (R.T j).reverse
  size := (R.T j).size
  zero_size e := (R.T j).zero_size e.1

variable {p : List Bool} {k : ℕ}

theorem visible {x : List (R.cell j)} (hx : (R.level p k j).adm x)
    (test : R.sees j x) :
    ∀ a : R.cell (j+1), ∀ s, (R.track p k (j+1)).ok s a → (R.T (j+1)).zero [a] := by
  obtain ⟨b,rfl,ne,hit⟩ := test
  obtain ⟨t,fit⟩ := hx
  obtain ⟨read,_⟩ := (R.track p k j).cons.mp fit
  cases j with
  | zero => contradiction
  | succ j =>
    have h : bad R.height (packet p k) none (run M) j t := by
      apply Packet.trigger_of_agree _ hit
      intro i hi
      exact (read i (by simpa [Packet.slots])).symm
    intro a s hs
    apply R.kill
    apply Packet.trigger_of_agree _ (propagate (marked p k) (run M) j h s)
    intro i hi
    exact hs i (by simpa [Packet.slots])

/-- Only one-letter and two-letter tiles are needed. All local
obligations refer to unconditioned words over the raw alphabets. -/
structure Plain where
  tile : List (R.cell j) → List (R.cell (j+1)) → Prop
  size : ∀ {x u}, tile x u → 1 ≤ u.length ∧ u.length ≤ 2 ∧
    x.length = blockSize R.H j * u.length
  reading : Reading (R.unchecked j) (R.T (j+1)) (R.block j) (fun _ => True) tile

namespace Plain
variable {R j} (D : R.Plain j) {x y : List (R.cell j)} {u : List (R.cell (j+1))}

theorem length (t : Tiles D.tile x u) : x.length = blockSize R.H j * u.length := by
  induction t with
  | nil => simp
  | cons h _ ih => rw [List.length_append,List.length_append,ih,(D.size h).2.2,Nat.mul_add]

theorem guard (t : Tiles D.tile x u) (hx : (R.level p k j).adm x)
    (hu : (R.level p k (j+1)).adm u) (e : (R.T j).Exposed x) :
    (R.T (j+1)).Exposed u := by
  obtain ⟨l,z,r,rfl,hz⟩ := e
  by_cases test : R.sees j z
  · have vis := R.visible j ((R.level p k j).factor hx) test
    cases u with
    | nil =>
      have len := D.length t
      have := ((R.T j).zero_size hz).1
      simp only [List.length_append,List.length_nil,Nat.mul_zero] at len
      omega
    | cons a u =>
      obtain ⟨s,h⟩ := hu
      exact ⟨[],[a],u,rfl,vis a s ((R.track p k (j+1)).cons.mp h).1⟩
  · exact D.reading.zero t ⟨l,z,r,rfl,hz,test⟩

def projection (p : List Bool) (k : ℕ) :
    Projection (R.T j) (R.T (j+1)) (R.code j) (R.level p k j).adm where
  represents x u := Tiles D.tile x u ∧ (R.level p k j).adm x ∧ (R.level p k (j+1)).adm u
  idle := by
    intro x u hw hx
    refine ⟨D.reading.idle hw trivial,hx,?_⟩
    obtain ⟨s,hs⟩ := hx
    let W := Packet.windows R.height (packet p k) j (R.view j) (R.view (j+1))
      (R.block j) (R.size j) (R.read j) (R.write j)
    exact ⟨s,W.group hw hs⟩
  update := by
    rintro x y u ⟨t,hx,hu⟩ e
    obtain ⟨v,hv,rep⟩ := D.reading.step t e
    refine ⟨v,hv,rep,(R.level p k j).keep hx e,?_⟩
    rcases hv with rfl | hv
    · exact hu
    · exact (R.level p k (j+1)).keep hu hv
  guard h := D.guard h.1 h.2.1 h.2.2

end Plain
end
end ShortGroups.Rules
