import ShortGroups.Model

/-!
The hypotheses on a single family of rules. The same alphabet and
block encodings work for all programs and all periods. UniversalRules
derives these properties from recognition of individual table entries.
-/

namespace ShortGroups
open Transfer Sampling Input Span.Presentation
noncomputable section

/-- The window, the idle fragment, and the encoding of one upper letter. -/
structure Rules (M : Machine) where
  H : ℕ
  height : 4 ≤ H
  cell : ℕ → Type
  finite : ∀ j, Fintype (cell j)
  T : ∀ j, Table (cell j)
  view : ∀ j, cell j → ℕ → Sign
  immutable : ∀ j u v, (T j).replace u v → u.map (view j) = v.map (view j)
  kill : ∀ j a, Trigger (byTime (run M) (width H (j+1))) none
    (width H (j+1)) (view (j+1) a) → (T (j+1)).zero [a]
  idle : ∀ j, Fin (2 ^ width H j - 1) → (ℕ → Sign) → cell j
  fill : ∀ j i v a, a < Packet.slots H j → view j (idle j i v) a = v a
  stuck : ∀ j i v p q, ¬ (T j).replace (idle j i v :: p) q
  clear : ∀ j i i' v v', i'.val = i.val + 1 →
    ¬ (T j).zero [idle j i v, idle j i' v']
  safe : ∀ j i v, (T j).zero [idle j i v] → j ≠ 0 ∧
    Trigger (byTime (run M) (width H j)) none (width H j) v
  block : ∀ j, List (cell j) → cell (j+1) → Prop
  size : ∀ j {p b}, block j p b → p.length = blockSize H j
  read : ∀ j {p b}, block j p b → ∀ i, i < width H (j+1) →
    ∃ hi : i < p.length, view (j+1) b i = view j p[i] 0
  write : ∀ j b (data : ℕ → ℕ → Sign),
    (∀ i, i < width H (j+1) → view (j+1) b i = data i 0) →
    ∃ p, block j p b ∧ ∀ i (hi : i < p.length) r, r < Packet.slots H j → view j p[i] r = data i r

namespace Rules
variable {M : Machine} (R : Rules M) {k : ℕ} (p : List Bool)

def track (p : List Bool) (k j : ℕ) :=
  Packet.tape R.height (packet p k) j (R.view j)

theorem fixed (p : List Bool) (k j : ℕ) : (R.track p k j).Fixed (R.T j) := by
  intro x y he s
  have eq := R.immutable j x y he
  have sz := ((R.T j).size he).2.2
  unfold Tape.Fits
  have e (i : ℕ) (hx : i < x.length) (hy : i < y.length) :
      R.view j x[i] = R.view j y[i] := by
    have w := List.getElem_of_eq (i := i) eq (by simpa)
    rw [List.getElem_map,List.getElem_map] at w
    exact w
  constructor
  · intro h i hi
    have hx : i < x.length := by omega
    simpa only [track,Packet.tape,e i hx hi] using h i hx
  · intro h i hi
    have hy : i < y.length := by omega
    simpa only [track,Packet.tape,e i hi hy] using h i hy

def level (p : List Bool) (k j : ℕ) := (R.track p k j).level (R.T j) (R.fixed p k j)

def code (j : ℕ) := Blocks.code (single := R.block j) (R.size j)

def path (p : List Bool) (k j : ℕ) (i : ℕ) :=
  Packet.window R.height (packet p k) j (0 + (R.track p k j).jump * i)

def stripFragment (p : List Bool) (k j : ℕ) (z : Prop)
    (test : ∀ i, j ≠ 0 → Trigger (byTime (run M) (width R.H j)) none (width R.H j)
      (R.path p k j i) → z) :
    Fragment (R.level p k j) (2 ^ width R.H j - 1) z where
  cell i := R.idle j i (R.path p k j i)
  signs := by
    refine ⟨0, ?_⟩
    intro i hi
    rw [List.getElem_ofFn]
    intro a ha
    exact R.fill _ _ _ a ha
  idle i := R.stuck _ _ _
  pair i l h := R.clear _ _ _ _ _ h
  single i h := (R.safe j i _ h).elim (test i.val)

def base (p : List Bool) (k : ℕ) :=
  R.stripFragment p k 0 False (fun _ nz _ => nz rfl)

def interior (p : List Bool) (k j : ℕ) :=
  R.stripFragment p k (j+1) (∃ x, bad R.height (packet p k) none (run M) j x)
    (fun i _ h => ⟨0 + (R.track p k (j+1)).jump * i,h⟩)


/-- Three local obligations: elementary upper moves/zeros, a reading invariant
for single lower moves, and recovery between two consecutive cuts. -/
structure Implements where
  simulate : ∀ j, Simulation (R.T j) (R.T (j+1)) (R.code j)
  projection : ∀ p k, p.length + 2 ≤ 2 ^ k → 4 ≤ k → ∀ j,
    Projection (R.T j) (R.T (j+1)) (R.code j) (R.level p k j).adm
  cuts : ∀ j, Cuts (R.T j) (R.code j)

variable {R} (I : Implements R) {p : List Bool}
include I

def build (fit : p.length + 2 ≤ 2 ^ k) (hk : 4 ≤ k) :
    {D : Tower (fun t => M p = some t) // D.live = fun j => (R.level p k j).live} := by
  let w := packet p k
  have E : M p = run M (body w) := (decoded M fit).symm
  rw [E]
  refine ⟨Transfer.tower R.height (marked p k) (run M) (R.level p k)
    (fun j => ?_) (R.base p k) (R.interior p k) (fun j => ?_),rfl⟩
  · let W := Packet.windows R.height w j (R.view j) (R.view (j+1))
      (R.block j) (R.size j) (R.read j) (R.write j)
    exact W.bridge (R.fixed p k j) (R.fixed p k (j+1)) (I.simulate j)
      (I.projection p k fit hk j) (I.cuts j)
  · exact Packet.firstTest (run M) (R.fixed p k (j+1)) (R.kill j)

theorem realize_program (fit : p.length + 2 ≤ 2 ^ k) (hk : 4 ≤ k)
    {b : ℕ} (size : charge (@Fintype.card _ (R.finite 0)) k ≤ b) :
    ∃ r : Realization M p b, commutator (groupOf r.presentation) = ⊤ := by
  letI := R.finite 0
  let f := R.track p k 0
  have one : f.jump = 1 := by simp [f,track,Packet.tape,stride]
  have h : Preserves (R.T 0) f.ok := by
    intro u v e s
    rw [← f.unit_jump one,← f.unit_jump one]
    exact R.fixed p k 0 e s
  obtain ⟨D,hD⟩ := build I fit hk
  apply Paper.from_words h size D
  intro l
  rw [hD]
  change (R.T 0).live (fun w => ∃ s, f.Fits s w) l ↔ (R.T 0).live _ l
  simp only [f.unit_jump one]

theorem lower_bound (n : ℕ) (hn : 16 ≤ n) :
    busy M (n * Nat.log 2 n) ≤ maxOrder (scale (@Fintype.card _ (R.finite 0)) * n) := by
  apply lower
  intro q
  have len : (input q).length ≤ n * Nat.log 2 n := by
    simp only [input,List.length_ofFn]
    exact Nat.le_of_lt_succ q.1.isLt
  obtain ⟨r,_⟩ := realize_program I (fits len) (exponent_large hn).1 (linear_charge _ hn)
  exact ⟨r⟩

end Rules
end
end ShortGroups
