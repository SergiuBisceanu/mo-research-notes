import ShortGroups.Boundary
import ShortGroups.Monitor
import ShortGroups.Idle
import ShortGroups.Perfect

/-!
Assembly of the local rules for the padded clock. UniversalRules
gives the parallel argument for the clock used in FixedRules.
-/

namespace ShortGroups.Block
open Transfer Ownership Acquire Interpreter
noncomputable section

variable {H : ℕ} (hH : 16 ≤ H) (d : ∀ h, Tests h)

def localTable (d : ∀ h, Tests h) (h : ℕ) :=
  if hh : 16 ≤ h then (alphabet hh).enforce (padded (alphabet hh) (d h)) else d h

def layers := system U hH (fun _ hh => (alphabet hh).tag) (localTable d)

def frame (j : ℕ) := (alphabet (wide hH j)).layout

def marker (j : ℕ) := (alphabet (wide hH j)).mark

theorem boundaries (j : ℕ) : Grammar ((layers hH d).T j) (frame hH j) (marker hH j) := by
  let A := alphabet (wide hH j)
  change Grammar (table U A.tag (localTable d (width H j)) (j ≠ 0)) A.layout A.mark
  rw [localTable,dif_pos (wide hH j)]
  exact A.grammar _ _ _

/-- Only static spellings, certificates for individual upper rules, and
readout checks on at most four blocks. No growth or group claim is assumed. -/
structure Checks where
  parse : ∀ j {a p b}, marker hH j a ≠ .idle → (frame hH j).cut a → Uncut (frame hH j).cut p →
    (frame hH j).cut b → ¬ ((layers hH d).T j).Exposed (a :: (p ++ [b])) →
    Shape ((a :: p).map (marker hH j)) →
    ((a :: p).length = blockSize H j ∨ (a :: p).length = 2 * blockSize H j) →
    ∃ y u, Spelling ((layers hH d).T j) (a :: p) y ∧ ((layers hH d).code j).enc y u
  change : ∀ j {x u v}, ((layers hH d).code j).enc x u →
    ((layers hH d).T (j+1)).replace u v →
    ∃ y, Witness ((layers hH d).T j) x (some y) ∧ ((layers hH d).code j).enc y v
  detect : ∀ j {x u}, ((layers hH d).code j).enc x u →
    ((layers hH d).T (j+1)).zero u → Witness ((layers hH d).T j) x none
  readout : ∀ j, Rules.Plain (layers hH d) j

theorem idle_cut (j : ℕ) {a p b} (ha : (frame hH j).cut a)
    (hm : Uncut (frame hH j).cut p)
    (hz : ¬ ((layers hH d).T j).Exposed (a :: (p ++ [b])))
    (mark : marker hH j a = .idle) (shape : Shape ((a :: p).map (marker hH j)))
    (len : (a :: p).length = blockSize H j ∨ (a :: p).length = 2 * blockSize H j) :
    ∃ y u, Spelling ((layers hH d).T j) (a :: p) y ∧ ((layers hH d).code j).enc y u := by
  have allIdle : ∀ b ∈ a :: p, marker hH j b = .idle := by
    rcases shape with ⟨n,e⟩|⟨i,r,e⟩|⟨i,r,e⟩
    · intro c hc
      have m := List.mem_map_of_mem (f := marker hH j) hc
      rw [e] at m
      exact (List.mem_replicate.mp m).2
    · cases i <;> simp [List.replicate_succ,mark] at e
    · cases i <;> simp [List.replicate_succ,mark] at e
  have no : ¬ ((layers hH d).T j).Exposed (a :: p) := fun h => hz (h.context [] [b])
  change ¬ (table U (alphabet (wide hH j)).tag (localTable d (width H j)) (j ≠ 0)).Exposed _ at no
  rw [localTable,dif_pos (wide hH j)] at no
  obtain ⟨c,hc⟩ := idle_interval (M := U) (d := d _) (monitor := j ≠ 0)
    (wide hH j) ha hm no allIdle len (width_succ H j)
  refine ⟨_,[c],.idle _,?_⟩
  have one : (layers hH d).block j (a :: p) c := hc
  simpa only [List.append_nil] using Blocks.cons one Blocks.nil

variable {hH d} (c : Checks hH d)
include c

def implements : (layers hH d).Implements where
  simulate j := Acquire.simulation (c.change j) (c.detect j)
  projection p k _ _ j := (c.readout j).projection p k
  cuts j := Acquire.cuts (boundaries hH d j) (by
    intro a p b ha hm hb h shape len
    by_cases idle : marker hH j a = .idle
    · exact idle_cut hH d j ha hm h.unexposed idle shape len
    · exact c.parse j idle ha hm hb h.unexposed shape len)

theorem comparison :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ n ≥ N,
      busy U (n * Nat.log 2 n / c) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy U (C * n * Nat.log 2 n) :=
  Interpreter.comparison (implements c)

theorem degree :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (Search.halts n)) :=
  Rules.degree (implements c) deadline.choose_spec

theorem perfect_degree :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Search.halts n)) :=
  Interpreter.perfect_degree (implements c)

theorem no_bound {f : ℕ → ℕ} (major : ∀ n, maxOrder n ≤ f n) : ¬ Computable f :=
  Deadline.no_computable_majorant
    (Rules.machine_lower (implements c) deadline.choose_spec).choose_spec major

theorem dominates {f : ℕ → ℕ} (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < maxOrder n :=
  Interpreter.eventually_larger (implements c) hf

end
end ShortGroups.Block
