import ShortGroups.LineRoom

/-!
The one-tape program for the diagonal argument. Its input consists of
two literal strings and a query. Its first string is constant. The required
machine implementation and polynomial resource bound are explicit inputs.
The result has a single fixed pair of strings for every larger width.
-/

namespace ShortGroups.Line.Machine
open Room Tableau

variable {Γ Q : Type} [Fintype Γ] [Fintype Q] (M : Machine Γ Q)
    {X : ℕ → Type} (query : (h : ℕ) → X h → List Γ)
    (pair : List Γ → List Γ → List Γ)
    (D : List Γ → (h : ℕ) → X h → Prop)

/-- The template b computes D with program parameter pair v v, given v
as ordinary input. The polynomial may depend on the fixed v. -/
def Template (b : List Γ) : Prop :=
  ∀ v, ∃ a d : ℕ, ∀ h (x : X h),
    let u := pair b v ++ query h x
    u.length ≤ a * (h+1)^d ∧
    ∀ t ≥ a * (h+1)^d, M.Accepts (M.load u) t ↔ D (pair v v) h x

/-- After diagonalization a single tableau schedule handles every query
at twice the width. The width is chosen after the diagonal program. -/
theorem self_check {b : List Γ} (ok : M.Template query pair D b) :
    ∃ (code : List Γ) (H : ℕ), 4 ≤ H ∧ ∀ h ≥ H,
      let T := rows h - 1
      ∃ (N : ℕ) (C : Circuit (Wire Γ Q T) N),
        Fintype.card (Addr (Wire Γ Q T) N T) < 2^h-1 ∧
        Fintype.card (Check (Wire Γ Q T) N T) < 2^h-1 ∧
        ∀ x : X (2*h),
          let u := code ++ query (2*h) x
          4 * u.length < rows h ∧
          ((∃ (k : ℕ) (v : Addr (Wire Γ Q T) N T → Bool),
            (C.region (M.final T) k v).body.length + 1 = 2^h+1 ∧
            v ∘ seed = bits (M.startRow (M.load u) T) ∧ C.Accepts (M.final T) k v) ↔
          D code (2*h) x) := by
  obtain ⟨a,d,time⟩ := ok b
  obtain ⟨i,lim⟩ := time_room (4*a) d
  obtain ⟨j,hj,ready⟩ := M.at_widths
  refine ⟨pair b b,max i j,by omega,fun h hh => ?_⟩
  obtain ⟨N,C,ha,hc,proof⟩ := ready h (by omega)
  refine ⟨N,C,ha,hc,fun x => ?_⟩
  obtain ⟨len,run⟩ := time (2*h) x
  have ht := lim h (by omega)
  rw [Nat.mul_assoc] at ht
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 4 len) ht,
    (proof _ (by omega)).trans (run _ (by omega))⟩

end ShortGroups.Line.Machine
