import ShortGroups.LineCircuit
import ShortGroups.Room

/-!
The block in the hierarchy has exactly `2^h + 1` positions. For a fixed
machine and sufficiently large h, this accommodates the entire checking
region, including its endpoint, for `2^(h/5)` recorded rows.
-/

namespace ShortGroups.Line.Machine

open Room Tableau

variable {Γ Q : Type} (M : Machine Γ Q)

/-- A finite input is written starting at the distinguished origin. -/
def load (u : List Γ) (i : ℤ) : Γ :=
  if i < 0 then M.blank else u[i.toNat]?.getD M.blank

theorem load_padded (u : List Γ) (T : ℕ) (h : u.length ≤ T+1) :
    M.Padded (M.load u) T := by
  intro i hi
  unfold load
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

private theorem sufficient (K : ℕ) :
    ∃ H, 4 ≤ H ∧ ∀ h ≥ H, (rows h - 1 + 2)^2 * K < 2^h - 1 := by
  obtain ⟨H,hh⟩ := witness_room (2*K)
  refine ⟨H+4,by omega,?_⟩
  intro h he
  have pos : 0 < rows h := Nat.two_pow_pos _
  have bound : (rows h - 1 + 2)^2 * K + 1 < 2^h := by
    refine lt_of_le_of_lt ?_ (hh h (by omega))
    rw [pow_two,Nat.mul_assoc,Nat.mul_add (rows h + 2),Nat.mul_one]
    apply Nat.add_le_add _ (by omega)
    rw [Nat.mul_comm (2*K),← Nat.mul_assoc (rows h) 2 K]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  omega

variable [Fintype Γ] [Fintype Q]

/-- At every sufficiently large width one circuit and one schedule work
for all inputs fitting in the right half of the padded input area. -/
theorem at_widths :
    ∃ H, 4 ≤ H ∧ ∀ h ≥ H,
      let T := rows h - 1
      ∃ (N : ℕ) (C : Circuit (Wire Γ Q T) N),
        Fintype.card (Addr (Wire Γ Q T) N T) < 2^h-1 ∧
        Fintype.card (Check (Wire Γ Q T) N T) < 2^h-1 ∧
        ∀ u : List Γ, u.length ≤ rows h →
          ((∃ (k : ℕ) (v : Addr (Wire Γ Q T) N T → Bool),
            (C.region (M.final T) k v).body.length + 1 = 2^h+1 ∧
            v ∘ seed = bits (M.startRow (M.load u) T) ∧ C.Accepts (M.final T) k v) ↔
          M.Accepts (M.load u) T) := by
  obtain ⟨H,hH,hh⟩ := sufficient (perRow Γ Q)
  refine ⟨H,hH,?_⟩
  intro h he
  obtain ⟨N,C,ha,hb,hc⟩ := M.packed (rows h - 1)
  have size := hh h he
  refine ⟨N,C,ha.trans_lt size,hb.trans_lt size,?_⟩
  intro u hu
  exact hc _ (M.load_padded u _ (by omega)) _ (by omega)

end ShortGroups.Line.Machine
