import ShortGroups.Line
import ShortGroups.Nand
import Mathlib.Tactic.Ring

/-!
One wire for every cell value at each position. The local rule is a
disjunction over allowed triples of cell values. Its size depends only on
the fixed alphabet and state set. We use the circuit checker to turn bounded
one-tape acceptance into reachability in the physical checking region.
-/

noncomputable section

namespace ShortGroups.Line

open Tableau
open scoped Classical

abbrev Wire (Γ Q : Type) (T : ℕ) := Column T × Cell Γ Q

variable {Γ Q : Type} {T : ℕ}

def bits (r : Row Γ Q T) (s : Wire Γ Q T) : Bool := decide (r s.1 = s.2)

variable [Fintype Γ] [Fintype Q]

abbrev Triple (Γ Q : Type) := Cell Γ Q × Cell Γ Q × Cell Γ Q

def perWire (Γ Q : Type) [Fintype Γ] [Fintype Q] :=
  7 * Fintype.card (Triple Γ Q) + 3

def perRow (Γ Q : Type) [Fintype Γ] [Fintype Q] :=
  4 * Fintype.card (Cell Γ Q) * (perWire Γ Q + 1) + 1

namespace Machine

variable (M : Machine Γ Q)

private theorem local_cost (l c r : Column T) (v : Cell Γ Q) :
    Cost bits (perWire Γ Q)
      (fun a : Row Γ Q T => decide (M.update (a l) (a c) (a r) = v)) := by
  let allowed := Finset.univ.filter (fun u : Triple Γ Q => M.update u.1 u.2.1 u.2.2 = v)
  let signal (u : Triple Γ Q) (a : Row Γ Q T) :=
    (bits a (l,u.1) && bits a (c,u.2.1)) && bits a (r,u.2.2)
  have simple (u : Triple Γ Q) : Cost bits 4 (signal u) :=
    ((Cost.source bits (l,u.1)).both (Cost.source bits (c,u.2.1))).both
      (Cost.source bits (r,u.2.2))
  have eq : (fun a : Row Γ Q T => decide (M.update (a l) (a c) (a r) = v)) =
      (fun a => decide (∃ u ∈ allowed, signal u a = true)) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff,allowed,Finset.mem_filter,Finset.mem_univ,true_and,signal,
      Bool.and_eq_true,bits]
    constructor
    · intro h
      exact ⟨(a l,a c,a r),h,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨u,hu,⟨hl,hc⟩,hr⟩
      rw [hl,hc,hr]
      exact hu
  rw [eq]
  apply (Cost.any (l,v) allowed signal simple).weaken
  unfold perWire
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_univ allowed)) _

theorem window_cost (s : Wire Γ Q T) : Cost bits (perWire Γ Q)
    (fun a : Row Γ Q T => bits (M.window a) s) := by
  obtain ⟨i,v⟩ := s
  change Cost bits _ (fun a => decide (M.window a i = v))
  by_cases h : 0 < i.val ∧ i.val+1 < 4*(T+1)
  · simp only [window,dif_pos h]
    exact M.local_cost _ _ _ _
  · simp only [window,dif_neg h]
    exact (Cost.constant bits (i,v) _).weaken (by unfold perWire; omega)

/-- The circuit works simultaneously for every input tape of the given width. -/
theorem circuit (T : ℕ) :
    ∃ (N : ℕ) (C : Circuit (Wire Γ Q T) N),
      N ≤ perWire Γ Q * Fintype.card (Wire Γ Q T) ∧
        ∀ a : Row Γ Q T, C.step (bits a) = bits (M.window a) :=
  Cost.circuit _ M.window_cost

def final (T : ℕ) : Wire Γ Q T := (origin T,M.accepting)

variable {N : ℕ} (C : Circuit (Wire Γ Q T) N)
    (step : ∀ a : Row Γ Q T, C.step (bits a) = bits (M.window a))

omit [Fintype Γ] [Fintype Q] in
include step in
theorem circuit_run {w : ℤ → Γ} (h : M.Padded w T) :
    C.step^[T] (bits (M.startRow w T)) (M.final T) = true ↔ M.Accepts w T := by
  have eq (n : ℕ) (a : Row Γ Q T) : C.step^[n] (bits a) = bits (M.window^[n] a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step, Function.iterate_succ_apply']
  rw [eq,M.accepts_window h]
  exact decide_eq_true_iff

include step in
theorem physical {w : ℤ → Γ} (h : M.Padded w T) (k : ℕ) :
    (∃ v : Addr (Wire Γ Q T) N T → Bool, v ∘ seed = bits (M.startRow w T) ∧
        C.Accepts (M.final T) k v) ↔ M.Accepts w T :=
  (C.physical_iff _ _ _).trans (M.circuit_run C step h)

theorem layout (hn : N ≤ perWire Γ Q * Fintype.card (Wire Γ Q T)) :
    Fintype.card (Addr (Wire Γ Q T) N T) ≤ (T+2)^2 * perRow Γ Q ∧
    Fintype.card (Check (Wire Γ Q T) N T) ≤ (T+2)^2 * perRow Γ Q := by
  have card : Fintype.card (Wire Γ Q T) = (T+1) * (4 * Fintype.card (Cell Γ Q)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    ring
  have row : Fintype.card (Wire Γ Q T) + N + 1 ≤ (T+2) * perRow Γ Q := by
    calc
      _ ≤ Fintype.card (Wire Γ Q T) + perWire Γ Q * Fintype.card (Wire Γ Q T) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_left hn _) _
      _ = (T+1) * (4 * Fintype.card (Cell Γ Q) * (perWire Γ Q + 1)) + 1 := by rw [card]; ring
      _ ≤ _ := by
        unfold perRow
        rw [Nat.mul_add,Nat.mul_one]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have bound := Nat.mul_le_mul_left (T+2) row
  rw [← Nat.mul_assoc,← pow_two] at bound
  exact ⟨(Tableau.size).1.trans bound,(Tableau.size).2.trans bound⟩

/-- A fixed machine gives a quadratic number of addresses and tests. At
every length above that bound, reachability is equivalent to acceptance
on the unbounded line, for every padded input. -/
theorem packed (T : ℕ) :
    ∃ (N : ℕ) (C : Circuit (Wire Γ Q T) N),
      Fintype.card (Addr (Wire Γ Q T) N T) ≤ (T+2)^2 * perRow Γ Q ∧
      Fintype.card (Check (Wire Γ Q T) N T) ≤ (T+2)^2 * perRow Γ Q ∧
      ∀ w : ℤ → Γ, M.Padded w T → ∀ L > (T+2)^2 * perRow Γ Q,
        ((∃ (k : ℕ) (v : Addr (Wire Γ Q T) N T → Bool),
          (C.region (M.final T) k v).body.length + 1 = L ∧
          v ∘ seed = bits (M.startRow w T) ∧ C.Accepts (M.final T) k v) ↔ M.Accepts w T) := by
  obtain ⟨N,C,hn,hc⟩ := M.circuit T
  obtain ⟨ha,hb⟩ := layout hn
  refine ⟨N,C,ha,hb,?_⟩
  intro w hw L hL
  exact (C.packed_iff _ _ L (Nat.succ_le_of_lt (ha.trans_lt hL))).trans
    (M.circuit_run C hc hw)

end Machine

end ShortGroups.Line
