import ShortGroups.Roots
import ShortGroups.Selector
import Mathlib.Data.Finset.Prod

/-!
Cost of carrying an arithmetic circuit into a group with Steinberg roots.
One wire gives one group element per ordered pair of distinct indices.
The cost counts a fresh name and all signed letters on the right of each definition.
-/

namespace ShortGroups.Steinberg

variable {n : ℕ} {R G : Type*} [Ring R] [Group G]

def Root.offDiagonal (n : ℕ) :
    Root n ≃ ↥(Finset.univ : Finset (Fin n)).offDiag where
  toFun p := ⟨(p.row,p.col), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, p.ne⟩⟩
  invFun x := ⟨x.val.1, x.val.2, (Finset.mem_offDiag.mp x.property).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Root n) := Fintype.ofEquiv _ (Root.offDiagonal n).symm

theorem root_count : Fintype.card (Root n) = n * (n - 1) := by
  rw [Fintype.card_congr (Root.offDiagonal n), Fintype.card_coe, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]

/-- A signed occurrence of a previously named root. -/
abbrev Letter (U : Set (Root n → G)) := U × Root n × Bool

def read {U : Set (Root n → G)} (l : Letter U) : G :=
  if l.2.2 then (l.1.val l.2.1)⁻¹ else l.1.val l.2.1

def gateCost {U : Set (Root n → G)} (w : Root n → List (Letter U)) : ℕ :=
  ∑ p, ((w p).length + 1)

/-- All names used by an instruction come from strictly earlier instructions or inputs. -/
inductive Named (S : Set (Root n → G)) : ℕ → Set (Root n → G) → Prop
  | start : Named S 0 S
  | step {m U} (prev : Named S m U) (x : Root n → G) (w : Root n → List (Letter U))
      (valid : ∀ p, ((w p).map read).prod = x p) : Named S (m + gateCost w) (insert x U)
  | budget {m k U} (prev : Named S m U) (h : m ≤ k) : Named S k U

namespace Family

variable (f : Family n R G)

def wire (a : R) (p : Root n) : G := f.x p a

private theorem add_gate {U : Set R} {a b : R} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ w : Root n → List (Letter (f.wire '' U)),
      gateCost w = n * (n - 1) * 3 ∧ ∀ p, ((w p).map read).prod = f.wire (a + b) p := by
  let x : ↥(f.wire '' U) := ⟨f.wire a, Set.mem_image_of_mem _ ha⟩
  let y : ↥(f.wire '' U) := ⟨f.wire b, Set.mem_image_of_mem _ hb⟩
  refine ⟨fun p => [(x,p,false), (y,p,false)], ?_, ?_⟩
  · simp [gateCost, root_count]
  · intro p
    simp [read, x, y, wire, f.add]

private theorem mul_gate (hn : 3 ≤ n) {U : Set R} {a b : R} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ w : Root n → List (Letter (f.wire '' U)),
      gateCost w = n * (n - 1) * 5 ∧ ∀ p, ((w p).map read).prod = f.wire (a * b) p := by
  let x : ↥(f.wire '' U) := ⟨f.wire a, Set.mem_image_of_mem _ ha⟩
  let y : ↥(f.wire '' U) := ⟨f.wire b, Set.mem_image_of_mem _ hb⟩
  choose k h₁ h₂ using fun p : Root n => spare hn p.row p.col
  let l : Root n → Root n := fun p => ⟨p.row, k p, h₁ p⟩
  let r : Root n → Root n := fun p => ⟨k p, p.col, h₂ p⟩
  refine ⟨fun p => [(x,l p,false), (y,r p,false), (x,l p,true), (y,r p,true)], ?_, ?_⟩
  · simp [gateCost, root_count]
  · intro p
    have e : f.wire a (l p) * f.wire b (r p) =
        f.wire (a*b) p * (f.wire b (r p) * f.wire a (l p)) :=
      f.prod p.row (k p) p.col (h₁ p) (h₂ p) p.ne a b
    change ([f.wire a (l p), f.wire b (r p), (f.wire a (l p))⁻¹, (f.wire b (r p))⁻¹]).prod = _
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc, e, ← mul_inv_rev, mul_inv_cancel_right]

/-- A ring gate needs at most five letters per root, including the new name. -/
theorem name_circuit (hn : 3 ≤ n) {S T : Set R} {m : ℕ} (h : Selector.Built S m T) :
    Named (f.wire '' S) (m * (n * (n - 1) * 5)) (f.wire '' T) := by
  induction h with
  | start => rw [Nat.zero_mul]; exact .start
  | add _ ha hb ih =>
    obtain ⟨w, hw, hvalid⟩ := f.add_gate ha hb
    rw [Set.image_insert_eq, Nat.succ_mul]
    exact (ih.step _ w hvalid).budget (by rw [hw]; omega)
  | mul _ ha hb ih =>
    obtain ⟨w, hw, hvalid⟩ := f.mul_gate hn ha hb
    rw [Set.image_insert_eq, Nat.succ_mul]
    exact (ih.step _ w hvalid).budget (by rw [hw])
  | budget _ h ih => exact ih.budget (Nat.mul_le_mul_right _ h)

open Selector

/-- At rank five the definition of all twenty roots for the selected table costs
at most one hundred letters per arithmetic gate. The supplied inputs are excluded. -/
theorem name_selector {k : ℕ} (hk : 4 ≤ k) (g : Family 5 R G) {S : Set R}
    (x : Fin (k - low k) → Bool → R) (y : Fin (low k) → Bool → R)
    (rows : Bits (k - low k) → Finset (Bits (low k))) (hz : (0 : R) ∈ S) (ho : (1 : R) ∈ S)
    (hx : ∀ r v, x r v ∈ S) (hy : ∀ r v, y r v ∈ S) :
    ∃ c T, Named (g.wire '' S) c T ∧ g.wire (lookup x y rows) ∈ T ∧ k * c ≤ 2800 * 2^k := by
  obtain ⟨U,hu,h⟩ := build_lookup x y rows hz ho hx hy
  refine ⟨_, _, g.name_circuit (by decide) hu, Set.mem_image_of_mem _ h, ?_⟩
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (budget_bound hk)).trans (by ring_nf; omega)

end Family

end ShortGroups.Steinberg
