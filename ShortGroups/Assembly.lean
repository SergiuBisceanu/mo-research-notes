import ShortGroups.Bounds
import ShortGroups.Roots
import ShortGroups.Sampling
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-! Assemble a tower from the local sampling test. Then translate a
graded spanning family to bounds on a concrete group presentation. -/

namespace ShortGroups
open Sampling

variable {α : Type} {H k : ℕ} {mark : α} {w : ZMod (2 ^ k) → α}

def byTime (run : List α → Option ℕ) (n : ℕ) (xs : List α) : Prop :=
  ∃ t, run xs = some t ∧ t ≤ n

def bad (hH : 4 ≤ H) (w : ZMod (2 ^ k) → α) (mark : α)
    (run : List α → Option ℕ) (j : ℕ) (x : ZMod (2 ^ k)) :=
  Trigger (byTime run (width H (j+1))) mark (width H (j+1)) (sample hH w j x)

/-- A fragment can be planted if all phases pass. Conversely, just one
passing phase is necessary for a nonempty surviving word. -/
def fromTests (hH : 4 ≤ H) (hw : Marked w mark) (run : List α → Option ℕ)
    (live : ℕ → ℕ → Prop)
    (base : live 0 (2 ^ width H 0 - 1))
    (fragment : ∀ j, (∀ x, ¬ bad hH w mark run j x) →
      live (j+1) (2 ^ width H (j+1) - 1))
    (check : ∀ j n, live (j+1) n → n ≠ 0 → ∃ x, ¬ bad hH w mark run j x)
    (liftWord : ∀ j n, live (j+1) n → live j (blockSize H j * n))
    (readWord : ∀ j n, live j n → ∃ m, live (j+1) m ∧ n ≤ blockSize H j * (m + 6)) :
    Tower (fun t => run (body w) = some t) where
  H := H
  height := hH
  period := 2 ^ k
  live := live
  seed j h := by
    cases j with
    | zero => exact base
    | succ j =>
      apply fragment
      intro x hx
      obtain ⟨t, ht, le⟩ := trigger_sound hw hx
      exact Nat.not_lt_of_ge le ((h.resolve_left (Nat.succ_ne_zero _)) t ht)
  encode := liftWord
  extract := readWord
  stop j t ht le big n hn := by
    by_contra hn'
    obtain ⟨x,hx⟩ := check j n hn hn'
    exact hx ((trigger_iff hH hw x big).mpr ⟨t,ht,le⟩)

section Span

variable {A I R : Type} [Ring R]

def term (e : I → R) (a : A → R) (p : I × List A) : R :=
  e p.1 * (p.2.map a).prod

/-- Only phases and words of bounded length can contribute to the sum. -/
theorem finite_span [Finite I] [Finite A] (e : I → R) (a : A → R)
    (span : ∀ r : R, ∃ s : Finset (I × List A), ∑ p ∈ s, term e a p = r)
    (B : ℕ) (len : ∀ p, term e a p ≠ 0 → p.2.length ≤ B) : Finite R := by
  classical
  let v : (I × (Σ l : Fin (B+1), Fin l.val → A)) → I × List A :=
    fun p => (p.1, List.ofFn p.2.2)
  let allWords := (Set.finite_range v).toFinset
  let total : ↥(allWords.powerset) → R := fun s => ∑ p ∈ s.val, term e a p
  apply Finite.of_surjective total
  intro r
  obtain ⟨s,hs⟩ := span r
  have sub : s.filter (fun p => term e a p ≠ 0) ⊆ allWords := by
    rintro ⟨i,u⟩ hp
    have hu : u.length ≤ B := len _ (Finset.mem_filter.mp hp).2
    exact (Set.Finite.mem_toFinset _).mpr
      ⟨(i,⟨⟨u.length, Nat.lt_succ_of_le hu⟩, u.get⟩), by simp [v]⟩
  exact ⟨⟨_, Finset.mem_powerset.mpr sub⟩, (Finset.sum_filter_of_ne
    (f := term e a) (fun _ _ h => h)).trans hs⟩

/-- A nonzero word gives distinct nonzero prefixes, including the empty
prefix. Distinct degrees are separated by the supplied grading. -/
theorem prefixes (e : I → R) (a : A → R)
    (graded : ∀ i u v, term e a (i,u) ≠ 0 → term e a (i,u) = term e a (i,v) →
      u.length = v.length)
    {i : I} {w : List A} (hw : term e a (i,w) ≠ 0) :
    Nonempty (Fin (w.length+1) ↪ R) := by
  have nz (l : ℕ) : term e a (i,w.take l) ≠ 0 := by
    intro hz
    apply hw
    unfold term at hz ⊢
    dsimp only at hz ⊢
    conv => lhs; rhs; arg 1; rhs; rw [← List.take_append_drop l w]
    rw [List.map_append, List.prod_append, ← mul_assoc, hz, zero_mul]
  refine ⟨⟨fun l => term e a (i, w.take l.val), ?_⟩⟩
  intro l t h
  have he := graded i _ _ (nz l.val) h
  rw [List.length_take_of_le (Nat.le_of_lt_succ l.isLt),
    List.length_take_of_le (Nat.le_of_lt_succ t.isLt)] at he
  exact Fin.ext he

open Steinberg

/-- The remaining group inputs are the finite-ring theorem and the identification
of the short presentation with the Steinberg group. -/
noncomputable def realize [Finite I] [Finite A] {M : Machine} {p : List Bool} {n : ℕ}
    (T : Tower (fun t => M p = some t))
    (e : I → R) (a : A → R)
    (span : ∀ r : R, ∃ s : Finset (I × List A), ∑ q ∈ s, term e a q = r)
    (graded : ∀ i u v, term e a (i,u) ≠ 0 → term e a (i,u) = term e a (i,v) →
      u.length = v.length)
    (bottom : ∀ l, T.live 0 l ↔ ∃ i w, w.length = l ∧ term e a (i,w) ≠ 0)
    (P : SyntaxAt n) (hp : cost P ≤ n)
    (present : St 5 R ≃* groupOf P) (ks : Finite R → Finite (St 5 R)) :
    Realization M p n where
  tower := T
  presentation := P
  fits := hp
  finite := by
    rintro ⟨B,hB⟩
    have fr := finite_span e a span B (fun q h =>
      hB _ ((bottom _).mpr ⟨q.1,q.2,rfl,h⟩))
    haveI := ks fr
    exact Finite.of_surjective _ present.surjective
  inject := by
    intro l hl
    obtain ⟨i,w,rfl,hw⟩ := (bottom l).mp hl
    obtain ⟨f⟩ := prefixes e a graded hw
    let pos : Root 5 := ⟨0,1,by decide⟩
    let g : R ↪ St 5 R := ⟨_, root_injective pos⟩
    exact ⟨((Fin.castSuccEmb.trans f).trans g).trans present.toEquiv.toEmbedding⟩

end Span
end ShortGroups
