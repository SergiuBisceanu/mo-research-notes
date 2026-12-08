import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# The six-product formula on a finite interval

The two sides are computed independently. The left side counts the set of actual
positive solutions. The right side enumerates divisors and the reduced integral
binary quadratic forms of discriminant `-4*n`. The finite check reduces in Lean's
kernel.
-/

namespace MOResearchNotes.SixProductsValues

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def Represents (n : ℕ) : Quad → Prop
  | (a, b, c, d) => 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a*b + (a+b)*c + (a+b+c)*d = n

/-- After three entries are chosen there is at most one possible fourth entry. -/
private def solutionList (n : ℕ) : List Quad :=
  ((List.range' 1 ((n-3) / 3)).flatMap fun a =>
    (List.range' 1 ((n-2*a-1) / (a+2))).flatMap fun b =>
      (List.range' 1 ((n-a*b-(a+b)) / (a+b+1))).flatMap fun c =>
        let e := a*b + (a+b)*c
        let s := a+b+c
        if e < n ∧ (n-e) % s = 0 then [(a, b, c, (n-e)/s)] else [])

private theorem nodupFibres {m : ℕ} (f : ℕ → List Quad) (coord : Quad → ℕ)
    (ht : ∀ i x, x ∈ f i → coord x = i) (hn : ∀ i, (f i).Nodup) :
    ((List.range' 1 m).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => hn i, ?_⟩
  have h : (List.range' 1 m).Nodup := List.nodup_range'
  apply h.imp
  intro i j hij x hi hj
  exact hij ((ht i x hi).symm.trans (ht j x hj))

private theorem solutionList_nodup (n : ℕ) : (solutionList n).Nodup := by
  unfold solutionList
  apply nodupFibres _ (fun x => x.1)
  · intro a x h
    simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at h
    obtain ⟨_,_,_,_,_,rfl⟩ := h
    rfl
  intro a
  apply nodupFibres _ (fun x => x.2.1)
  · intro b x h
    simp only [List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton] at h
    obtain ⟨_,_,_,rfl⟩ := h
    rfl
  intro b
  apply nodupFibres _ (fun x => x.2.2.1)
  · intro c x h
    simp only [List.mem_ite_nil_right, List.mem_singleton] at h
    rcases h with ⟨_,rfl⟩
    rfl
  · intro c
    dsimp only
    split <;> simp

def solutions (n : ℕ) : Finset Quad := ⟨solutionList n, solutionList_nodup n⟩

theorem mem_solutions {n a b c d : ℕ} :
    (a,b,c,d) ∈ solutions n ↔ Represents n (a,b,c,d) := by
  change (a,b,c,d) ∈ solutionList n ↔ _
  simp only [solutionList, List.mem_flatMap, List.mem_range'_1, Represents]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,h⟩
    split at h
    · rename_i hmod
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      have hs : 0 < a + b + c := by omega
      have hprod := Nat.div_add_mod (n - (a*b + (a+b)*c)) (a+b+c)
      simp [hmod.2] at hprod
      exact ⟨by omega, by omega, by omega, by
        by_contra! h
        have hzero := Nat.eq_zero_of_le_zero h
        rw [hzero, Nat.mul_zero] at hprod
        omega, by omega⟩
    · simp at h
  · rintro ⟨ha,hb,hc,hd,he⟩
    have h₁ := Nat.mul_le_mul_left (a+b+c) (show 1 ≤ d by omega)
    have h₂ := Nat.mul_le_mul_left (a+b+1) (show 1 ≤ c by omega)
    have h₃ := Nat.mul_le_mul_left (a+2) (show 1 ≤ b by omega)
    have hmin : a*b + (a+b+1)*c + (a+b) ≤ n := by nlinarith
    have hpair : (a+2)*b + 2*a + 1 ≤ n := by nlinarith
    have hsingle : 3*a+3 ≤ n := by nlinarith
    have ha' : a ≤ (n-3) / 3 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    have hb' : b ≤ (n-2*a-1) / (a+2) := (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.mul_comm]; omega)
    have hc' : c ≤ (n-a*b-(a+b)) / (a+b+1) := (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.mul_comm]; omega)
    have hs : 0 < a+b+c := by omega
    have he' : n - (a*b + (a+b)*c) = (a+b+c)*d := by omega
    refine ⟨a, ?_, b, ?_, c, ?_, ?_⟩
    · omega
    · omega
    · omega
    · have hlt : a*b+(a+b)*c < n := by nlinarith [Nat.mul_pos hs hd]
      simp [hlt, he', Nat.mul_div_cancel_left _ hs]

def character (k : ℕ) : ℤ :=
  if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

def positiveDivisors (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter (fun d => n % d == 0)

def twiceMass (n : ℕ) : ℤ :=
  ((positiveDivisors n).map fun (d : ℕ) => (d : ℤ) * (3 * character (n / d) - character d)).sum

/-- Six times the Hurwitz class number at 4n. A reduced form [A,2B,C]
has |2B| ≤ A ≤ C and AC = n+B². On either reduction boundary only the
nonnegative sign of B occurs. Each sign contributes weight six, except
for the square and hexagonal forms, whose weights are three and two. -/
def sixHurwitz (n : ℕ) : ℕ :=
  (((List.range' 1 n).filter (fun A => 3*A*A ≤ 4*n)).map fun A =>
    ((List.range (A / 2 + 1)).map fun B =>
      let N := n + B*B
      let C := N / A
      if N % A ≠ 0 ∨ C < A then 0
      else if B = 0 then (if A = C then 3 else 6)
      else if 2*B = A ∧ A = C then 2
      else if 2*B = A ∨ A = C then 6
      else 12).sum).sum

def Formula (n : ℕ) : Prop :=
  2 * ((solutions n).card : ℤ) =
    twiceMass n - 2 * (sixHurwitz n : ℤ) + 4 * ((positiveDivisors n).length : ℤ)

instance (n : ℕ) : Decidable (Formula n) := by unfold Formula; infer_instance

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem check : (List.range' 1 100).all (fun n => decide (Formula n)) = true := by
  decide +kernel

theorem formula_through_100 (n : ℕ) (h₁ : 0 < n) (h₂ : n ≤ 100) : Formula n := by
  exact of_decide_eq_true (List.all_eq_true.mp check n (by simp only [List.mem_range'_1]; omega))

end MOResearchNotes.SixProductsValues
