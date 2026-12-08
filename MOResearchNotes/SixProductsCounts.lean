import Mathlib

/-!
# Counting the support of a chamber point

The summation state consists of the sum of the entries already chosen and the
sum of their pairwise products. The bounds used in the paper are exhaustive:
a nonnegative tuple of positive determinant has at least two positive entries,
and each positive entry is bounded by the determinant.
-/

namespace MOResearchNotes.SixProducts
open Finset

abbrev CountState := ℕ → ℕ → ℕ

/-- Prefix one positive coordinate, updating both accumulated sums. -/
def prefixPositive (B : ℕ) (f : CountState) : CountState := fun h e =>
  ∑ a ∈ Icc 1 B, f (h+a) (e+h*a)

/-- Words with exactly p positive coordinates and z zero coordinates.
The first coordinate is either positive (and changes the sums) or zero. -/
def stratum (B : ℕ) : ℕ → ℕ → CountState → CountState
  | 0, _, f => f
  | p+1, 0, f => prefixPositive B (stratum B p 0 f)
  | p+1, z+1, f => stratum B (p+1) z f + prefixPositive B (stratum B p (z+1) f)
termination_by p z _ => (p,z)

private theorem prefixPositive_mul (B c : ℕ) (f : CountState) :
    prefixPositive B (fun h e => c * f h e) = (fun h e => c * prefixPositive B f h e) := by
  funext h e
  simp only [prefixPositive, Finset.mul_sum]

/-- The factor is precisely the number of placements of the zeros. -/
theorem stratum_choose (B p z : ℕ) (f : CountState) :
    stratum B p z f = fun h e => (p+z).choose z * stratum B p 0 f h e := by
  induction p generalizing z with
  | zero => simp [stratum]
  | succ p ih =>
    induction z with
    | zero => simp
    | succ z hz =>
      conv_lhs => rw [stratum]
      rw [hz, ih (z+1), prefixPositive_mul]
      funext h e
      simp only [Pi.add_apply, ← Nat.add_mul, Nat.succ_add, Nat.add_succ,
        Nat.choose_succ_succ, stratum]

def accepts (n : ℕ) : CountState := fun _ e => if e=n then 1 else 0

def positiveCount (B k n : ℕ) := stratum B k 0 (accepts n) 0 0

/-- Direct enumeration including zeros, independent of the support partition. -/
def allWords (B : ℕ) : ℕ → CountState → CountState
  | 0, f => f
  | k+1, f => allWords B k f + prefixPositive B (allWords B k f)

def closedCount (n : ℕ) := allWords n 4 (accepts n) 0 0

private theorem prefixPositive_add (B : ℕ) (f g : CountState) :
    prefixPositive B (f+g) = prefixPositive B f + prefixPositive B g := by
  funext h e
  simp [prefixPositive, Finset.sum_add_distrib]

/-- The ordinary enumeration is the sum of the five possible support sizes. -/
theorem allWords_four (B : ℕ) (f : CountState) : allWords B 4 f =
    stratum B 4 0 f + stratum B 3 1 f + stratum B 2 2 f +
    stratum B 1 3 f + stratum B 0 4 f := by
  simp only [allWords, stratum, prefixPositive_add]
  funext h e
  simp only [Pi.add_apply]
  omega

/-- Six times the mass. Its weights 6, 3 and 1 belong to the open chamber,
facets and edges respectively. -/
def chamberSix (n : ℕ) :=
  6 * stratum n 4 0 (accepts n) 0 0 + 3 * stratum n 3 1 (accepts n) 0 0 +
    stratum n 2 2 (accepts n) 0 0

theorem ternary_expansion (B n : ℕ) : positiveCount B 3 n =
    ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, ∑ c ∈ Icc 1 B,
      if a*b+a*c+b*c = n then 1 else 0 := by
  simp [positiveCount,stratum,prefixPositive,accepts,Nat.add_mul,Nat.add_assoc]

theorem quaternary_expansion (B n : ℕ) : positiveCount B 4 n =
    ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 B, ∑ c ∈ Icc 1 B, ∑ d ∈ Icc 1 B,
      if a*b+a*c+b*c+a*d+b*d+c*d = n then 1 else 0 := by
  simp [positiveCount,stratum,prefixPositive,accepts,Nat.add_mul,Nat.add_assoc]

/-- Every nonnegative solution of positive value lies in the box used by the counts. -/
theorem coordinate_bounds {a b c d n : ℕ} (hn : 0 < n)
    (he : a*b+a*c+b*c+a*d+b*d+c*d = n) :
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n := by
  have first (u v w z : ℕ) (eq : u*(v+w+z) + v*w + v*z + w*z = n) : u ≤ n := by
    have hs : 0 < v+w+z := by
      by_contra! hz
      have hv : v = 0 := by omega
      have hw : w = 0 := by omega
      have hz' : z = 0 := by omega
      simp_all
    have := Nat.le_mul_of_pos_right u hs
    omega
  refine ⟨first a b c d ?_, first b a c d ?_, first c a b d ?_, first d a b c ?_⟩ <;>
    rw [← he] <;> ring

/-- Two positive entries correspond to a divisor and its unique cofactor. -/
theorem two_count (n : ℕ) (hn : 0 < n) :
    positiveCount n 2 n = n.divisors.card := by
  have slice (a : ℕ) (ha : a ∈ Icc 1 n) :
      (∑ b ∈ Icc 1 n, (if a*b=n then 1 else 0 : ℕ)) = if a ∣ n then 1 else 0 := by
    obtain ⟨ha',_⟩ := Finset.mem_Icc.mp ha
    split_ifs with h
    · obtain ⟨b,hb⟩ := h
      have hbpos : 0 < b := Nat.pos_of_ne_zero (fun e => by simp_all)
      have hble : b ≤ n := by rw [hb]; nlinarith
      rw [Finset.sum_eq_single b]
      · simp [hb]
      · intro b' _ hb'
        simp [hb, hb', Nat.ne_of_gt ha']
      · exact fun h => False.elim (h (mem_Icc.mpr ⟨hbpos,hble⟩))
    · apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun eq => h ⟨b,eq.symm⟩)
  change stratum n 2 0 (accepts n) 0 0 = _
  simp only [stratum,prefixPositive,accepts,Nat.zero_add,Nat.zero_mul]
  rw [Finset.sum_congr rfl slice, ← Finset.card_filter]
  congr 1
private theorem small_support (n : ℕ) (hn : 0 < n) :
    stratum n 0 4 (accepts n) 0 0 = 0 ∧ stratum n 1 3 (accepts n) 0 0 = 0 := by
  constructor
  · simp [stratum,accepts,hn.ne]
  · rw [stratum_choose]; simp [stratum,prefixPositive,accepts,hn.ne]

theorem chamber_accounting (n : ℕ) (hn : 0 < n) :
    chamberSix n = 6 * (positiveCount n 4 n + 2 * positiveCount n 3 n + n.divisors.card) := by
  unfold chamberSix
  rw [stratum_choose n 3 1, stratum_choose n 2 2, ← two_count n hn]
  change 6 * positiveCount n 4 n + 3 * (4 * positiveCount n 3 n) +
    6 * positiveCount n 2 n = _
  ring

theorem closed_accounting (n : ℕ) (hn : 0 < n) :
    closedCount n = positiveCount n 4 n + 4 * positiveCount n 3 n + 6 * n.divisors.card := by
  unfold closedCount
  rw [allWords_four]
  simp only [Pi.add_apply, (small_support n hn).1, (small_support n hn).2,Nat.add_zero]
  rw [stratum_choose n 3 1, stratum_choose n 2 2, ← two_count n hn]
  rfl

/-- The quadratic character modulo 3. -/
def chi3 (k : ℕ) : ℤ := match k % 3 with
  | 0 => 0
  | 1 => 1
  | _ => -1

def mainTerm (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, (d : ℚ) * (3 * chi3 (n / d) - chi3 d)) / 2

/-- Both arithmetic counts, conditional on the explicit Hermitian mass and
Hurwitz identities. No axiom for either external result is introduced. -/
theorem formulas_of_masses (n : ℕ) (hn : 0 < n) (H : ℚ)
    (hermitian : (chamberSix n : ℚ) = 6 * mainTerm n)
    (mordell : (positiveCount n 3 n : ℚ) + 3 * n.divisors.card / 2 = 3 * H) :
    (positiveCount n 4 n : ℚ) = mainTerm n - 6*H + 2*n.divisors.card ∧
    (closedCount n : ℚ) = mainTerm n + 6*H + 2*n.divisors.card := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (chamber_accounting n hn)
  have hc := congrArg (Nat.cast : ℕ → ℚ) (closed_accounting n hn)
  push_cast at h hc
  constructor <;> linarith

end MOResearchNotes.SixProducts
