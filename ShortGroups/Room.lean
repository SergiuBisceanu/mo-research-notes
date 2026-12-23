import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Computability.Halting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Numerical space for one tableau, and the semantic fixed point at a
finite cutoff. The growth lemma is independent of the program model.
It does not provide a running-time estimate for a particular compiler.
-/

namespace ShortGroups.Room
open Filter Nat.Partrec

def rows (h : ℕ) := 2 ^ (h / 5)

theorem eventually_exponential (a d : ℕ) :
    ∃ n : ℕ, ∀ j ≥ n, a * j^d < 2^j := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)
  have lim := (t.const_mul (a : ℝ))
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := eventually_atTop.mp (lim.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  refine ⟨n, fun j hj => ?_⟩
  have h : (a : ℝ) * ((j:ℝ)^d / 2^j) < 1 := hn j hj
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem time_room (a d : ℕ) :
    ∃ H, ∀ h ≥ H, a * (2*h+1)^d < rows h := by
  obtain ⟨n,hn⟩ := eventually_exponential (a * 20^d) d
  refine ⟨5*(n+1),fun h hh => ?_⟩
  have b : 2*h+1 ≤ 20 * (h / 5) := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.pow_le_pow_left b d))
  rw [mul_pow,← mul_assoc]
  exact hn _ (by omega)

theorem witness_room (c : ℕ) :
    ∃ H, ∀ h ≥ H, (rows h + 2) * (c * rows h + 1) < 2^h := by
  refine ⟨5 * (3*(c+1)+1), fun h hh => ?_⟩
  have hp : 0 < rows h := Nat.two_pow_pos _
  have lt : 3*(c+1) < rows h := lt_of_le_of_lt (by omega : 3*(c+1) ≤ h / 5)
    Nat.lt_two_pow_self
  have le : c * rows h + 1 ≤ (c+1)*rows h := by rw [add_mul,one_mul]; omega
  calc
    _ ≤ 3 * rows h * ((c+1) * rows h) := Nat.mul_le_mul (by omega) le
    _ = 3 * (c+1) * (rows h * rows h) := by ring
    _ < rows h * (rows h * rows h) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ ≤ 2 ^ h := by
      unfold rows
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A single base width suffices at every level, including the input
prefix and return trip. Constants may depend on the fixed program. -/
theorem sufficiently_large (a d c : ℕ) :
    ∃ H, 4 ≤ H ∧ ∀ h ≥ H, 4 * (a * (2*h+1)^d) < rows h ∧
      (rows h+2) * (c * rows h+1) < 2^h ∧ 200*h < 2^h := by
  obtain ⟨n,hn⟩ := time_room (4*a) d
  obtain ⟨m,hm⟩ := witness_room c
  obtain ⟨z,hz⟩ := eventually_exponential 200 1
  refine ⟨n+m+z+4,by omega,fun h hh => ?_⟩
  rw [← mul_assoc]
  exact ⟨hn _ (by omega),hm _ (by omega),by simpa using hz h (by omega)⟩

open Nat.Partrec.Code

/-- The diagonal program c has exactly the semantics D c. Each finite
collection of queries to a total such program has a common cutoff. -/
theorem diagonal {D : Code → ℕ → ℕ} (hD : Computable₂ D) :
    ∃ c : Code, (∀ x, c.eval x = Part.some (D c x)) ∧
      ∀ s : Finset ℕ, ∃ t, ∀ n ≥ t, ∀ x ∈ s, evaln n c x = some (D c x) := by
  obtain ⟨c,h⟩ := fixed_point₂ (f := fun c x => Part.some (D c x)) hD.partrec
  refine ⟨c,fun x => congrFun h x,fun s => ?_⟩
  have all (x) : ∃ t, D c x ∈ evaln t c x := evaln_complete.mp (by simp [h])
  choose f hf using all
  refine ⟨s.sup f,fun n hn x hx => evaln_mono ((Finset.le_sup hx).trans hn) (hf x)⟩

end ShortGroups.Room
