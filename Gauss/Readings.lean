import Gauss.Recognition

/-!
Two readings of the column headed by the absolute norms. Here
`record false` is the proposed reading, `record true` the alternative.
Theorems about the real embedding are consequences of the finite
certificates and play no role in the uniqueness proof.
-/
namespace Gauss.Reconstruction
open Gauss.Descent Gauss.Ledger

variable {x y v : Triple} {d : ℤ} {i : ℕ} {ν : ℝ}

/-- The centered monic link between absolute norms 4 and 72 is unique
up to a simultaneous change of sign of the divisor and output. -/
theorem four_to_seventy_two (h : Step x y v d)
    (hx : |norm 41 x| = 4) (hy : |norm 41 y| = 72) : v = Ending.l ∧ |d| = 2 := by
  exact of_decide_eq_true (sound_aux h hx hy (by decide) (by decide) (by decide)
    (by simp [adj]) (by simp) first_tail)

/-- The final monic factor and the divisor 24 are forced.
No coefficient is supplied apart from monicity. -/
theorem seventy_two_to_one {x y v : Triple} {d : ℤ} (h : Step x y v d)
    (hx : |norm 41 x| = 72) (hy : |norm 41 y| = 1) : v = Ending.r ∧ |d| = 24 := by
  obtain ⟨hD,_,ha⟩ := h.bounds (by omega) (by omega) (by omega)
  have he := norm_step h.product
  rw [hx,hy,mul_one] at he
  have hm : 72 % |d| = 0 := Int.emod_eq_zero_of_dvd (hx ▸ h.dvd)
  have ht : |d|^3 % 72 = 0 := Int.emod_eq_zero_of_dvd ⟨|norm 41 v|, he.symm⟩
  have hc : (72 * v.a^3 - |d|^3) % 41 = 0 ∨ (72 * v.a^3 + |d|^3) % 41 = 0 := by
    have H : 41 ∣ (72 * v.a^3 - 72 * norm 41 v) := by
      refine ⟨-72*(v.b^3 + 41*v.c^3 - 3*v.a*v.b*v.c), ?_⟩
      simp only [Descent.norm]
      ring
    rcases le_total 0 (norm 41 v) with hp|hp
    · left
      rw [abs_of_nonneg hp] at he
      rw [← he]
      exact Int.emod_eq_zero_of_dvd H
    · right
      rw [abs_of_nonpos hp] at he
      rw [← he, mul_neg, ← sub_eq_add_neg]
      exact Int.emod_eq_zero_of_dvd H
  have hd := abs_pos.mpr h.ne
  have hb := h.centered
  have hba := le_abs_self v.b
  have hbb := neg_le_abs v.b
  have haa := abs_le.mp ha
  let j := (|d|-1).toNat
  have hj : (j:ℤ)+1 = |d| := by unfold j; omega
  have hj' := List.all_eq_true.mp second_tail j (List.mem_range.mpr (by unfold j; omega))
  dsimp only at hj'
  rw [hj, if_pos ⟨hm, ht⟩] at hj'
  let i := (v.a + 150).toNat
  have hi : (i:ℤ) - 150 = v.a := by unfold i; omega
  have hi' := List.all_eq_true.mp hj' i (List.mem_range.mpr (by unfold i; omega))
  rw [hi, if_pos hc] at hi'
  let k := (v.b + |d|/2).toNat
  have hk : (k:ℤ) - |d|/2 = v.b := by unfold k; omega
  have hk' := List.all_eq_true.mp hi' k (List.mem_range.mpr (by unfold k j; omega))
  rw [hk, show (⟨v.a,v.b,1⟩ : Triple) = v by exact Triple.ext rfl rfl h.monic.symm,
    if_pos ⟨hb,he⟩] at hk'
  exact of_decide_eq_true hk'

/-- A separate statement without the slope restriction, given the
penultimate multiplier. -/
theorem two_forced (he : mul 41 x Ending.l = scale d y)
    (hx : |norm 41 x| = 4) (hy : |norm 41 y| = 72) : |d| = 2 := by
  have hn := norm_step he
  rw [hx, hy, show |norm 41 Ending.l| = 144 by decide] at hn
  apply (show Odd 3 by decide).strictMono_pow.injective
  linarith

structure Verified (e f : Entry) (alt : Bool) (i : ℕ) : Prop where
  primitive : Primitive e.t
  input : |norm 41 e.t| = e.M
  large : 1 < e.M
  index : content (adj 41 e.t) = e.g
  divisor : |e.d| * e.g = e.M
  link : Step e.t f.t e.v e.d
  full : content (mul 41 e.t e.v) = |e.d|
  estimate : |mid e| + err e < 10000 * |e.d|
  strict : 2*(|mid e|+err e) < 10000*|e.d| ∨ 10000*|e.d| < 2*(|mid e|-err e)
  bounded : e.M ≤ 72
  positive : 0 < f.t.a
  output : |norm 41 f.t| = f.M
  next_bound : f.M ≤ 72
  low : 14 ≤ i → (if i = 29 then 2 else 3) ≤ |e.d|
  excess : 10000 * |e.d| < 2*(|mid e|-err e) ↔ i = 4 ∨ i = 15 ∨ i = (if alt then 26 else 25)

private theorem extract {f : ℕ → Bool} (h : (List.range 30).all (fun j => f (j+1)) = true)
    (hi : 1 ≤ i) (hj : i ≤ 30) : f i = true := by
  have hf := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hi] at hf

theorem checked (alt : Bool) (hi : 1 ≤ i) (hj : i ≤ 30) :
    Verified (record alt i) (record alt (i+1)) alt i := by
  have cert := extract (verify alt) hi hj
  simp only [checkStep, Entry.check, separated, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨⟨⟨hp,hx,hl,hg,hd,he,hf,hb,hr⟩,hs⟩,hM,ha,hy,hm,ho,hE⟩ := cert
  refine ⟨primitive_iff_content.mpr hp,hx,hl,hg,hd,⟨?_,rfl,hb,he⟩,hf,hr,hs,hM,ha,hy,hm,ho,hE⟩
  intro hz
  simp only [hz,abs_zero,zero_mul] at hd
  omega

variable {e f : Entry} {alt : Bool}

/-- The rational bounds in the two finite tests imply strict real
contraction and separate each ratio from one half. -/
theorem Verified.real (h : Verified e f alt i) (hν : ν^3 = 41) :
    |eval ν e.v| < |(e.d:ℝ)| ∧
    (if i = 4 ∨ i = 15 ∨ i = (if alt then 26 else 25)
      then |(e.d:ℝ)| < 2*|eval ν e.v| else 2*|eval ν e.v| < |(e.d:ℝ)|) := by
  have hb := enclosure hν e
  have hh := (abs_sub_abs_le_abs_sub _ _).trans hb
  rw [abs_sub_comm] at hb
  have hl := (abs_sub_abs_le_abs_sub _ _).trans hb
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10000)] at hh hl
  constructor
  · have he : |(mid e : ℝ)| + err e < 10000 * |(e.d:ℝ)| := by exact_mod_cast h.estimate
    linarith
  by_cases hi : i = 4 ∨ i = 15 ∨ i = (if alt then 26 else 25)
  · rw [if_pos hi]
    have H : 10000 * |(e.d:ℝ)| < 2*(|(mid e:ℝ)| - err e) := by exact_mod_cast h.excess.mpr hi
    linarith
  · rw [if_neg hi]
    have H : 2*(|(mid e:ℝ)| + err e) < 10000 * |(e.d:ℝ)| := by
      exact_mod_cast h.strict.resolve_right (mt h.excess.mp hi)
    linarith

theorem Verified.decrease (h : Verified e f alt i) (hν : ν^3 = 41) :
    |eval ν f.t| < |eval ν e.t| := by
  have h0 : 0 < |eval ν e.t| := by
    refine abs_pos.mpr fun H => h.primitive.nonzero (FortyOne.eval_inj hν ?_)
    simpa [eval, const] using H
  have hd : 0 < |(e.d:ℝ)| := abs_pos.mpr (by exact_mod_cast h.link.ne)
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← abs_mul, ← eval_scale, ← h.link.product, eval_mul (by exact_mod_cast hν), abs_mul,
    mul_comm |eval ν e.t|]
  exact mul_lt_mul_of_pos_right (h.real hν).1 h0

theorem links (hν : ν^3 = 41) (alt : Bool) (hi : 14 ≤ i) (hj : i < 31) :
    Gap.Link ν i (record alt i).t (record alt (i+1)).t := by
  have h := checked alt (by omega : 1 ≤ i) (by omega)
  exact ⟨_,_,h.low hi,h.link.monic,h.link.centered,(h.real hν).1,h.link.product⟩

theorem late_rows (hν : ν^3 = 41) (alt : Bool) :
    (record alt 31).t = scale (-1) FortyOne.w ∧
    (record alt 29).t = mul 41 (adj 41 Ending.p) FortyOne.w := by
  let T := fun i => (record alt i).t
  have hs : T 14 = Gap.start := by cases alt <;> decide
  have hu : |norm 41 (T 31)| = 1 := by cases alt <;> decide
  have hx : |norm 41 (T 29)| = 4 := by cases alt <;> decide
  have hg : 2 ∣ content (adj 41 (T 29)) := by cases alt <;> decide
  have hend := Gap.endpoint hν T hs hu (fun _ => links hν alt)
  have h29 := Ending.row29 hν T hs (fun _ hi hj => links hν alt hi (by omega)) hx hg
  constructor
  · exact hend.resolve_left (by cases alt <;> decide)
  · exact h29.resolve_right (by cases alt <;> decide)

end Gauss.Reconstruction
