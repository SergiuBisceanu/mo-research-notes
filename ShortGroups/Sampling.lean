import ShortGroups.Tower
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
The immutable track of the block construction.

Level `j + 1` reads the first symbol of each of the first `2 * width H j`
children. The packet on the bottom track is permuted once. As soon as two
delimiters fit in a window, the sampled symbols are already in packet order.
-/

noncomputable section

namespace ShortGroups.Sampling

/-- Distance on the bottom track between the starts of neighboring level-`j` cells. -/
noncomputable def stride (H : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => stride H j * blockSize H j

theorem window_fits (h : ℕ) : 2 * h ≤ 2 ^ h := by
  cases h with
  | zero => decide
  | succ h =>
    have : h < 2 ^ h := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

variable {H : ℕ}

theorem stride_odd (hH : 4 ≤ H) (j : ℕ) : Odd (stride H j) := by
  induction j with
  | zero => exact odd_one
  | succ j ih =>
    have hh : width H j ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < H) (Nat.two_pow_pos j))
    exact ih.mul ((even_two.pow_of_ne_zero hh).add_one)

theorem width_mono {j k : ℕ} (hjk : j ≤ k) : width H j ≤ width H k :=
  Nat.mul_le_mul_left H (Nat.pow_le_pow_right (by decide) hjk)

theorem level_lt_width (hH : 4 ≤ H) (j : ℕ) : j < width H j :=
  Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < H))

variable {m : ℕ}

/-- Each block length supplies the next factor in a difference of squares. -/
theorem stride_formula (H m j : ℕ) :
    (1 - 2 ^ H : ZMod (2 ^ m)) * stride H j = 1 - 2 ^ width H j := by
  induction j with
  | zero => simp [stride, width]
  | succ j ih =>
    rw [stride, Nat.cast_mul, ← mul_assoc, ih, blockSize, Nat.cast_add, Nat.cast_pow,
      Nat.cast_one, Nat.cast_ofNat, width_succ, two_mul, pow_add]
    ring

private theorem stable_from {j : ℕ} (hm : m ≤ width H j) {k : ℕ} (h : j ≤ k) :
    (stride H k : ZMod (2 ^ m)) = stride H j := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have he := ZMod.natCast_pow_eq_zero_of_le 2 (hm.trans (width_mono hjk))
    rw [stride, blockSize, Nat.cast_mul, ih, Nat.cast_add, Nat.cast_one, Nat.cast_pow, he,
      zero_add, mul_one]

/-- At every width whose window can hold two markers the same multiplier works. -/
theorem stride_stable (hH : 4 ≤ H) {j : ℕ} (hlen : 2 ^ m < 2 * width H j) :
    (stride H j : ZMod (2 ^ m)) = stride H m := by
  have hm : m ≤ width H j := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h.le))
      (hlen.trans_le (window_fits _))
  rcases Nat.le_total j m with h | h
  · exact (stable_from hm h).symm
  · exact stable_from (level_lt_width hH m).le h

/-- Multiplication by any stride permutes the `2^m` phases, including early levels. -/
def perm (hH : 4 ≤ H) (m j : ℕ) : Equiv.Perm (ZMod (2 ^ m)) :=
  (ZMod.unitOfCoprime (stride H j)
    ((Nat.coprime_two_right.mpr (stride_odd hH j)).pow_right m)).mulLeft

theorem perm_apply (hH : 4 ≤ H) (j : ℕ) (x : ZMod (2 ^ m)) :
    perm hH m j x = (stride H j : ZMod (2 ^ m)) * x := rfl

variable {α : Type*}

/-- The bottom packet uses the inverse of the stabilized permutation. -/
def encode (hH : 4 ≤ H) (w : ZMod (2 ^ m) → α) (x : ZMod (2 ^ m)) : α :=
  w ((perm hH m m).symm x)

/-- The sign at bottom position `x` can be read directly from the packet. -/
theorem encode_formula (hH : 4 ≤ H) (w : ZMod (2 ^ m) → α) (x : ZMod (2 ^ m)) :
    encode hH w x = w ((1 - 2 ^ H) * x) := by
  have hz : (2 : ZMod (2 ^ m)) ^ width H m = 0 := by
    simpa using ZMod.natCast_pow_eq_zero_of_le 2 (level_lt_width hH m).le
  apply congrArg w
  rw [Equiv.symm_apply_eq, perm_apply, ← mul_assoc, mul_comm (stride H m : ZMod (2 ^ m)),
    stride_formula, hz, sub_zero, one_mul]

def sample (hH : 4 ≤ H) (w : ZMod (2 ^ m) → α)
    (j : ℕ) (x : ZMod (2 ^ m)) (i : ℕ) : α :=
  encode hH w (x + perm hH m j i)

/-- Taking first symbols through one further block multiplies the stride by its length. -/
theorem sample_succ (hH : 4 ≤ H) (w : ZMod (2 ^ m) → α)
    (j : ℕ) (x : ZMod (2 ^ m)) (i : ℕ) :
    sample hH w (j + 1) x i = sample hH w j x (blockSize H j * i) := by
  simp only [sample, perm_apply, stride, Nat.cast_mul, mul_assoc]

variable {hH : 4 ≤ H} {w : ZMod (2 ^ m) → α} {mark : α}
    {j i d : ℕ} {x : ZMod (2 ^ m)}

/-- There is a unique marker in the packet, in position zero. -/
def Marked (w : ZMod (2 ^ m) → α) (mark : α) : Prop :=
  ∀ y, w y = mark ↔ y = 0

theorem marker_iff (hw : Marked w mark) :
    sample hH w j x i = mark ↔ x + perm hH m j i = 0 := by
  rw [sample, encode, hw, Equiv.symm_apply_eq, perm_apply hH m 0, mul_zero]

theorem return_iff (hw : Marked w mark) (hi : sample hH w j x i = mark) :
    sample hH w j x (i + d) = mark ↔ 2 ^ m ∣ d := by
  have h := (marker_iff hw).mp hi
  rw [marker_iff hw, Nat.cast_add, perm_apply, mul_add, ← add_assoc,
    ← perm_apply hH j (i : ZMod (2 ^ m)), h, zero_add,
    ← perm_apply hH j (d : ZMod (2 ^ m)), ← ZMod.natCast_eq_zero_iff d]
  have h0 := perm_apply hH j (0 : ZMod (2 ^ m))
  rw [mul_zero] at h0
  exact (perm hH m j).injective.eq_iff' h0

theorem marker_distance (hw : Marked w mark) (hi : sample hH w j x i = mark)
    (hd : 0 < d) (hi' : sample hH w j x (i + d) = mark) : 2 ^ m ≤ d :=
  Nat.le_of_dvd hd ((return_iff hw hi).mp hi')

theorem first_return (hw : Marked w mark) (hi : sample hH w j x i = mark) :
    IsLeast {d : ℕ | 0 < d ∧ sample hH w j x (i + d) = mark} (2 ^ m) :=
  ⟨⟨Nat.two_pow_pos m, (return_iff hw hi).mpr (dvd_refl _)⟩,
    fun _ hd => marker_distance hw hi hd.1 hd.2⟩

/-- No short window can trigger a read of a different packet. -/
theorem decode (hw : Marked w mark) (hi : sample hH w j x i = mark)
    (hd : 0 < d) (hi' : sample hH w j x (i + d) = mark)
    (hfit : i + d < 2 * width H j) (k : ℕ) :
    sample hH w j x (i + k) = w k := by
  have hm : 2 ^ m < 2 * width H j :=
    (marker_distance hw hi hd hi').trans_lt (by omega)
  have h := (marker_iff hw).mp hi
  rw [sample, Nat.cast_add, perm_apply, mul_add, ← add_assoc,
    ← perm_apply hH j (i : ZMod (2 ^ m)), h, zero_add, stride_stable hH hm,
    ← perm_apply hH m (k : ZMod (2 ^ m)), encode, Equiv.symm_apply_apply]

/-- A window of two periods reads a complete packet from any starting phase. -/
theorem packet_visible (hH : 4 ≤ H) (hw : Marked w mark) (x : ZMod (2 ^ m))
    (hbig : 2 ^ m ≤ width H j) :
    ∃ i : ℕ, i + 2 ^ m < 2 * width H j ∧ sample hH w j x i = mark ∧
      sample hH w j x (i + 2 ^ m) = mark ∧
      ∀ k : ℕ, sample hH w j x (i + k) = w k := by
  let a := (perm hH m j).symm (-x)
  have ha := ZMod.val_lt a
  have hi : sample hH w j x a.val = mark := by
    rw [marker_iff hw, ZMod.natCast_zmod_val]
    exact (congrArg (x + ·) ((perm hH m j).apply_symm_apply (-x))).trans (add_neg_cancel x)
  have hfit : a.val + 2 ^ m < 2 * width H j := by omega
  have hi' := (return_iff (d := 2 ^ m) hw hi).mpr (dvd_refl _)
  exact ⟨a.val, hfit, hi, hi', decode hw hi (Nat.two_pow_pos m) hi' hfit⟩


/-- Symbols strictly between two markers at distance `d`. -/
def between (u : ℕ → α) (i d : ℕ) : List α :=
  (List.range (d - 1)).map fun k => u (i + (k + 1))

/-- The packet with its initial marker removed. -/
def body (w : ZMod (2 ^ m) → α) : List α :=
  (List.range (2 ^ m - 1)).map fun k => w ((k + 1 : ℕ) : ZMod (2 ^ m))

/-- The local test can use any pair of consecutive delimiters inside the window.
The predicate on the intervening list can include a time bound. -/
def Trigger (halts : List α → Prop) (mark : α) (n : ℕ) (u : ℕ → α) : Prop :=
  ∃ i d : ℕ, 0 < d ∧ i + d < n ∧ u i = mark ∧ u (i + d) = mark ∧
    (∀ e : ℕ, 0 < e → e < d → u (i + e) ≠ mark) ∧ halts (between u i d)

theorem consecutive_gap (hw : Marked w mark) (hi : sample hH w j x i = mark)
    (hd : 0 < d) (hi' : sample hH w j x (i + d) = mark)
    (hgap : ∀ e : ℕ, 0 < e → e < d → sample hH w j x (i + e) ≠ mark) :
    d = 2 ^ m := by
  apply Nat.le_antisymm _ (marker_distance hw hi hd hi')
  exact Nat.le_of_not_gt fun h => hgap _ (Nat.two_pow_pos _) h (first_return hw hi).1.2

theorem between_eq_body (hw : Marked w mark) (hi : sample hH w j x i = mark)
    (hfit : i + 2 ^ m < 2 * width H j) :
    between (sample hH w j x) i (2 ^ m) = body w := by
  have he := decode hw hi (Nat.two_pow_pos m) (first_return hw hi).1.2 hfit
  simp only [between, body, he]

variable {halts : List α → Prop}

/-- At any width a successful local test certifies the actual packet. -/
theorem trigger_sound (hw : Marked w mark)
    (ht : Trigger halts mark (width H (j + 1)) (sample hH w j x)) :
    halts (body w) := by
  rw [width_succ] at ht
  obtain ⟨i, d, hd, hfit, hi, hi', hgap, htest⟩ := ht
  have e := consecutive_gap hw hi hd hi' hgap
  subst d
  rwa [between_eq_body hw hi hfit] at htest

/-- Two full periods suffice for the local test to agree with the predicate
on the entire packet, for every phase. -/
theorem trigger_iff (hH : 4 ≤ H) (hw : Marked w mark) (x : ZMod (2 ^ m))
    (hbig : 2 * 2 ^ m ≤ width H (j + 1)) :
    Trigger halts mark (width H (j + 1)) (sample hH w j x) ↔ halts (body w) := by
  refine ⟨trigger_sound hw, fun htest => ?_⟩
  rw [width_succ] at hbig ⊢
  obtain ⟨i, hfit, hi, hi', _⟩ := packet_visible (j := j) hH hw x (by omega)
  refine ⟨i, 2 ^ m, Nat.two_pow_pos m, hfit, hi, hi', ?_, ?_⟩
  · intro e he hlt heq
    exact (Nat.not_le_of_lt hlt) (marker_distance hw hi he heq)
  · rwa [between_eq_body hw hi hfit]

end ShortGroups.Sampling
