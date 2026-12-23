import ShortGroups.StabilitySwap
import Mathlib.Tactic.Group

/-!
A compressed lift is determined up to a single row. Two different
omissions therefore determine the full lift uniquely. In checking
consistency of three such choices it suffices to look at one row.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

variable {s t u : Fin n} {a b c d g h : St n R}

def Agree (s : Fin n) (a b : St n R) := a * b⁻¹ ∈ rowStrip s
def Normalizes (s : Fin n) (a : St n R) := a ∈ Subgroup.normalizer (rowStrip s)

theorem Agree.refl (s : Fin n) (a : St n R) : Agree s a a := by
  simp [Agree]

theorem Agree.symm (e : Agree s a b) : Agree s b a := by
  simpa [Agree] using (rowStrip s).inv_mem e

theorem Agree.trans (e : Agree s a b) (f : Agree s b c) : Agree s a c := by
  simpa [Agree,mul_assoc] using (rowStrip s).mul_mem e f

theorem Normalizes.conj (e : Normalizes s a) (f : b ∈ rowStrip s) :
    a * b * a⁻¹ ∈ rowStrip s := (Subgroup.mem_normalizer_iff.mp e b).mp f

theorem Normalizes.mul (e : Normalizes s a) (f : Normalizes s b) : Normalizes s (a*b) :=
  (Subgroup.normalizer (rowStrip s)).mul_mem e f

theorem Normalizes.inv (e : Normalizes s a) : Normalizes s a⁻¹ :=
  (Subgroup.normalizer (rowStrip s)).inv_mem e

theorem normalizes_of_away (e : a ∈ away s) : Normalizes s a := away_le_row_normalizer s e

theorem normalizes_of_row (e : a ∈ rowStrip s) : Normalizes s a := Subgroup.le_normalizer e

theorem Agree.mul (e : Agree s a b) (f : Agree s c d) (n : Normalizes s b) :
    Agree s (a*c) (b*d) := by
  unfold Agree
  rw [show (a*c)*(b*d)⁻¹ = (a*b⁻¹) * (b*(c*d⁻¹)*b⁻¹) by group]
  exact (rowStrip s).mul_mem e (n.conj f)

theorem Agree.inv (e : Agree s a b) (n : Normalizes s b) : Agree s a⁻¹ b⁻¹ := by
  unfold Agree
  rw [show a⁻¹ * b⁻¹⁻¹ = b⁻¹ * (b*a⁻¹) * b⁻¹⁻¹ by group]
  exact n.inv.conj e.symm

theorem Agree.unique (st : s ≠ t) (e : Agree s a b) (f : Agree t a b) : a = b :=
  mul_inv_eq_one.mp (row_one e (row_fixed_else f st))

theorem Agree.triangle (st : s ≠ t) (su : s ≠ u) (e : Agree s a b)
    (f : Agree t a c) (k : Agree u b c) : a = b := by
  apply mul_inv_eq_one.mp
  apply row_one e
  have E := (rowFixed s).mul_mem (row_fixed_else f st) (row_fixed_else k.symm su)
  simpa [←map_mul,mul_assoc] using E

theorem glue {P : Fin n → Prop} (z : Fin n → St n R)
    (hpair : ∀ s t, P s → P t → s ≠ t → ∃ k, Agree s k (z s) ∧ Agree t k (z t))
    (two : ∃ s t, P s ∧ P t ∧ s ≠ t) : ∃ k, ∀ s, P s → Agree s k (z s) := by
  obtain ⟨s,t,hs,ht,st⟩ := two
  obtain ⟨k,ks,kt⟩ := hpair s t hs ht st
  refine ⟨k,?_⟩
  intro u hu
  rcases eq_or_ne s u with rfl | su
  · exact ks
  rcases eq_or_ne t u with rfl | tu
  · exact kt
  obtain ⟨l,ls,lu⟩ := hpair s u hs hu su
  obtain ⟨m,mt,mu⟩ := hpair t u ht hu tu
  rw [Agree.triangle st su (ks.trans ls.symm) (kt.trans mt.symm) (lu.trans mu.symm)]
  exact lu

variable [CharP R 2]

theorem compressed_normalizes (hn : 3 ≤ n) (st : s ≠ t)
    (ha : a ∈ away t) (fa : Fix s a) :
    Normalizes s a := by
  obtain ⟨r,rr,ra,fr⟩ := row_clear st ha fa
  have he := swap_core st ((away t).mul_mem ra ha) ((row_self rr).mul fa) fr
  have e := swap_normalizes hn st ((away t).mul_mem ra ha) he
  simpa only [inv_mul_cancel_left] using (normalizes_of_row rr).inv.mul e

theorem full_normalizes (hn : 3 ≤ n) (st : s ≠ t)
    (ha : a ∈ away t) (fa : Fix s a) (fg : Fix s g) (e : Agree t g a) :
    Normalizes s g := by
  have h := normalizes_of_away (row_away_of_fix e st.symm (fg.mul fa.inv))
  simpa only [inv_mul_cancel_right] using h.mul (compressed_normalizes hn st ha fa)

/-- Two compressed lifts agree after restoring the omitted row on
each side. Their common part is unchanged by swapping the two indices. -/
theorem glue_pair (hn : 3 ≤ n) (st : s ≠ t)
    (ha : a ∈ away t) (fa : Fix s a) (fb : Fix t b)
    (swap : exchange st a = b) (fg : Fix s g) (fh : Fix t h)
    (e : Agree t g a) (f : Agree s h b) : ∃ k, Agree s k g ∧ Agree t k h := by
  obtain ⟨r,rr,ra,fr⟩ := row_clear st ha fa
  have he := swap_core st ((away t).mul_mem ra ha) ((row_self rr).mul fa) fr
  rw [map_mul,swap] at he
  let L := g * a⁻¹
  let M := h * b⁻¹
  have l : Normalizes s L := normalizes_of_away (row_away_of_fix e st.symm (fg.mul fa.inv))
  have m : Normalizes t M := normalizes_of_away (row_away_of_fix f st (fh.mul fb.inv))
  refine ⟨M * L * (r*a),?_,?_⟩
  · unfold Agree
    rw [show M * L * (r*a) * g⁻¹ = M * (L * r * L⁻¹) by unfold L; group]
    exact (rowStrip s).mul_mem f (l.conj rr)
  · unfold Agree
    rw [←he,show M * L * (exchange st r * b) * h⁻¹ = M * (L * exchange st r) * M⁻¹ by
      unfold M; group]
    exact m.conj ((rowStrip t).mul_mem e (exchange_rows hn st rr))


end
end ShortGroups.Stability
