import ShortGroups.WordSystem

/-!
Iteration of the one-level comparison. A halting computation has a
possibly ambiguous range between the guaranteed negative and positive
tests. Only the two ends of that range are needed.

For boundedness, go high enough that the positive test is guaranteed
and decode downwards. For length, stop just before the first level
where that test might succeed. This last safe expansion alone gives
a word at least as long as the computation.
-/

namespace ShortGroups.Colored
noncomputable section
open WordGrading OddPhases

structure Steps (D K : ℕ) (u : Option ℕ) (H : ℕ → ℕ)
    {X : ℕ → Type} (T : ∀ j, Transfer.Table (X j)) where
  grow : 2 ≤ D
  kpos : 1 ≤ K
  start : 1 ≤ H 0
  next : ∀ j, H (j+1) = D * H j
  ample : ∀ j, K * (D * (D * H j)) ≤ 2 ^ H j
  layer : ∀ j, Layer (fromTable (T j)) (fromTable (T (j+1)))
  stop : ∀ j t, u = some t → t ≤ D * H j → Bounded (T j)
  idle : ∀ j, ∃ w, (T j).Survives w ∧ 1 ≤ w.length
  expand : ∀ j, (∀ t, u = some t → K * (D * H j) < t) →
    ∀ w, (T (j+1)).Survives w → 1 ≤ w.length →
      ∃ v, (T j).Survives v ∧ w.length ≤ v.length ∧ 2 ^ H j ≤ v.length

theorem bounded_of_layer {A B : Type} {T : Transfer.Table A} {U : Transfer.Table B}
    (f : Layer (fromTable T) (fromTable U)) (h : Bounded U) : Bounded T := by
  obtain ⟨n,hn⟩ := h
  refine ⟨f.need n,?_⟩
  intro w hw
  apply lt_of_not_ge
  intro le
  have large := f.read_long hw le
  exact (hn _ (f.survives _ hw (max_le_iff.mp le).1)).not_ge large

namespace Steps
variable {D K : ℕ} {u : Option ℕ} {H : ℕ → ℕ} {X : ℕ → Type}
    {T : ∀ j, Transfer.Table (X j)} (S : Steps D K u H T)
include S

theorem phases : HasPhases (T 0) :=
  let layers : OddPhases.Hierarchy := ⟨fun j => fromTable (T j),S.layer⟩
  layers.arbitrarily_large (rulebook (T 0))

theorem height (j : ℕ) : j + 1 ≤ H j := by
  induction j with
  | zero => exact S.start
  | succ j ih =>
    rw [S.next]
    exact (by omega : j+1+1 ≤ 2 * H j).trans (Nat.mul_le_mul_right _ S.grow)

theorem halt {t : ℕ} (ht : u = some t) : Bounded (T 0) := by
  have down (j : ℕ) : Bounded (T j) → Bounded (T 0) := by
    induction j with
    | zero => exact id
    | succ j ih => exact fun b => ih (bounded_of_layer (S.layer j) b)
  apply down t
  apply S.stop t t ht
  rw [← S.next]
  exact (Nat.le_succ _).trans ((Nat.le_succ _).trans (S.height _))

theorem expand_to_zero (j : ℕ)
    (early : ∀ i < j, ∀ t, u = some t → K * (D * H i) < t)
    (w : List (X j)) (live : (T j).Survives w) (pos : 1 ≤ w.length) :
    ∃ v, (T 0).Survives v ∧ w.length ≤ v.length := by
  induction j with
  | zero => exact ⟨w,live,le_rfl⟩
  | succ j ih =>
    obtain ⟨b,hb,le,_⟩ := S.expand j (early j (Nat.lt_succ_self _)) w live pos
    obtain ⟨v,hv,len⟩ := ih (fun i hi => early i (by omega)) b hb (pos.trans le)
    exact ⟨v,hv,le.trans len⟩

theorem at_least (j : ℕ)
    (early : ∀ i ≤ j, ∀ t, u = some t → K * (D * H i) < t) :
    ∃ w, (T 0).Survives w ∧ 2^H j ≤ w.length := by
  obtain ⟨u,hu,lu⟩ := S.idle (j+1)
  obtain ⟨v,hv,uv,lv⟩ := S.expand j (early j le_rfl) u hu lu
  obtain ⟨w,hw,vw⟩ :=
    S.expand_to_zero j (fun i hi => early i hi.le) v hv (lu.trans uv)
  exact ⟨w,hw,lv.trans vw⟩

theorem bounded : Bounded (T 0) ↔ u ≠ none := by
  constructor
  · rintro ⟨n,hn⟩ he
    obtain ⟨w,hw,le⟩ := S.at_least n (by simp [he])
    have := (S.height n).trans (Nat.lt_two_pow_self.le.trans le)
    exact (hn w hw).not_ge ((Nat.le_succ n).trans this)
  · intro hu
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hu
    exact S.halt ht

/-- Let j+1 be the first level whose clock could see the halt.
The expansion from that level through j is safe, and has width at
least t by the margin at j. -/
theorem long {t : ℕ} (h : u = some t) (ht : K * (D * H 0) < t) :
    ∃ w, (T 0).Survives w ∧ t ≤ w.length := by
  have E : ∃ j, t ≤ K * (D * H j) := by
    refine ⟨t,?_⟩
    rw [← S.next]
    exact (le_trans (by omega : t ≤ t+1+1) (S.height (t+1))).trans
      (Nat.le_mul_of_pos_left _ S.kpos)
  have f := Nat.find_spec E
  cases e : Nat.find E with
  | zero => rw [e] at f; exact (ht.not_ge f).elim
  | succ j =>
    rw [e,S.next j] at f
    have early (i) (hi : i ≤ j) (r) (hr : u = some r) : K * (D * H i) < r := by
      obtain rfl := Option.some.inj (h.symm.trans hr)
      exact lt_of_not_ge (Nat.find_min E (show i < Nat.find E by omega))
    obtain ⟨w,hw,le⟩ := S.at_least j early
    exact ⟨w,hw,(f.trans (S.ample j)).trans le⟩

end Steps
end
end ShortGroups.Colored
