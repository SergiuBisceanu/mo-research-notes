import ShortGroups.Storage

/-!
Parallel copies share the first row of the guess array. The private
transcript of copy j occupies row j+1. Splitting a successful assignment
and joining a family of transcripts are inverse on every address read by
an active copy.
-/

noncomputable section

namespace ShortGroups.Raw.Standard.Wiring

open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open Label Arithmetic

variable {g h : ℕ}

private theorem other {p : Prop} [Decidable p] {x : p → Wire g} {y : ¬p → Wire g} {z}
    (h : dite p x y = z) (ne : ∀ a, x a ≠ z) : ∃ a, y a = z := by
  by_cases hp : p
  · exact (ne hp ((dif_pos hp).symm.trans h)).elim
  · exact ⟨hp,(dif_neg hp).symm.trans h⟩

private theorem short_guess {j i k : ℕ} (e : source g j i = .inr (.guess k)) : k < 10*g := by
  unfold source at e
  iterate 8
    obtain ⟨_,e⟩ := other e (fun _ h => by cases h)
  split at e
  · cases e; omega
  split at e
  · cases e
  split at e
  · cases e
  split at e <;> cases e

private def shared (q : Query g) (f : Index h → Bool) : Fin (10*g) → Bool :=
  fun i => q.lookup f (.guess i.val)

private def row (q : Query g) (f : Index h → Bool) (j : ℕ) : Fin (count h) → Bool :=
  fun i => q.lookup f (.guess ((j+1)*count h+i.val))

private theorem source_eq (q : Query g) (f : Index h → Bool) (j i : ℕ) :
    supply (source g j i) (q.lookup f (read (source g j i))) =
      (Record.mk q (shared q f) j).bit i := by
  rw [Record.bit]
  cases e : source g j i with
  | inl => rfl
  | inr a =>
    cases a with
    | mode | arity | slot => rfl
    | sign b i t =>
      cases h : b && !q.arity <;> simp only [read,supply,Query.lookup,Record.eval,Query.norm,h] <;>
        cases t <;> rfl
    | guess k =>
      simp only [supply,read,Record.eval,Env.readBit,short_guess e,dif_pos,shared]

private theorem route_eq (q : Query g) (f : Index h → Bool) (j : ℕ)
    (a : Address (count h)) :
    supply (route g j a) (q.lookup f (read (route g j a))) =
      Addressable.Layout.assemble ((Record.mk q (shared q f) j).data (count h))
        (row q f j) a := by
  cases a with
  | data _ _ p => exact source_eq q f j p.val
  | certificate => rfl

private theorem count_sq (even : Even h) : count h * count h = 2^h := by
  obtain ⟨k,rfl⟩ := even
  rw [count,← pow_add,show (k+k)/2 + (k+k)/2 = k+k by omega]

private theorem slot_lt (even : Even h) {r : ℕ} (hr : r < count h) (i : Fin (count h)) :
    r*count h + i.val < 2^h := by
  rw [← count_sq even]
  exact (Nat.add_lt_add_left i.isLt _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr)

private theorem div_slot (r : ℕ) (i : Fin (count h)) :
    (r*count h + i.val) / count h = r := by
  rw [Nat.mul_comm,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt i.isLt,Nat.add_zero]

private theorem mod_slot (r : ℕ) (i : Fin (count h)) :
    (r*count h + i.val) % count h = i.val := by
  rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

private def verifies (c : Base h) (q : Query (2*h)) (w : Fin (10*(2*h)) → Bool) (j : ℕ)
    (cert : Fin (count h) → Bool) :=
  ∀ i, (c i).truth (fun k => Addressable.bit
    (Addressable.Layout.assemble ((Record.mk q w j).data (count h))
      cert ((c i).address k))) = true

private theorem pass_rows (even : Even h) (c : Base h) (q : Query (2*h))
    (f : Index h → Bool) :
    Pass (array c) q f ↔ ∀ j, j+1 < count h → verifies c q (shared q f) j (row q f j) := by
  constructor
  · intro test j hj i
    have e := test ⟨j*count h+i.val,slot_lt even (by omega) i⟩
    simp only [array,div_slot,mod_slot,Fin.eta,if_pos hj,convert,route_eq] at e
    exact e
  · intro test i
    by_cases active : i.val / count h + 1 < count h
    · simp only [array,if_pos active,convert,route_eq]
      exact test _ active _
    · simp only [array,if_neg active,blank]

private def join (w : Fin (10*(2*h)) → Bool) (cert : ℕ → Fin (count h) → Bool) :
    Index h → Bool := fun i =>
  if i.val < count h then Env.readBit w i.val
  else cert (i.val / count h - 1) ⟨i.val % count h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem shared_join (even : Even h) (fit : 10*(2*h) ≤ count h)
    (q : Query (2*h)) (w : Fin (10*(2*h)) → Bool) (cert : ℕ → Fin (count h) → Bool) :
    shared q (join w cert) = w := by
  funext i
  have hc : i.val < count h := i.isLt.trans_le fit
  have pos : 0 < count h := Nat.two_pow_pos _
  have small : i.val < 2^h := by
    rw [← count_sq even]
    exact hc.trans_le (Nat.le_mul_of_pos_right _ pos)
  simp [shared,Query.lookup,small,join,hc,Env.readBit,i.isLt]

private theorem row_join (even : Even h) (q : Query (2*h)) (w : Fin (10*(2*h)) → Bool)
    (cert : ℕ → Fin (count h) → Bool) {j : ℕ} (hj : j+1 < count h) :
    row q (join w cert) j = cert j := by
  funext i
  have high : ¬ (j+1)*count h + i.val < count h := by rw [Nat.succ_mul]; omega
  simp only [row,Query.lookup,slot_lt even hj i,dif_pos,join,if_neg high,
    div_slot,mod_slot,Nat.add_sub_cancel,Fin.eta]

theorem pass_iff (even : Even h) (fit : 10*(2*h) ≤ count h) (c : Base h) (q : Query (2*h)) :
    (∃ f, Pass (array c) q f) ↔
      ∃ w : Fin (10*(2*h)) → Bool, ∀ j : ℕ, j+1 < count h →
        ∃ cert : Fin (count h) → Bool, ∀ i, (c i).truth (fun k =>
          Addressable.bit (Addressable.Layout.assemble ((Record.mk q w j).data (count h))
            cert ((c i).address k))) = true := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨shared q f,fun j hj => ⟨row q f j,(pass_rows even c q f).mp hf j hj⟩⟩
  · rintro ⟨w,ok⟩
    have ext (j : ℕ) : ∃ cert, j+1 < count h → verifies c q w j cert := by
      by_cases hj : j+1 < count h
      · obtain ⟨cert,hc⟩ := ok j hj
        exact ⟨cert,fun _ => hc⟩
      · exact ⟨fun _ => false,fun a => (hj a).elim⟩
    choose cert check using ext
    refine ⟨join w cert,(pass_rows even c q _).mpr ?_⟩
    intro j hj
    rw [shared_join even fit,row_join even _ _ _ hj]
    exact check j hj

end ShortGroups.Raw.Standard.Wiring
