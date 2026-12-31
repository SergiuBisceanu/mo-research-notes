import ShortGroups.FixedRules
import ShortGroups.Balls

/-!
The cover test gives an upper bound b on the order. The ball of radius b
then gives the exact answer. We can also require a proof of perfection
or any other condition with a primitive recursive test for a proposed
witness.
-/

namespace ShortGroups
namespace Search.Raw
open Primrec

private def Finished (x : Data) (k : ℕ) : Prop :=
  Pass x k.unpair.1 ∧ Balls.Ready (x,k.unpair.1) k.unpair.2

private def sizeAt (x : Data) (k : ℕ) := Balls.count (x,k.unpair.1) k.unpair.2

private theorem finished_pr : PrimrecRel Finished :=
  (pass_pr.comp fst (fst.comp (unpair.comp snd))).and
    (Balls.ready_pr.comp (fst.pair (fst.comp (unpair.comp snd))) (snd.comp (unpair.comp snd)))

private theorem finished_spec {n k : ℕ} (p : SyntaxAt n) (h : Finished (view p) k) :
    sizeAt (view p) k = Nat.card (groupOf p) ∧ Nat.card (groupOf p) ≤ k := by
  have b := test_bound _ ((pass_iff p _).mp h.1)
  rw [presented] at b
  exact ⟨(Balls.count_spec h.2 (fun _ => b.2)).2 b.1,b.2.trans (Nat.unpair_left_le k)⟩

/-- A fixed search on the presentation code can report its first
successful stage. Its output is bounded by the blank-tape running time. -/
private theorem stage_bound {R : Data → ℕ → Prop} (hr : PrimrecRel R) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ p : SyntaxAt n, cost p ≤ n →
      (∃ i, R (view p) i) → ∃ k ≤ Beaver.S (c*n), R (view p) k := by
  classical
  let P (xs : List Bool) (k : ℕ) := ∃ x ∈ data xs.length, code x = xs ∧ R x k
  have hp : PrimrecRel P := exists_pr (data_pr.comp (list_length.comp fst))
    ((Primrec.eq.comp (code_pr.comp snd) (fst.comp fst)).and (hr.comp snd (snd.comp fst)))
  let seek (xs : List Bool) := Nat.rfind fun k => Part.some (decide (P xs k))
  let M : Machine := fun xs => (seek xs).toOption
  have pr : Partrec seek := Partrec.rfind hp.decide.to_comp
  have eff : Invariance.Effective M := pr.of_eq fun xs => Part.ext fun k => by simp [M]
  obtain ⟨d,pos,bound⟩ := Beaver.bits_to_states (Beaver.driver eff) 12
  refine ⟨d*2,by omega,?_⟩
  rintro n hn p costP ⟨i,hi⟩
  let xs := Coding.encode p
  have len : xs.length ≤ 12*(2*n)*Nat.log 2 (2*n) := by
    have h := Nat.mul_le_mul_right (Nat.log 2 n + 3) costP
    have le := Nat.mul_le_mul_left n (Nat.log_mono_right (b := 2) (by omega : n ≤ 2*n))
    have lo := Nat.le_mul_of_pos_right n (Nat.log_pos (by decide) (by omega : 2 ≤ 2*n))
    rw [Nat.mul_add n] at h
    rw [Coding.length,Nat.mul_assoc,Nat.mul_assoc 2]
    omega
  have ok : P xs i :=
    ⟨view p,mem_data.mpr ⟨n,by rw [Coding.length]; omega,p,rfl⟩,code_view p,hi⟩
  have dom : (seek xs).Dom := by simpa [seek] using (show ∃ k, P xs k from ⟨_,ok⟩)
  obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp dom
  have halt : M xs = some k := Part.toOption_eq_some_iff.mpr hk
  let q : Tape (12*(2*n)*Nat.log 2 (2*n)) := ⟨⟨xs.length,Nat.lt_succ_of_le len⟩,xs.get⟩
  have eq : input q = xs := List.ofFn_get _
  refine ⟨k,?_,?_⟩
  · rw [Nat.mul_assoc]
    exact le_trans (by simp [eq,halt]) ((Finset.le_sup (f := fun z => (M (input z)).getD 0)
      (Finset.mem_univ q)).trans (bound _ (by omega)))
  · obtain ⟨x,hx,e,h⟩ : P xs k := by simpa using Nat.rfind_spec hk
    obtain ⟨m,_,r,rfl⟩ := mem_data.mp hx
    rw [code_view] at e
    have same : (⟨m,r⟩ : Σ n, SyntaxAt n) = ⟨n,p⟩ := Coding.injective e
    cases same
    exact h

variable {P : Data → ℕ → Prop}

private def Certified (P : Data → ℕ → Prop) (x : Data) (k : ℕ) : Prop :=
  Finished x k.unpair.1 ∧ P x k.unpair.2

private theorem certified_pr (hp : PrimrecRel P) : PrimrecRel (Certified P) :=
  (finished_pr.comp fst (fst.comp (unpair.comp snd))).and (hp.comp fst (snd.comp (unpair.comp snd)))

private def Seen (P : Data → ℕ → Prop) (z : ℕ × ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ data z.1, x.1 = z.1 ∧ charge x ≤ z.1 ∧
    ∃ k ∈ List.range (z.2+1), Certified P x k ∧ sizeAt x k.unpair.1 = m

private theorem seen_pr (hp : PrimrecRel P) : PrimrecRel (Seen P) := by
  have hc : Primrec charge := list_length.comp (list_flatten.comp (snd.comp snd))
  have hs : Primrec₂ sizeAt :=
    Balls.count_pr.comp (fst.pair (fst.comp (unpair.comp snd))) (snd.comp (unpair.comp snd))
  apply exists_pr (data_pr.comp (fst.comp fst))
  apply PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (fst.comp (fst.comp fst)))
  apply PrimrecPred.and (nat_le.comp (hc.comp snd) (fst.comp (fst.comp fst)))
  apply exists_pr (list_range.comp (Primrec.succ.comp (snd.comp (fst.comp fst))))
  exact ((certified_pr hp).comp (snd.comp fst) snd).and
    (Primrec.eq.comp (hs.comp (snd.comp fst) (fst.comp (unpair.comp snd))) (snd.comp (fst.comp fst)))

open Classical in
private noncomputable def selectedOrder (P : Data → ℕ → Prop) (n : ℕ) :=
  Finset.univ.sup fun p : SyntaxAt n =>
    if cost p ≤ n ∧ ∃ s, P (view p) s then Nat.card (groupOf p) else 0

private theorem read_selected (hp : PrimrecRel P) :
    ∃ c : ℕ, 0 < c ∧ ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
      ∀ n : ℕ, 0 < n → ∀ t : ℕ, Beaver.S (c*n) ≤ t → g n t = selectedOrder P n := by
  classical
  obtain ⟨c,pos,bound⟩ := stage_bound (certified_pr hp)
  refine ⟨c,pos,fun n t => Nat.findGreatest (Seen P (n,t)) t,
    Primrec.nat_findGreatest Primrec.snd (seen_pr hp),?_⟩
  intro n hn t ht
  apply le_antisymm
  · by_contra! lt
    obtain ⟨x,hx,eq,costX,k,_,h,e⟩ :=
      Nat.findGreatest_of_ne_zero (P := Seen P (n,t)) (n := t) rfl (Nat.ne_zero_of_lt lt)
    obtain ⟨d,_,p,rfl⟩ := mem_data.mp hx
    change d = n at eq
    subst d
    have mem : cost p ≤ n ∧ ∃ s, P (view p) s := ⟨(charge_view p).ge.trans costX,_,h.2⟩
    apply lt.not_ge
    rw [← e,(finished_spec p h.1).1]
    unfold selectedOrder
    exact le_trans (by simp [mem]) (Finset.le_sup (Finset.mem_univ p))
  · apply Finset.sup_le
    intro p _
    split
    next yes =>
      obtain ⟨costP,i,hi⟩ := yes
      rcases finite_or_infinite (groupOf p) with fin | inf
      · obtain ⟨b,hb⟩ := (finite_view p).mpr fin
        obtain ⟨s,hs⟩ := Balls.eventually_ready p (Balls.RF.of_finite _) b
        have ok : Certified P (view p) (Nat.pair (Nat.pair b s) i) := by
          simp only [Certified,Finished,Nat.unpair_pair]
          exact ⟨⟨hb,hs⟩,hi⟩
        obtain ⟨k,hk,h⟩ := bound n hn p costP ⟨_,ok⟩
        obtain ⟨eq,le⟩ := finished_spec p h.1
        exact Nat.le_findGreatest (le.trans ((Nat.unpair_left_le k).trans (hk.trans ht)))
          ⟨view p,mem_data.mpr ⟨n,le_rfl,p,rfl⟩,rfl,(charge_view p).le.trans costP,
           k,List.mem_range.mpr (Nat.lt_succ_of_le (hk.trans ht)),h,eq⟩
      · simp [Nat.card_eq_zero_of_infinite]
    next => exact Nat.zero_le _

end Search.Raw
open Search.Raw

/-- A single upper bound for the blank-tape running time suffices to read
the largest finite order at the original presentation budget. -/
theorem read_order :
    ∃ c : ℕ, 0 < c ∧ ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
      ∀ n : ℕ, 0 < n → ∀ t : ℕ, Beaver.S (c*n) ≤ t → g n t = maxOrder n := by
  have hp : PrimrecRel (fun (_ : Data) (_ : ℕ) => True) :=
    (Primrec.eq.comp Primrec.fst Primrec.fst).of_eq fun _ => by simp
  simpa only [selectedOrder,maxOrder,exists_const,and_true] using read_selected hp

/-- The same method applies when only perfect groups are counted. -/
theorem read_perfect_order :
    ∃ c : ℕ, 0 < c ∧ ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
      ∀ n : ℕ, 0 < n → ∀ t : ℕ, Beaver.S (c*n) ≤ t → g n t = perfectOrder n := by
  have eq : selectedOrder Search.Raw.Perfect = perfectOrder := by
    funext n
    apply Finset.sup_congr rfl
    intro p _
    rw [perfect_view p]
  exact eq ▸ read_selected perfect_pr

end ShortGroups
