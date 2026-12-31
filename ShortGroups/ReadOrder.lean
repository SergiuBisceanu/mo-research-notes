import ShortGroups.FixedRules
import ShortGroups.Balls

/-!
The cover test gives an upper bound b on the order. The ball of radius b
then gives the exact answer. Use the pair of successful stages as the
output of a fixed partial recursive clock on the presentation code.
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

private theorem stage_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ p : SyntaxAt n, cost p ≤ n →
      Finite (groupOf p) → ∃ k ≤ Beaver.S (c*n), Finished (view p) k := by
  classical
  let P (xs : List Bool) (k : ℕ) := ∃ x ∈ data xs.length, code x = xs ∧ Finished x k
  have hp : PrimrecRel P := exists_pr (data_pr.comp (list_length.comp fst))
    ((Primrec.eq.comp (code_pr.comp snd) (fst.comp fst)).and (finished_pr.comp snd (snd.comp fst)))
  let seek (xs : List Bool) := Nat.rfind fun k => Part.some (decide (P xs k))
  let M : Machine := fun xs => (seek xs).toOption
  have pr : Partrec seek := Partrec.rfind hp.decide.to_comp
  have eff : Invariance.Effective M := pr.of_eq fun xs => Part.ext fun k => by simp [M]
  obtain ⟨d,pos,bound⟩ := Beaver.bits_to_states (Beaver.driver eff) 12
  refine ⟨d*2,by omega,?_⟩
  intro n hn p costP fin
  let xs := Coding.encode p
  have len : xs.length ≤ 12*(2*n)*Nat.log 2 (2*n) := by
    have h := Nat.mul_le_mul_right (Nat.log 2 n + 3) costP
    have le := Nat.mul_le_mul_left n (Nat.log_mono_right (b := 2) (by omega : n ≤ 2*n))
    have lo := Nat.le_mul_of_pos_right n (Nat.log_pos (by decide) (by omega : 2 ≤ 2*n))
    rw [Nat.mul_add n] at h
    rw [Coding.length,Nat.mul_assoc,Nat.mul_assoc 2]
    omega
  obtain ⟨b,hb⟩ := (finite_view p).mpr fin
  obtain ⟨s,hs⟩ := Balls.eventually_ready p (Balls.RF.of_finite _) b
  have ok : P xs (Nat.pair b s) := by
    refine ⟨view p,mem_data.mpr ⟨n,?_,p,rfl⟩,code_view p,?_⟩
    · rw [Coding.length]; omega
    · simpa only [Finished,Nat.unpair_pair] using And.intro hb hs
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

private def Seen (z : ℕ × ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ data z.1, charge x ≤ x.1 ∧
    ∃ k ∈ List.range (z.2+1), Finished x k ∧ sizeAt x k = m

private theorem seen_pr : PrimrecRel Seen := by
  have hc : Primrec charge := list_length.comp (list_flatten.comp (snd.comp snd))
  have hs : Primrec₂ sizeAt :=
    Balls.count_pr.comp (fst.pair (fst.comp (unpair.comp snd))) (snd.comp (unpair.comp snd))
  apply exists_pr (data_pr.comp (fst.comp fst))
  apply PrimrecPred.and (nat_le.comp (hc.comp snd) (fst.comp snd))
  apply exists_pr (list_range.comp (Primrec.succ.comp (snd.comp (fst.comp fst))))
  exact (finished_pr.comp (snd.comp fst) snd).and
    (Primrec.eq.comp (hs.comp (snd.comp fst) snd) (snd.comp (fst.comp fst)))

end Search.Raw
open Search.Raw

/-- A single upper bound for the blank-tape running time suffices to read
the largest finite order at the original presentation budget. -/
theorem read_order :
    ∃ c : ℕ, 0 < c ∧ ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧
      ∀ n : ℕ, 0 < n → ∀ t : ℕ, Beaver.S (c*n) ≤ t → g n t = maxOrder n := by
  classical
  obtain ⟨c,pos,bound⟩ := stage_bound
  refine ⟨c,pos,fun n t => Nat.findGreatest (Seen (n,t)) t,
    Primrec.nat_findGreatest Primrec.snd seen_pr,?_⟩
  intro n hn t ht
  obtain ⟨p,hp,fin,peak⟩ := Paper.attained n
  obtain ⟨k,hk,h⟩ := bound n hn p hp fin
  obtain ⟨eq,le⟩ := finished_spec p h
  refine Nat.findGreatest_eq_iff.mpr ⟨peak.ge.trans (le.trans (hk.trans ht)),fun _ =>
    ⟨view p,mem_data.mpr ⟨n,le_rfl,p,rfl⟩,(charge_view p).le.trans hp,
      k,List.mem_range.mpr (Nat.lt_succ_of_le (hk.trans ht)),h,eq.trans peak⟩,?_⟩
  rintro m lt _ ⟨x,hx,costX,j,_,hj,rfl⟩
  obtain ⟨d,hd,q,rfl⟩ := mem_data.mp hx
  exact lt.not_ge ((finished_spec q hj).1.le.trans
    ((order_le q ((charge_view q).ge.trans costX)).trans (maxOrder_mono hd)))

end ShortGroups
