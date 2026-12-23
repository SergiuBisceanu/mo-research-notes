import ShortGroups.ColoredFamily

/-!
Comparison with Busy Beaver. For a clock V, run its longest computation
of input length at most m on the fixed interpreter. The tag has constant
length. A sufficiently large m also guarantees a computation past the
first few levels. The surviving word then supplies independent prefixes,
and the order is at least two to the power of the running time.
-/

namespace ShortGroups.Colored
noncomputable section

/-- The integer part of the kth root, for k positive. -/
def root (k n : ℕ) := Nat.findGreatest (fun m => m^k ≤ n) n

theorem le_root {m n k : ℕ} (hk : k ≠ 0) : m ≤ root k n ↔ m^k ≤ n := by
  constructor
  · intro hm
    have r : root k n ^ k ≤ n := Nat.findGreatest_spec (P := fun x => x^k ≤ n)
      (Nat.zero_le n) (by simp [Nat.zero_pow (Nat.pos_of_ne_zero hk)])
    exact (Nat.pow_le_pow_left hm k).trans r
  · intro h
    exact Nat.le_findGreatest ((Nat.le_self_pow hk m).trans h) h

theorem lt_succ_root {k : ℕ} (hk : k ≠ 0) (n : ℕ) : n < (root k n + 1)^k := by
  exact lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((le_root hk).mpr h)

private def total (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z => z + f i) n

private theorem total_computable {f : ℕ → ℕ} (hf : Computable f) : Computable (total f) :=
  Computable.nat_rec (h := fun _ z => z.2 + f z.1) .id (.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd)))

private theorem le_total (f : ℕ → ℕ) {n b : ℕ} (hn : n < b) : f n ≤ total f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    change f n ≤ total f b + f b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl|h
    · exact Nat.le_add_left _ _
    · exact (ih h).trans (Nat.le_add_right _ _)

/-- One computation on unary input of length r sums the first (2r+1)^k
values of f and adds one. For long enough inputs, even after paying for
the interpreter tag, this covers every integer below (m+1)^k. -/
theorem busy_growth {f : ℕ → ℕ} (hf : Computable f) (k : ℕ) :
    ∃ M, ∀ m ≥ M, ∀ n < (m+1)^k, f n < busy Interpreter.U m := by
  let size (p : List Bool) := (2*p.length+1)^k
  let M : Machine := fun p => some (total f (size p) + 1)
  have size_pr : Primrec size := by
    open Primrec in
    exact (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (nat_add.comp (nat_mul.comp (const 2) list_length) (const 1)) (const k)
  have effective : Invariance.Effective M :=
    (Primrec.succ.to_comp.comp ((total_computable hf).comp size_pr.to_comp)).partrec
  obtain ⟨tag,h⟩ := Invariance.padded_universal M effective
  refine ⟨2 * tag.length,?_⟩
  intro m hm n hn
  let p := List.replicate (m-tag.length) true
  have lp : p.length = m - tag.length := List.length_replicate
  have lt : n < size p :=
    hn.trans_le (Nat.pow_le_pow_left (by omega : m+1 ≤ 2*p.length+1) _)
  obtain ⟨t,ht,le⟩ := h p (total f (size p) + 1) rfl
  let w := tag ++ p
  have hw : w.length ≤ m := by rw [show w = tag ++ p from rfl,List.length_append]; omega
  let q : Tape m := ⟨⟨w.length, Nat.lt_succ_of_le hw⟩,w.get⟩
  have eq : input q = w := List.ofFn_get _
  have bound : t ≤ busy Interpreter.U m := by
    apply le_trans _ (Finset.le_sup (f := fun z : Tape m =>
      (Interpreter.U (input z)).getD 0) (Finset.mem_univ q))
    simp [eq,w,ht]
  exact ((Nat.lt_succ_of_le (le_total f lt)).trans_le le).trans_le bound

private theorem peak (M : Machine) {m : ℕ} (h : 0 < busy M m) :
    ∃ p : List Bool, p.length ≤ m ∧ M p = some (busy M m) := by
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Tape m))
    Finset.univ_nonempty (fun p => (M (input p)).getD 0)
  rw [busy,hw] at h ⊢
  cases e : M (input w) with
  | none => simp [e] at h
  | some t => exact ⟨input w,by simp [input]; omega,by simp [e]⟩

namespace Hierarchy
variable (H : Hierarchy)

/-- An exponent for the polynomial cost after absorbing a fixed input
tag and the presentation constant. -/
def power := 2 * H.exponent + 1

theorem power_pos : 0 < H.power := Nat.succ_pos _

theorem fits {p : List Bool} {m d : ℕ} (size : p.length ≤ d + m)
    (hd : d+2 ≤ m) (hc : coefficient ≤ m) :
    budget (H.h p) ≤ m ^ H.power := by
  apply (H.polynomial p size).trans
  rw [power,pow_succ',pow_mul]
  have h : d+m+2 ≤ m^2 := by
    have := Nat.mul_le_mul_right m (by omega : 2 ≤ m)
    rw [sq]
    omega
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_left h _)

private def threshold (m : ℕ) := H.C * (H.C * (m+3) + 1)

private theorem threshold_pr : Primrec H.threshold := by
  open Primrec in
  exact nat_mul.comp (const H.C) (nat_add.comp
    (nat_mul.comp (const H.C) (nat_add.comp .id (const 3))) (const 1))

private theorem enough {p : List Bool} {m : ℕ} (len : p.length ≤ m) :
    H.C * (H.h p + 1) ≤ H.threshold m := by
  apply Nat.mul_le_mul_left
  apply Nat.succ_le_succ
  apply (H.hbound p).trans
  exact Nat.mul_le_mul_left _ (by have := Nat.log_le_self 2 (p.length+2); omega)

/-- For every sufficiently large m, any budget at least m^power works.
The clock being simulated need only be effective for the lower bound. -/
theorem power_lower {V : Machine} (ev : Invariance.Effective V) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ m^H.power, 2^busy V m ≤ twoOrder n := by
  obtain ⟨tag,h⟩ := Invariance.padded_universal V ev
  obtain ⟨M,hM⟩ := busy_growth H.threshold_pr.to_comp 1
  refine ⟨M + tag.length + 2 + coefficient,?_⟩
  intro m hm n hn
  let r := tag.length + m
  have b : H.threshold r < busy Interpreter.U r :=
    hM r (by unfold r; omega) r (by simp)
  have nonzero : 0 < busy Interpreter.U r := (Nat.zero_le _).trans_lt b
  obtain ⟨p,hp,e⟩ := peak Interpreter.U nonzero
  have room := (H.fits hp (by omega) (by omega)).trans hn
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (h.bound le_rfl)).trans
    (H.large e ((H.enough hp).trans b.le) room)

theorem lower {V : Machine} (ev : Invariance.Effective V) :
    ∃ N, ∀ n ≥ N, 2^busy V (root H.power n) ≤ twoOrder n := by
  obtain ⟨M,hM⟩ := H.power_lower ev
  exact ⟨M^H.power,fun n hn => hM _ ((le_root H.power_pos.ne').mpr hn) n
    ((le_root H.power_pos.ne').mp le_rfl)⟩

/-- The gap in these bounds is in the input length to Busy Beaver. -/
theorem bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ B : ℕ, 0 < B ∧ ∃ N, ∀ n ≥ N,
      2^busy V (root H.power n) ≤ twoOrder n ∧ twoOrder n ≤ maxOrder n ∧
      maxOrder n ≤ busy V (B * n * Nat.log 2 n) := by
  obtain ⟨N,hN⟩ := H.lower ev
  obtain ⟨_,B,_,hB,M,hM⟩ := ShortGroups.bits ev uv
  exact ⟨B,hB,N+M,fun n hn =>
    ⟨hN n (by omega),two_le_max n,(hM n (by omega)).2.2⟩⟩

include H in
theorem dominates {f : ℕ → ℕ} (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < twoOrder n := by
  obtain ⟨M,hM⟩ := busy_growth hf H.power
  obtain ⟨N,hN⟩ := H.lower Invariance.padded_effective
  refine ⟨N + M^H.power,?_⟩
  intro n hn
  have r : M ≤ root H.power n := (le_root H.power_pos.ne').mpr (by omega)
  have e := hM _ r n (lt_succ_root H.power_pos.ne' n)
  exact e.trans_le ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans (hN n (by omega)))

end Hierarchy
end
end ShortGroups.Colored
