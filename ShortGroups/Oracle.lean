import ShortGroups.Small
import Mathlib.Computability.TuringDegree

/-!
Numerical operations with a single total oracle, derived directly from
Mathlib's RecursiveIn. In particular a finite sum can count all failures
of a test and an unbounded search can return the first zero of the sum.
-/

namespace ShortGroups.Search

open Nat.Partrec (Code)
open Primrec
noncomputable section

open Classical in
def flag (P : Prop) : ℕ := if P then 1 else 0

def halts (n : ℕ) := flag ((Denumerable.ofNat Code n).eval 0).Dom

abbrev Relative (o f : ℕ → ℕ) :=
  TuringReducible (fun n => Part.some (f n)) (fun n => Part.some (o n))

namespace Relative

variable {o f g : ℕ → ℕ}

theorem computable (hf : Computable f) : Relative o f :=
  (Partrec.nat_iff.mp hf.partrec).turingReducible

theorem oracle : Relative o o := TuringReducible.rfl

theorem pre (hf : Relative o f) (hg : Computable g) :
    Relative o (fun n => f (g n)) :=
  by simpa only [Part.bind_eq_bind,Part.bind_some] using RecursiveIn.comp hf (computable hg)

theorem pair (hf : Relative o f) (hg : Relative o g) :
    Relative o (fun n => Nat.pair (f n) (g n)) :=
  by simpa [Seq.seq] using RecursiveIn.pair hf hg

theorem after {op : ℕ → ℕ} (h : Computable op) (hf : Relative o f) :
    Relative o (fun n => op (f n)) :=
  by simpa only [Part.bind_eq_bind,Part.bind_some] using RecursiveIn.comp (computable h) hf

theorem combine {op : ℕ → ℕ → ℕ} (h : Computable₂ op) (hf : Relative o f)
    (hg : Relative o g) : Relative o (fun n => op (f n) (g n)) := by
  have hc : Computable (fun n : ℕ => op n.unpair.1 n.unpair.2) :=
    h.comp (fst.comp unpair).to_comp (snd.comp unpair).to_comp
  simpa only [Nat.unpair_pair] using after hc (hf.pair hg)

/-- The oracle bit for existence of a bounded-search witness. -/
theorem question {P : ℕ → ℕ → Prop} (hp : PrimrecRel P) :
    Relative halts (fun n => flag (∃ t, P n t)) := by
  classical
  let test := fun n t => Part.some (decide (P n t))
  have h : Partrec (fun n => Nat.rfind (test n)) := Partrec.rfind hp.decide.to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  let index := fun n => Encodable.encode (c.comp (Code.const n))
  have hi : Primrec index := Primrec.encode.comp
    (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const)
  have he (n) : halts (index n) = flag (∃ t, P n t) := by
    unfold halts index
    rw [Denumerable.ofNat_encode]
    have hf : (c.comp (Code.const n)).eval 0 = c.eval n := by
      change ((Code.const n).eval 0).bind c.eval = _
      rw [Code.eval_const,Part.bind_some]
    rw [hf,hc]
    apply congrArg flag
    apply propext
    simp [test]
  exact funext he ▸ (oracle.pre hi.to_comp : Relative halts (fun n => halts (index n)))

def total (f : ℕ → ℕ) (a t : ℕ) := ((List.range t).map fun i => f (Nat.pair a i)).sum

theorem total_zero (f : ℕ → ℕ) (a t : ℕ) :
    total f a t = 0 ↔ ∀ i < t, f (Nat.pair a i) = 0 := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [show total f a (t+1) = total f a t + f (Nat.pair a t) by
      simp [total,List.range_succ],Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨h,e⟩ i hi
      obtain hlt|rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact h i hlt
      · exact e
    · exact fun h => ⟨fun i hi => h i (by omega),h t (by omega)⟩

theorem bounded_sum (hf : Relative o f) (hg : Computable g) :
    Relative o (fun a => total f a (g a)) := by
  let step (z : ℕ) := z.unpair.2.unpair.2 + f (Nat.pair z.unpair.1 z.unpair.2.unpair.1)
  have hs : Relative o step :=
    combine nat_add.to_comp (computable (snd.comp (unpair.comp (snd.comp unpair))).to_comp)
      (hf.pre (Primrec₂.natPair.comp (fst.comp unpair)
        (fst.comp (unpair.comp (snd.comp unpair)))).to_comp)
  have hz : Relative o (fun _ => 0) := computable (Computable.const 0)
  have hc : Relative o (fun a => Nat.pair a (g a)) :=
    computable (Primrec₂.natPair.to_comp.comp Computable.id hg)
  have h := RecursiveIn.comp (RecursiveIn.prec hz hs) hc
  change RecursiveIn _ (fun a => Part.some (total f a (g a)))
  refine Eq.mp (congrArg (RecursiveIn {(fun n => Part.some (o n))}) ?_) h
  funext a
  simp only [Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair]
  generalize g a = t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ih,Part.bind_some]
    simp [total,step,List.range_succ]

theorem first_zero (hf : Relative o f) (h : ∀ a i, f (Nat.pair a i) = 0 ↔ g a ≤ i) :
    Relative o g := by
  have e := RecursiveIn.rfind hf
  refine Eq.mp (congrArg (RecursiveIn {(fun n => Part.some (o n))}) ?_) e
  funext a
  rw [Part.eq_some_iff,Nat.mem_rfind]
  simp [h]

end Relative
end
end ShortGroups.Search
