import ShortGroups.ColoredPrinter
import ShortGroups.RankTwelveTable

/-!
The uniform output for the colored construction. The width h is the only
quantity in the length estimate. The formulas that print the local table
and the algorithm for the group presentation compose directly.
-/

namespace ShortGroups.Colored
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open OAI.SourceBurnside.FiniteTable.Codec OAI.SourceBurnside.SourceMachine
open OAI.SourceBurnside.Structured.Device
open Search.Raw Steinberg.Congruence

def kernelOut (D : ℕ) (z : Input) : Data :=
  RankTwelve.tableOut (2^(10000*z.2)) (equations D z)

theorem kernelOut_pr (D : ℕ) : Primrec (kernelOut D) :=
  RankTwelve.tableOut_pr.comp
    (pow_pr.comp (Primrec.nat_mul.comp (Primrec.const 10000) Primrec.snd)) (equations_pr D)

def budget (h : ℕ) := RankTwelve.constant * (1 + 2^(10000*h))^4

variable {h D : ℕ} (hh : 4 ≤ h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0 < 10000*(D*h))

abbrev baseTable := table hh (sourceSchedule a fit hd) (10000*(D*h))
abbrev kernel := (change 12 (WordGrading.aug (baseTable hh a fit hd))).ker

theorem kernelOut_spec :
    ∃ (m : ℕ) (k : SyntaxAt m), kernelOut D (a,h) = view k ∧
      Nonempty (kernel hh a fit hd ≃* groupOf k) ∧ cost k ≤ m ∧ m ≤ budget h := by
  have E : RankTwelve.Describes (baseTable hh a fit hd) (rawEquiv h) (equations D (a,h)) :=
    describes hh a fit hd
  exact E.print

private def enlarge {m n : ℕ} (p : SyntaxAt m) (hm : m ≤ n) : SyntaxAt n :=
  ⟨⟨p.1.val,p.1.isLt.trans_le (Nat.succ_le_succ hm)⟩,
    ⟨p.2.1.val,p.2.1.isLt.trans_le (Nat.succ_le_succ hm)⟩,
    fun i => ⟨(p.2.2.1 i).val,(p.2.2.1 i).isLt.trans_le (Nat.succ_le_succ hm)⟩,p.2.2.2⟩

theorem presentation {n : ℕ} (b : budget h ≤ n) :
    ∃ k : SyntaxAt n, cost k ≤ n ∧ Nonempty (kernel hh a fit hd ≃* groupOf k) := by
  obtain ⟨m,k,_,e,c,le⟩ := kernelOut_spec hh a fit hd
  exact ⟨enlarge k (le.trans b),c.trans (le.trans b),e⟩

theorem budget_le {t j : ℕ} (b : 2^h ≤ t^j) :
    budget h ≤ RankTwelve.constant * (1 + t^(j * 10000))^4 := by
  have aux (k : ℕ) : 2^(k*h) ≤ t^(j*k) := by
    rw [Nat.mul_comm k h,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left b _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (aux _) _) _)

end
end ShortGroups.Colored
