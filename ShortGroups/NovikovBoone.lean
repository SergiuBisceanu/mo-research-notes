import ShortGroups.MarkerTest
import ShortGroups.MarkerModel
import ShortGroups.WordProblem
import ShortGroups.FiniteQuotient

/-! A single finite group presentation with undecidable word problem. -/
namespace ShortGroups.Markers
noncomputable section
open Reader PowerWitness
variable {A L : Type} [Fintype A] [DecidableEq L]

theorem zero_iff (T : Transfer.Table A) (σ : A → L) (w : List L) (hw : 0 < w.length) :
    u T σ w = 0 ↔ IsNilpotent (packet (letter T) σ w) := by
  refine ⟨fun hz => ?_,stops_of_nil T σ w⟩
  by_contra hn
  obtain ⟨V,va,vm,g,h,ne⟩ := nonzero_model T σ w hw hn
  exact test T σ h w ne hz

local notation "T₀" => (universalRules.levels.T 0)
local notation "σ₀" => (fun a => universalRules.levels.view 0 a 0)
local instance : Fintype (universalRules.levels.cell 0) := universalRules.levels.finite 0

/-- Neither the ring nor its relations depend on the input. -/
theorem marker_iff (p : List Bool) :
    u T₀ σ₀ (OrderProblem.signs universalRules.levels.H p) = 0 ↔ Interpreter.U p ≠ none := by
  have fit : p.length+2 ≤ 2^(p.length+4) :=
    le_trans (by omega : p.length+2 ≤ p.length+4) Nat.lt_two_pow_self.le
  rw [OrderProblem.signs_eq universalRules.levels.height,zero_iff _ _ _ (by rw [period_length]; positivity)]
  change IsNilpotent (witness p) ↔ _
  have h : universalRules.M p = none ↔ Interpreter.U p = none :=
    Raw.Standard.Wiring.exists_rules.choose_spec p
  rw [witness,program_nilpotent universalRules.implements fit (by omega),ne_eq,←h]
  cases universalRules.M p <;> simp

/-- Novikov–Boone, for literal signed words in one finite presentation. -/
theorem novikov_boone :
    ∃ n, ∃ p : SyntaxAt n, cost p ≤ n ∧
      ¬ ComputablePred (fun w : WordProblem.Word p => WordProblem.value p w = 1) := by
  obtain ⟨n,p,hp,e⟩ := Paper.finite_quotient (rels T₀ σ₀) (finite _ _)
  let d := reader T₀ σ₀
  exact ⟨n,p,hp,WordProblem.of_roots e universalRules.levels.H d.s (d.left*d.Q) d.right marker_iff⟩

end
end ShortGroups.Markers
