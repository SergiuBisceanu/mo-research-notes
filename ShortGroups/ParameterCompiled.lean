import ShortGroups.Clock
import ShortGroups.Parameter
import ShortGroups.Vendor.Machines.TimedExecution

namespace ShortGroups.Parameter

open OAI.SourceBurnside OAI.SourceBurnside.Structured

noncomputable section

/-- A fixed program reads the parameter and request, runs the bounded
simulation and, unless it has detected a halt, evaluates the local rules. -/
structure Compiled (M : Clock.Finite) (D : ℕ) where
  K : Type
  [finite : Fintype K]
  [decEq : DecidableEq K]
  P : Program K
  j : K
  out : K
  e : Option K ≃ Fin (Fintype.card (Option K))
  C : ℕ
  run :
    let t := LiteralCompiler.code e P j out
    ∀ (p : List Bool) (h l : ℕ) (z : Bool) (data : List Bool), ∃ n s,
      n ≤ C*(p.length+h+l+data.length+1)^2 ∧
      Run P (CompactProgram.inputStore j
        (InitialFormula.enc (arg t p).length ++ arg t p ++ RawHeader.request h l z data)) n s ∧
      Binary.Add.bit ((s out).getLast?.getD false) =
        if M.stopped p (RawHeader.request h l z data).length then 1
        else (SourceMachine.body D).eval (RawPreparedInputs.semantic
          (WrappedInput.specialize t (arg t p)) h l z data)

attribute [instance] Compiled.finite Compiled.decEq

namespace Compiled

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D)

def fixed := LiteralCompiler.code B.e B.P B.j B.out

def program (p : List Bool) := code B.fixed p

def answer (p : List Bool) (h l : ℕ) (z : Bool) (data : List Bool) : ℕ :=
  if M.stopped p (RawHeader.request h l z data).length then 1
  else (SourceMachine.body D).eval (RawPreparedInputs.semantic (B.program p) h l z data)

end Compiled
end
end ShortGroups.Parameter
