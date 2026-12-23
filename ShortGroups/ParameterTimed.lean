import ShortGroups.ParameterCompiled

/-!
The uniform running time includes the parameter length. In particular
the constants below depend on the compiled program, never on the bits
being tested. The last step allows a logarithmic starting height.

Parts of the timing and tableau proofs are adapted from openai/math,
PeriodicGroups/Machines/ProgramFixedPoint and TimedExecution,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

namespace ShortGroups.Parameter.Compiled

open OAI.SourceBurnside OAI.SourceBurnside.Structured
open PolynomialAccounting TimedTape SourceMachine Addressable

noncomputable section

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D)

def size (p : List Bool) (h l : ℕ) (data : List Bool) :=
  B.fixed.length + p.length + h + l + data.length + 1

theorem input_bounds (p : List Bool) (h l : ℕ) (z : Bool) (data : List Bool) :
    let v := arg B.fixed p
    let x := RawHeader.request h l z data
    let S := B.size p h l data
    (InitialFormula.enc v.length ++ v ++ x).length ≤ 20*S ∧
    (WrappedInput.envelope (B.program p) x).length ≤ 70*S ∧
    InitialFormula.binSize (B.program p).length ≤ 21*S := by
  have hr := RawTimeBound.request_length h l data z
  have ha := arg_length B.fixed p
  have hc : (B.program p).length ≤ 20*(B.fixed.length + p.length + 1) := code_length B.fixed p
  have hb := InitialFormula.binSize_le_self (B.program p).length
  have hv := InitialFormula.binSize_le_self (arg B.fixed p).length
  simp only [WrappedInput.envelope,List.length_append,InitialFormula.enc_length,size]
  unfold RawTimeBound.size at hr
  omega

def cost :=
  let ts := LiteralCompiler.tokens B.e B.P B.j B.out
  300 + LiteralCompiler.loaderTime ts +
    (compactCoefficient (Fintype.card (Option B.K)) B.C 20 + 1)*(5*ts.length+3)

theorem stack (p : List Bool) (h l : ℕ) (z : Bool) (data : List Bool) :
    ∃ (N : ℕ) (b : Bool), ∃ r front back,
      N ≤ B.cost * (B.size p h l data)^4 ∧
      Binary.Add.bit b = B.answer p h l z data ∧
      StackMachine.exec machine
        (start (WrappedInput.envelope (B.program p) (RawHeader.request h l z data))) N =
        finish b r front back := by
  let S := B.size p h l data
  let v := arg B.fixed p
  let x := RawHeader.request h l z data
  let m := Fintype.card (Option B.K)
  let ts := LiteralCompiler.tokens B.e B.P B.j B.out
  let xs := InitialFormula.enc v.length ++ v ++ x
  have hS : 1 ≤ S := by unfold S size; omega
  obtain ⟨hx,hr,hb⟩ := B.input_bounds p h l z data
  obtain ⟨n,s,hn,H,hy⟩ := B.run p h l z data
  obtain ⟨N,r,front,back,hN,HC⟩ := LiteralCompiler.specialized_trace B.e B.j B.out v x H
  refine ⟨N,(s B.out).getLast?.getD false,r,front,back,?_,hy,HC⟩
  have hn' : n ≤ B.C * S^2 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by unfold S size;omega) _))
  have hRun : LiteralCompiler.runTime B.e B.P B.j B.out xs n ≤ compactCoefficient m B.C 20 * S^4 :=
    (CompactProgram.time_bound B.e B.P B.j B.out xs (n+1)).trans
      (compact_bound m B.C 20 xs.length n S hS hx hn')
  have hI := interpreter_bound _ _ (5*ts.length+3) S hS hRun
  have hload := Nat.mul_le_mul_left (LiteralCompiler.loaderTime ts) (powers S hS).2.2.1
  have hsize := (powers S hS).2.2.2.2
  change (WrappedInput.envelope (B.program p) x).length ≤ 70*S at hr
  change InitialFormula.binSize (B.program p).length ≤ 21*S at hb
  apply hN.trans
  change (2*(WrappedInput.envelope (B.program p) x).length + 1) +
    (4*InitialFormula.binSize (B.program p).length + 3) +
    (LiteralCompiler.loaderTime ts + (LiteralCompiler.runTime B.e B.P B.j B.out xs n + 1) *
      (5*ts.length+3)) ≤
    (300 + LiteralCompiler.loaderTime ts + (compactCoefficient m B.C 20 + 1)*(5*ts.length+3))*S^4
  nlinarith only [hI,hload,hsize,hr,hb,hS]

def clockCost := B.cost * (2*(70+B.cost)+3)

theorem tape (p : List Bool) (h l : ℕ) (z : Bool) (data : List Bool) :
    ∃ (N : ℕ) (b : Bool), N ≤ B.clockCost * (B.size p h l data)^8 ∧
      Binary.Add.bit b = B.answer p h l z data ∧
      ∀ T ≥ N, (OneTape.run δ (StackMachine.encode (start
        (WrappedInput.envelope (B.program p) (RawHeader.request h l z data)))) T).cell 0 =
          output b := by
  obtain ⟨N,b,r,front,back,hN,hb,HC⟩ := B.stack p h l z data
  let x := WrappedInput.envelope (B.program p) (RawHeader.request h l z data)
  refine ⟨StackMachine.clock machine (start x) N,b,?_,hb,?_⟩
  · have H := StackMachine.clock_bound machine (start x) x.length N (start_length x)
    exact H.trans (oneTape_bound x.length N B.cost 70 (B.size p h l data)
      (by unfold size;omega) (B.input_bounds p h l z data).2.1 hN)
  intro T hT
  have ht := StackMachine.compile_finish machine (start x) N T
    (by rw [HC];exact finish_halt b r front back) hT
  rw [HC] at ht
  change (OneTape.run (StackMachine.compile machine) (StackMachine.encode (start x)) T).cell 0 = _
  rw [ht,finish_output]

/-- Half the available exponent absorbs the polynomial in the height.
The other half absorbs the parameter, provided the starting height
is at least eighty times its binary length. -/
theorem logarithmic (C : ℕ) :
    ∃ u : ℕ, ∀ m h : ℕ, u + 80*(Nat.log 2 (m+2) + 1) ≤ h →
      C * (m+h+1)^8 < 2^(h/5) := by
  obtain ⟨u,hu⟩ := ExponentialThreshold.scaled C 8 10 (by decide)
  refine ⟨u,?_⟩
  intro m h hh
  let L := Nat.log 2 (m+2) + 1
  change u + 80*L ≤ h at hh
  have hL : 1 ≤ L := by unfold L; omega
  have hs : m+h+1 ≤ h*(m+2) := by nlinarith [show 1 ≤ h by omega]
  have hpow : m+2 ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    C * (m+h+1)^8 ≤ C * (h * 2^L)^8 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_left _ hpow)) _)
    _ = C * h^8 * 2^(L*8) := by rw [mul_pow,pow_mul,mul_assoc]
    _ < 2^(h/10) * 2^(L*8) := Nat.mul_lt_mul_of_pos_right (hu h (by omega)) (by positivity)
    _ = 2^(h/10+L*8) := (pow_add _ _ _).symm
    _ ≤ 2^(h/5) := Nat.pow_le_pow_right (by decide) (by omega)

def inputScale := 300*(B.fixed.length + 1) + 1000000*D + 100
def timeScale := B.clockCost * (B.fixed.length + 200001*D + 12)^8

def initialHeight :=
  4 + (RawFit.eventually_fits β g D 0).choose +
    (logarithmic (max B.inputScale B.timeScale)).choose

def threshold (p : List Bool) := B.initialHeight + 80*(Nat.log 2 (p.length+2) + 1)

theorem threshold_four (p : List Bool) : 4 ≤ B.threshold p := by
  unfold threshold initialHeight; omega

theorem threshold_bound :
    ∃ C, ∀ p : List Bool, B.threshold p ≤ C*(Nat.log 2 (p.length+2)+1) := by
  refine ⟨B.initialHeight + 80,fun p => ?_⟩
  unfold threshold
  nlinarith

theorem threshold_pr : Primrec B.threshold := by
  open Primrec in
    exact nat_add.comp (const B.initialHeight) (nat_mul.comp (const 80) (Primrec.succ.comp
      (Search.Raw.log_pr.comp (nat_add.comp list_length (const 2)))))

theorem program_pr : Primrec B.program := code_pr B.fixed

theorem margin (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h) :
    max B.inputScale B.timeScale * (p.length+h+1)^8 < 2^(h/5) := by
  apply (logarithmic _).choose_spec
  unfold threshold initialHeight at hh
  omega

theorem fits (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h) :
    RawFit.Fits β g D h (B.program p).length := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := (RawFit.eventually_fits β g D 0).choose_spec h
    (by unfold threshold initialHeight at hh; omega)
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  let n := (B.program p).length
  have hn : n ≤ 20 * (B.fixed.length + p.length + 1) := code_length B.fixed p
  have hc : B.inputScale * (p.length+h+1) < 2^(h/5) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul (le_max_left _ _) ?_) (B.margin p h hh)
    exact Nat.le_self_pow (by decide) _
  have hx : (n + 2 * InitialFormula.binSize n + 2 * InitialFormula.binSize (D*h) +
      12 + 20 * (10000*(D*h)) + 1)*4 ≤ B.inputScale * (p.length+h+1) := by
    unfold inputScale
    nlinarith only [hn,InitialFormula.binSize_le_self n, InitialFormula.binSize_le_self (D*h),
      Nat.zero_le (B.fixed.length * p.length), Nat.zero_le (B.fixed.length * h),
      Nat.zero_le (D*p.length), Nat.zero_le D, Nat.zero_le B.fixed.length,
      Nat.zero_le p.length,Nat.zero_le h,Nat.zero_le (D*h)]
  change n + 2 * InitialFormula.binSize n + 2 * InitialFormula.binSize (D*h) +
      12 + 20 * (10000*(D*h)) < 2^(h/5)/4
  omega

theorem timed (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h) (l : ℕ)
    (hl : l ≤ 10) (z : Bool) (data : List Bool) (hd : data.length ≤ 200000*(D*h)) :
    ∃ b : Bool, Binary.Add.bit b = B.answer p (D*h) l z data ∧
      (OneTape.run δ (StackMachine.encode (start
        (WrappedInput.envelope (B.program p) (RawHeader.request (D*h) l z data))))
        (2^(h/5)-1)).cell 0 = output b := by
  obtain ⟨N,b,hN,hb,H⟩ := B.tape p (D*h) l z data
  refine ⟨b,hb,H _ ?_⟩
  let A := B.fixed.length + 200001*D + 12
  have hs : B.size p (D*h) l data ≤ A*(p.length+h+1) := by
    unfold A size
    nlinarith
  have hne : N < 2^(h/5) := by
    calc
      N ≤ B.clockCost * (B.size p (D*h) l data)^8 := hN
      _ ≤ B.clockCost * (A*(p.length+h+1))^8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
      _ = B.timeScale * (p.length+h+1)^8 := by rw [mul_pow,← mul_assoc]; rfl
      _ ≤ max B.inputScale B.timeScale * (p.length+h+1)^8 :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      _ < 2^(h/5) := B.margin p h hh
  omega

/-- The same text is used for every parameter. Specialization changes
the initial tape, and the bound on the height changes logarithmically. -/
theorem tableau_selfpoint (hD : 2 ≤ D) (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h) :
    ∃ fit : RawFit.Fits β g D h (B.program p).length,
    ∀ (l : ℕ) (hl : 0 < l) (hl10 : l ≤ 10) (z : Bool) (data : DataAddress (2^h) → Bool),
      let a := B.program p
      let hd : 0 < 10000*(D*h) := by
        have := (B.threshold_four p).trans hh
        exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
      let raw := candidateBits data z hd fit.2.2.2.1 hl hl10
      let input := addressedInput (InitialFormula.sourceInput a (D*h) l z hd fit.2.2.2.1 hl hl10)
      (∃ cert : Fin (2^h) → Bool, ∀ i,
        ((layout h a.length D fit).clauseAt localCircuit.circuit localCircuit.output
          (input.initialBits coding (2^(h/5))) blankBits acceptBits i).Holds
            (Layout.assemble data cert)) ↔ B.answer p (D*h) l z raw = 1 := by
  let fit := B.fits p h hh
  refine ⟨fit,?_⟩
  intro l hl hl10 z data
  dsimp only
  let a := B.program p
  have hd : 0 < 10000*(D*h) := by
    have := (B.threshold_four p).trans hh
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  let raw := candidateBits data z hd fit.2.2.2.1 hl hl10
  let input := addressedInput (InitialFormula.sourceInput a (D*h) l z hd fit.2.2.2.1 hl hl10)
  letI : NeZero (2^h) := ⟨pow_ne_zero h (by omega)⟩
  obtain ⟨b,hb,HC⟩ := B.timed p h hh l hl10 z raw
    (candidate_length_le data z hd fit.2.2.2.1 hl hl10)
  have HM := input.certificate_machine_iff coding δ localCircuit (2^(h/5)) (Nat.pow_pos (by omega))
    (input_short a h D l z fit hd hl hl10) (layout h a.length D fit) rfl (output true) data
  change (∃ cert : Fin (2^h) → Bool, ∀ i,
    ((layout h a.length D fit).clauseAt localCircuit.circuit localCircuit.output
      (input.initialBits coding (2^(h/5))) blankBits acceptBits i).Holds
      (Layout.assemble data cert)) ↔ B.answer p (D*h) l z raw = 1
  simp only [blankBits,acceptBits]
  rw [HM]
  change (OneTape.run δ (input.config (Layout.assemble data (fun _ => false))) (2^(h/5)-1)).cell 0 = _ ↔ _
  have hcfg := source_config a data z hd fit.2.2.2.1 hl hl10
  change input.config _ = _ at hcfg
  rw [hcfg]
  change (OneTape.run δ (StackMachine.encode (start
    (WrappedInput.envelope (B.program p) (RawHeader.request (D*h) l z raw))))
      (2^(h/5)-1)).cell 0 = _ ↔ _
  rw [HC,TimedTape.output_injective.eq_iff,← hb]
  cases b <;> decide

end
end ShortGroups.Parameter.Compiled
