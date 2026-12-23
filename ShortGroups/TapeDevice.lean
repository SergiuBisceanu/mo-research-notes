import ShortGroups.TapeModel
import Mathlib.Data.Set.Finite.List

/-!
A finite family of equations suffices for the tape model. The step
equations have at most three letters. A letter of the input alphabet
expands to a bounded block of digits. Tags pass to the left of the
machine before computation begins.
-/
namespace ShortGroups.Higman.Machine
noncomputable section
open Turing Letter

variable (M : Clock.Finite) {X : Type} [Fintype X] (code : X → List Bool)

def width := 3 + Finset.univ.sup (fun x => (code x).length)

def rules : Set (List (Letter M X) × List (Letter M X)) :=
  {p | p.1.length ≤ width code ∧ p.2.length ≤ width code ∧
    (p.1.map (op M code)).prod = (p.2.map (op M code)).prod}

def zeros : Set (List (Letter M X)) :=
  {w | w.length ≤ width code ∧ (w.map (op M code)).prod = 0}

theorem finite_rules : (rules M code).Finite := by
  have f := List.finite_length_le (Letter M X) (width code)
  exact (f.prod f).subset (fun _ h => ⟨h.1,h.2.1⟩)

theorem finite_zeros : (zeros M code).Finite :=
  (List.finite_length_le _ (width code)).subset (fun _ h => h.1)

variable {D : Type} [Ring D] {v : Letter M X → D}

def before (v : Letter M X → D) (l : List M.Γ) :=
  v top * (l.reverse.map (v ∘ Letter.left)).prod

def after (v : Letter M X → D) (r : List M.Γ) :=
  (r.map (v ∘ Letter.right)).prod * v stop

omit [Fintype X] in
theorem before_cons (a : M.Γ) (l : List M.Γ) :
    before M v (a::l) = before M v l * v (Letter.left a) := by
  simp [before,mul_assoc]

omit [Fintype X] in
theorem after_cons (a : M.Γ) (r : List M.Γ) :
    after M v (a::r) = v (Letter.right a) * after M v r := by
  simp [after,mul_assoc]

def Laws (v : Letter M X → D) : Prop :=
  ∀ u w, (u,w) ∈ rules M code → (u.map v).prod = (w.map v).prod

variable {M code} (h : Laws M code v)

include h in
theorem padding (l r : List M.Γ) :
    before M v l = before M v l.tail * v (Letter.left l.headI) ∧
    after M v r = v (Letter.right r.headI) * after M v r.tail := by
  have a := h [top,Letter.left default] [top] ⟨by simp only [List.length_cons,List.length_nil,width]; omega,by simp only [List.length_cons,List.length_nil,width]; omega,
    by simpa using left_nil M code⟩
  have b := h [Letter.right default,stop] [stop] ⟨by simp only [List.length_cons,List.length_nil,width]; omega,by simp only [List.length_cons,List.length_nil,width]; omega,
    by simpa using right_nil M code⟩
  constructor
  · cases l with
    | nil => simpa [before] using a.symm
    | cons => exact before_cons ..
  · cases r with
    | nil => simpa [after] using b.symm
    | cons => exact after_cons ..

include h in
theorem move (q t : M.Λ) (s : TM0.Stmt M.Γ) (l r : List M.Γ)
    (step : M.tm q r.headI = some (t,s)) :
    ∃ l' r' : List M.Γ,
      M.advance ⟨q,Tape.mk₂ l r⟩ = ⟨t,Tape.mk₂ l' r'⟩ ∧
      before M v l * v (state q) * after M v r =
        before M v l' * v (state t) * after M v r' := by
  have act : M.advance ⟨q,Tape.mk₂ l r⟩ =
      ⟨t,match s with
        | .write b => (Tape.mk₂ l r).write b
        | .move d => (Tape.mk₂ l r).move d⟩ := by
    simp only [Clock.Finite.advance,TM0.step,
      show (Tape.mk₂ l r).head = r.headI from rfl,step]
    cases s <;> rfl
  obtain ⟨hl,hr⟩ := padding h l r
  cases s with
  | write b =>
    have e := h [state q,Letter.right r.headI] [state t,Letter.right b]
      ⟨by simp only [List.length_cons,List.length_nil,width]; omega,by simp only [List.length_cons,List.length_nil,width]; omega,by simpa using write_op M code q t _ b step⟩
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at e
    refine ⟨l,b::r.tail,act,?_⟩
    rw [hr,after_cons,mul_assoc,mul_assoc (before M v l) (v (state t)),←mul_assoc (v (state q)),e,mul_assoc]
  | move d =>
    cases d with
    | right =>
      have e := h [state q,Letter.right r.headI] [Letter.left r.headI,state t]
        ⟨by simp only [List.length_cons,List.length_nil,width]; omega,by simp only [List.length_cons,List.length_nil,width]; omega,by simpa using right_op M code q t _ step⟩
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at e
      refine ⟨r.headI::l,r.tail,act,?_⟩
      rw [hr,before_cons,mul_assoc,←mul_assoc (v (state q)),e]
      simp only [mul_assoc]
    | left =>
      have e := h [Letter.left l.headI,state q,Letter.right r.headI]
        [state t,Letter.right l.headI,Letter.right r.headI]
        ⟨by simp only [List.length_cons,List.length_nil,width]; omega,by simp only [List.length_cons,List.length_nil,width]; omega,by simpa [mul_assoc] using left_op M code q t _ l.headI step⟩
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at e
      refine ⟨l.tail,l.headI::r.headI::r.tail,act,?_⟩
      rw [hl,hr,after_cons,after_cons]
      simp only [mul_assoc]
      rw [← mul_assoc (v (state q)), ← mul_assoc (v (Letter.left _)), e]
      simp only [mul_assoc]

variable (hz : ∀ u ∈ zeros M code, (u.map v).prod = 0)

include h hz in
theorem kills (k : ℕ) (q : M.Λ) (l r : List M.Γ)
    (e : M.done (M.advance^[k] ⟨q,Tape.mk₂ l r⟩) = true) :
    before M v l * v (state q) * after M v r = 0 := by
  induction k generalizing q l r with
  | zero =>
    have last : M.tm q r.headI = none := Option.isNone_iff_eq_none.mp e
    have d := hz [state q, Letter.right r.headI] ⟨by simp [width]; omega,
      by simpa using halt_op M code q _ last⟩
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at d
    rw [(padding h l r).2,mul_assoc,←mul_assoc (v (state q)),d,zero_mul,mul_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at e
    cases t : M.tm q r.headI with
    | none =>
      have a : M.advance ⟨q,Tape.mk₂ l r⟩ = ⟨q,Tape.mk₂ l r⟩ := by
        simp [Clock.Finite.advance,TM0.step,show (Tape.mk₂ l r).head = r.headI from rfl,t]
      rw [a] at e
      exact ih q l r e
    | some y =>
      obtain ⟨t',s⟩ := y
      obtain ⟨l',r',a,b⟩ := move h q t' s l r t
      rw [a] at e
      exact b.trans (ih t' l' r' e)

def front (v : Letter M X → D) (q : M.Λ) (u : List M.Γ) :=
  v top * v (state q) * ((put M u).map v).prod

include h in
theorem pass (x : X) (q : M.Λ) (u : List M.Γ) :
    Commute (v (tag x)) (front v q u) := by
  have sm : 2 ≤ width code := by unfold width; omega
  have a := h [tag x,top] [top,tag x] ⟨sm,sm,by simpa using (tag_top M code x).eq⟩
  have b := h [tag x,state q] [state q,tag x] ⟨sm,sm,by simpa using (tag_state M code x q).eq⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at a b
  refine Commute.mul_right (Commute.mul_right a b) ?_
  induction u with
  | nil => exact Commute.one_right _
  | cons i u ih =>
    have d := h [tag x,Letter.right i] [Letter.right i,tag x]
      ⟨sm,sm,by simpa using (tag_right M code x i).eq⟩
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at d
    rw [put,List.map_cons,List.map_cons,List.prod_cons]
    exact Commute.mul_right d ih

include h in
theorem feed (x : X) : v openTape * v (symbol x) =
    v (tag x) * ((put M ((code x).map M.digit)).map v).prod * v openTape := by
  have big : (code x).length ≤ Finset.univ.sup (fun i => (code i).length) :=
    Finset.le_sup (f := fun i => (code i).length) (Finset.mem_univ _)
  have e := h [openTape,symbol x] ([tag x] ++ put M ((code x).map M.digit) ++ [openTape])
    ⟨by simp [width];omega,by simp [width,put];omega, by simpa [mul_assoc] using start_symbol M code x⟩
  simpa [mul_assoc] using e

include h in
theorem load (q : M.Λ) (w : List X) (u : List M.Γ) :
    front v q u * v openTape * tailWord v symbol [bottom] w =
      (w.map (v ∘ tag)).prod * (front v q (u ++ (w.flatMap code).map M.digit) * v stop) := by
  induction w generalizing u with
  | nil =>
    have e := h [openTape,bottom] [stop] ⟨by simp [width]; omega,by simp [width]; omega,
      by simpa using start_nil M code⟩
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at e
    simp [tailWord,mul_assoc,e]
  | cons x w ih =>
    have a : tailWord v symbol [bottom] (x::w) =
        v (symbol x) * tailWord v symbol [bottom] w := by simp [tailWord,mul_assoc]
    have b : front v q u * ((put M ((code x).map M.digit)).map v).prod =
        front v q (u ++ (code x).map M.digit) := by simp [front,put,mul_assoc]
    rw [a,←mul_assoc, mul_assoc (front ..),feed h,←mul_assoc,←mul_assoc,← (pass h x q u).eq,
      mul_assoc (v (tag x)),b,mul_assoc (v (tag x)),mul_assoc (v (tag x)),ih]
    simp [mul_assoc]

include h hz in
theorem complete (w : List X) (hw : M.value (w.flatMap code) ≠ none) :
    ((headWord M).map v).prod * tailWord v symbol [bottom] w = 0 := by
  obtain ⟨k,e⟩ := (initial M _).mpr hw
  have stopEq := kills h hz k default [] (M.input (w.flatMap code)) e
  have a : ((headWord M).map v).prod = front v default [M.a,M.b] * v openTape := by
    simp [headWord,front,put,mul_assoc]
  rw [a,load h]
  apply mul_eq_zero_of_right
  simpa [front,before,after,Clock.Finite.input,put,mul_assoc,List.map_map,Function.comp_def] using stopEq

variable (M code)
def device {H : Type} [Group H] (eval : X → H) (bar : X → X)
    (inv : ∀ x, eval (bar x) = (eval x)⁻¹)
    (accept : List X → Prop)
    (recognizes : ∀ w, M.value (w.flatMap code) ≠ none ↔ accept w)
    (valid : ∀ w, accept w → (w.map eval).prod = 1) :
    Device H X (Letter M X) where
  eval := eval
  bar := bar
  inv := inv
  accept := accept
  L := headWord M
  B := [bottom]
  letter := symbol
  rewrites := rules M code
  zeros := zeros M code
  frew := finite_rules ..
  fzero := finite_zeros ..
  complete _ _ _ he z w hw := complete (M := M) (code := code) he z w ((recognizes w).mpr hw)
  M := Map0 (Point M X)
  gen := op M code
  rew _ _ e := e.2.2
  kill _ e := e.2
  tail_ne := tail_ne M code
  tail_inj := tail_inj M code
  peel := peel M code
  isolate := isolate M code
  sound w hw := valid w ((recognizes _).mp (sound M code w hw))
end
end ShortGroups.Higman.Machine
