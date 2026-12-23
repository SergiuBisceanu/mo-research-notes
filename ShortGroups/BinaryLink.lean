import ShortGroups.BinaryTable

/-!
Run a printer, then the fixed binary machine. The intervening right-left
pair leaves the tape intact. The same pair implements a write without net
movement in the fixed machine. This costs two labels per fixed state.
-/

namespace ShortGroups.Beaver.Binary
open Turing Relation StateCode
noncomputable section

variable {Q Λ : Type} [Inhabited Λ] (P : Program Q) (M : TM0.Machine Bool Λ)

abbrev Linked (Q Λ : Type) := Q ⊕ Λ × Bool

def link : Program (Linked Q Λ)
  | .inl q,b =>
    match P q b with
    | none => some (.inr (default,true),b,.right)
    | some (r,x,d) => some (.inl r,x,d)
  | .inr (q,true),b => some (.inr (q,false),b,.left)
  | .inr (q,false),b =>
    match M q b with
    | none => none
    | some (r,.move d) => some (.inr (r,false),b,d)
    | some (r,.write x) => some (.inr (r,true),x,.right)

private def printing (Λ : Type) (c : Position Q) : Position (Linked Q Λ) :=
  ⟨.inl c.q,c.Tape⟩

private def running (Q : Type) (c : Position Λ) : Position (Linked Q Λ) :=
  ⟨.inr (c.q,false),c.Tape⟩

private theorem printing_path {a b : Position Q} (h : Path P a b) :
    Path (link P M) (printing Λ a) (printing Λ b) := by
  refine h.lift (printing Λ) ?_
  intro c d step
  obtain ⟨⟨q,x,dir⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp step
  exact Option.map_eq_some_iff.mpr ⟨(.inl q,x,dir),by simp [printing,link,eq],rfl⟩

private theorem back (q : Λ) (T : Ribbon) :
    Path (link P M) ⟨.inr (q,true),T.move .right⟩ ⟨.inr (q,false),T⟩ := by
  have e := one (P := link P M) (q := .inr (q,true)) (r := .inr (q,false))
    (d := .left) (b := (T.move .right).head) (T.move .right) rfl
  rwa [Turing.Tape.write_self,Turing.Tape.move_right_left] at e

private theorem enter {a : Position Q} (h : tick P a = none) :
    Path (link P M) (printing Λ a) (running Q ⟨default,a.Tape⟩) := by
  have ends : P a.q a.Tape.head = none := by simpa [tick] using h
  have e := one (P := link P M) (q := .inl a.q) (r := .inr (default,true))
    (d := .right) (b := a.Tape.head) a.Tape (by simp [link,ends])
  rw [Turing.Tape.write_self] at e
  exact e.trans (back _ _ _ _)

private theorem running_step {a b : Position Λ} (h : b ∈ TM0.step M a) :
    Path (link P M) (running Q a) (running Q b) := by
  obtain ⟨⟨q,stmt⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  cases stmt with
  | move d =>
    have step := one (P := link P M) (q := .inr (a.q,false)) (r := .inr (q,false))
      (d := d) (b := a.Tape.head) a.Tape (by simp [link,e])
    rw [Turing.Tape.write_self] at step
    exact step
  | write b =>
    have step := one (P := link P M) (q := .inr (a.q,false)) (r := .inr (q,true))
      (d := .right) (b := b) a.Tape (by simp [link,e])
    exact step.trans (back _ _ _ _)

private theorem running_path {a b : Position Λ} (h : Turing.Reaches (TM0.step M) a b) :
    Path (link P M) (running Q a) (running Q b) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (running_step _ _ step)

private theorem running_halt {a : Position Λ} (h : TM0.step M a = none) :
    tick (link P M) (running Q a) = none := by
  have e : M a.q a.Tape.head = none := by simpa [TM0.step] using h
  simp [tick,running,link,e]

theorem attach [Fintype Q] [Fintype Λ] {q₀ q₁ : Q} {data : List Bool}
    (prep : Path P ⟨q₀,Turing.Tape.mk₁ []⟩ ⟨q₁,Turing.Tape.mk₁ data⟩)
    (ready : tick P ⟨q₁,Turing.Tape.mk₁ data⟩ = none) :
    ∃ t : Table (Fintype.card (Linked Q Λ)), ∀ (c : Position Λ),
      c ∈ Turing.eval (TM0.step M) (TM0.init data) →
      ∀ i, c.Tape.right₀.nth i = true → ∃ k, time t = some k ∧ i ≤ k := by
  obtain ⟨t,run⟩ := compile (link P M) (.inl q₀)
  refine ⟨t,?_⟩
  intro c h i mark
  obtain ⟨path,halt⟩ := Turing.mem_eval.mp h
  have begin := (printing_path P M prep).trans (enter P M ready)
  exact run (running Q c) (begin.trans (running_path P M path)) (running_halt _ _ halt) i mark

end
end ShortGroups.Beaver.Binary
