import ShortGroups.Unpack
import ShortGroups.ClockArithmetic
import ShortGroups.ArithmeticTable

/-!
Each copy checks a fixed local query, or one indexed condition on a
shared computation witness. The same choice of witness works for all
copies. The ordinary local predicate is independent of the copy number.
-/

noncomputable section

namespace ShortGroups.Raw.Standard.Wiring

open Block Arithmetic Sampling Input

variable (M : Clock.Finite)

def trial {g : ℕ} (hh : 16 ≤ g) (P : Program g) (r : Record g) :=
  r.q.norm.accepts (checked M.slow hh ((design hh P).tests hh) False) ∨
    (r.q.norm.mode = true ∧ r.q.norm.arity = false ∧
      (r.j < 20*g*g → M.watch g (r.q.norm.signs false) r.w r.j))

section Semantics

variable {g n : ℕ} (hh : 16 ≤ g)

private theorem combined (d : Tests g) (q : Query g) :
    q.accepts (checked M.slow hh d True) ↔
      q.accepts (checked M.slow hh d False) ∨
        (q.mode = true ∧ q.arity = false ∧
          Trigger (byTime (run M.slow) g) none g (Block.view (q.cell false false))) := by
  unfold Query.accepts Query.word
  cases q.mode
  · simp only [Bool.false_eq_true,if_false,false_and,or_false]
    rfl
  · cases q.arity <;> simp [-Prod.exists,checked,table]

theorem trial_iff (large : M.threshold ≤ g) (room : 20*g*g+1 ≤ n) (P : Program g)
    (q : Query g) :
    (∃ w, ∀ j : ℕ, j+1 < n → trial M hh P ⟨q,w,j⟩) ↔
      q.accepts (checked M.slow hh ((design hh P).tests hh) True) := by
  rw [← Query.accepts_norm q,combined, M.watch_iff large]
  constructor
  · rintro ⟨w,ok⟩
    by_cases ordinary : q.norm.accepts (checked M.slow hh ((design hh P).tests hh) False)
    · exact Or.inl ordinary
    · have pos : 0 < 20*g*g := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      obtain ⟨mode,arity,_⟩ := (ok 0 (by omega)).resolve_left ordinary
      exact Or.inr ⟨mode,arity,w,fun j hj => ((ok j (by omega)).resolve_left ordinary).2.2 hj⟩
  · rintro (ordinary | ⟨mode,arity,w,ok⟩)
    · exact ⟨fun _ => false,fun _ _ => Or.inl ordinary⟩
    · exact ⟨w,fun j _ => Or.inr ⟨mode,arity,ok j⟩⟩

end Semantics

theorem trial_test {X : Type} {E : Env X} {g : X → ℕ} {hh : ∀ x, 16 ≤ g x}
    {P : ∀ x, Program (g x)} {r : ∀ x, Record (g x)}
    (D : Decode E r) (large : ∀ x, M.threshold ≤ g x) (width : E.Num g)
    (cap : ∀ x, 10000*g x ≤ E.cap x)
    (readable : ∀ b s, Fields.Access E g hh (fun x => (r x).q.norm.cell b s))
    (evals : Fields.Run E g hh P (fun x => (r x).q.norm)) :
    E.Test fun x => trial M (hh x) (P x) (r x) := by
  have ordinary := Fields.accepts M.slow width (fun x => by have := cap x; omega)
    D.mode D.arity readable evals
  have guard := D.j.lt (((E.const 20).mul width).mul width)
  have condition := M.watch_test (fun x => (r x).q.norm.signs false) (fun x => (r x).w)
    width D.j large (fun x => by have := cap x; omega) (D.isSome false) (D.getD false) D.w
  exact ordinary.or (D.mode.toTest.and ((D.arity.eq (E.bool false)).and (guard.imp condition)))

end ShortGroups.Raw.Standard.Wiring
