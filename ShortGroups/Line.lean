import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Function.Iterate

/-!
One tape, unbounded in both directions. Each configuration has one head.
A local update rule reproduces a step on configurations, hence also the
computation in a finite window with a blank border. The output is read at the
origin. Acceptance freezes the head and its symbol.
-/

noncomputable section

namespace ShortGroups.Line

inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

def Move.shift : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

structure Machine (Γ Q : Type) where
  blank : Γ
  start : Q
  accept : Q
  finish : Γ
  transition : Q → Γ → Γ × Q × Move
  freeze : transition accept finish = (finish,accept,.stay)

structure Config (Γ Q : Type) where
  tape : ℤ → Γ
  head : ℤ
  state : Q

abbrev Cell (Γ Q : Type) := Γ × Option Q

variable {Γ Q : Type}

def Config.cell (s : Config Γ Q) (i : ℤ) : Cell Γ Q :=
  (s.tape i, if i = s.head then some s.state else none)

namespace Machine

variable (M : Machine Γ Q)

def initial (w : ℤ → Γ) : Config Γ Q := ⟨w, 0, M.start⟩

def next (s : Config Γ Q) : Config Γ Q :=
  let d := M.transition s.state (s.tape s.head)
  ⟨fun i => if i = s.head then d.1 else s.tape i, s.head + d.2.2.shift, d.2.1⟩

def run (w : ℤ → Γ) (t : ℕ) := M.next^[t] (M.initial w)

theorem run_succ (w : ℤ → Γ) (t : ℕ) : M.run w (t+1) = M.next (M.run w t) :=
  Function.iterate_succ_apply' _ _ _

def writes : Cell Γ Q → Γ
  | (a,none) => a
  | (a,some q) => (M.transition q a).1

def sends (d : Move) : Cell Γ Q → Option Q
  | (_,none) => none
  | (a,some q) => if (M.transition q a).2.2 = d then some (M.transition q a).2.1 else none

/-- Priority on malformed rows is immaterial. A legal row has just one head. -/
def update (l c r : Cell Γ Q) : Cell Γ Q :=
  (M.writes c, (M.sends .right l).or ((M.sends .stay c).or (M.sends .left r)))

theorem local_step (s : Config Γ Q) (i : ℤ) :
    M.update (s.cell (i-1)) (s.cell i) (s.cell (i+1)) = (M.next s).cell i := by
  obtain ⟨w,h,q⟩ := s
  obtain ⟨a,q',d,hd⟩ : ∃ a q' d, M.transition q (w h) = (a,q',d) :=
    ⟨_,_,_,rfl⟩
  have move (d : Move) : -1 ≤ d.shift ∧ d.shift ≤ 1 := by cases d <;> decide
  by_cases e : i = h
  · subst i
    cases d <;> simp [Config.cell,update,next,writes,sends,hd,Move.shift]
  by_cases l : i - 1 = h
  · have l' : i = h + 1 := by omega
    subst i
    have ne : h+1+1 ≠ h := by omega
    cases d <;> simp [Config.cell,update,next,writes,sends,hd,Move.shift,ne]
  by_cases r : i + 1 = h
  · have r' : i = h - 1 := by omega
    subst i
    have ne : h-1 ≠ h+1 := by omega
    cases d <;> simp [Config.cell,update,next,writes,sends,hd,Move.shift,l,ne]; omega
  have away : i ≠ h + d.shift := by have := move d; omega
  simp [Config.cell,update,next,writes,sends,hd,e,l,r,away]

def accepting : Cell Γ Q := (M.finish,some M.accept)

def unused : Cell Γ Q := (M.blank,none)

theorem frozen {s : Config Γ Q} (h : s.cell 0 = M.accepting) : M.next s = s := by
  obtain ⟨w,i,q⟩ := s
  by_cases hi : 0 = i
  · subst i
    simp [Config.cell,accepting] at h
    obtain ⟨hw,rfl⟩ := h
    have e : (fun j => if j = (0 : ℤ) then M.finish else w j) = w := by
      funext j
      split
      · subst j; exact hw.symm
      · rfl
    simp only [next,hw,M.freeze,Move.shift,add_zero,e]
  · simp [Config.cell,accepting,hi] at h

def Accepts (w : ℤ → Γ) (T : ℕ) : Prop :=
  ∃ t ≤ T, (M.run w t).cell 0 = M.accepting

theorem accepts_last (w : ℤ → Γ) (T : ℕ) :
    M.Accepts w T ↔ (M.run w T).cell 0 = M.accepting := by
  refine ⟨?_,fun h => ⟨T,le_rfl,h⟩⟩
  rintro ⟨t,ht,h⟩
  induction T, ht using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [run_succ,M.frozen ih,ih]

/-- Initial data may occupy the middle half of the rectangle. -/
def Padded (w : ℤ → Γ) (T : ℕ) : Prop :=
  ∀ i : ℤ, i < -(↑T+1) ∨ ↑T+1 ≤ i → w i = M.blank

private theorem quiet : M.update M.unused M.unused M.unused = M.unused := rfl

theorem cone {w : ℤ → Γ} {T : ℕ} (h : M.Padded w T) (t : ℕ) (i : ℤ)
    (hi : i < -(↑T+1) - t ∨ ↑T+1+t ≤ i) : (M.run w t).cell i = M.unused := by
  induction t generalizing i with
  | zero =>
    have e : i ≠ 0 := by omega
    change (M.initial w).cell i = _
    simp [Config.cell,initial,e,h i (by omega),unused]
  | succ t ih =>
    rw [M.run_succ,← M.local_step,ih (i-1) (by omega),ih i (by omega),
      ih (i+1) (by omega),M.quiet]

end Machine

abbrev Column (T : ℕ) := Fin (4*(T+1))
abbrev Row (Γ Q : Type) (T : ℕ) := Column T → Cell Γ Q

def position {T : ℕ} (i : Column T) : ℤ := i.val - 2 * (↑T+1 : ℤ)

def origin (T : ℕ) : Column T := ⟨2*(T+1),by omega⟩

theorem position_origin (T : ℕ) : position (origin T) = 0 := by
  unfold position origin
  simp

namespace Machine

variable (M : Machine Γ Q) {T : ℕ}

/-- The two outer columns are fixed to blank. The same three-cell rule
is used at every interior position. -/
def window (r : Row Γ Q T) : Row Γ Q T := fun i =>
  if h : 0 < i.val ∧ i.val+1 < 4*(T+1) then
    M.update (r ⟨i.val-1,by omega⟩) (r i) (r ⟨i.val+1,h.2⟩)
  else M.unused

def startRow (w : ℤ → Γ) (T : ℕ) : Row Γ Q T :=
  fun i => (M.initial w).cell (position i)

theorem window_run {w : ℤ → Γ} (h : M.Padded w T) (t : ℕ) (ht : t ≤ T) :
    M.window^[t] (M.startRow w T) = fun i => (M.run w t).cell (position i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    funext i
    unfold window
    split
    next hi =>
      rw [M.run_succ,← M.local_step]
      have l : position (T := T) ⟨i.val-1,by omega⟩ = position i - 1 := by
        unfold position; simp only; omega
      have r : position (T := T) ⟨i.val+1,hi.2⟩ = position i + 1 := by
        unfold position; simp only; omega
      dsimp only
      rw [l,r]
    next hi =>
      exact (M.cone h _ _ (by unfold position; omega)).symm

theorem accepts_window {w : ℤ → Γ} (h : M.Padded w T) :
    M.Accepts w T ↔ M.window^[T] (M.startRow w T) (origin T) = M.accepting := by
  rw [M.accepts_last,M.window_run h T le_rfl]
  simp only [position_origin]

def Valid (w : ℤ → Γ) (a : Fin (T+1) → Row Γ Q T) : Prop :=
  a 0 = M.startRow w T ∧ (∀ t : Fin T, a t.succ = M.window (a t.castSucc)) ∧
  a (Fin.last T) (origin T) = M.accepting

theorem tableau {w : ℤ → Γ} (h : M.Padded w T) :
    M.Accepts w T ↔ ∃ a : Fin (T+1) → Row Γ Q T, M.Valid w a := by
  rw [M.accepts_window h]
  constructor
  · intro e
    exact ⟨fun t => M.window^[t.val] (M.startRow w T), rfl,
      fun t => Function.iterate_succ_apply' _ _ _,e⟩
  · rintro ⟨a,h₀,step,accept⟩
    have eq (t : Fin (T+1)) : a t = M.window^[t.val] (M.startRow w T) := by
      induction t using Fin.induction with
      | zero => exact h₀
      | succ t ih => rw [step,ih,Fin.val_succ,Function.iterate_succ_apply']; rfl
    rw [eq] at accept
    exact accept

end Machine
end ShortGroups.Line
