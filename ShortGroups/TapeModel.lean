import ShortGroups.Device
import ShortGroups.Runner

/-!
Right and left tape around a state.  A state applied to a right stack
returns a function of the still unread left stack.  We can therefore
realize the machine equations by actual transformations, without an
assumption about confluence of arbitrary malformed configurations.
-/
namespace ShortGroups.Higman
noncomputable section
open Turing
open scoped Classical

structure Map0 (Z : Type) [Zero Z] where
  act : Z → Z
  atZero : act 0 = 0

namespace Map0
variable {Z : Type} [Zero Z]

@[ext] theorem ext {f g : Map0 Z} (h : ∀ a, f.act a = g.act a) : f = g := by
  cases f; cases g
  congr 1
  exact funext h

instance : MonoidWithZero (Map0 Z) where
  one := ⟨id,rfl⟩
  mul f g := ⟨f.act ∘ g.act,by simp [atZero]⟩
  zero := ⟨fun _ => 0,rfl⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero f := ext fun _ => f.atZero

@[simp] theorem mul_act (f g : Map0 Z) (a : Z) : (f*g).act a = f.act (g.act a) := rfl
@[simp] theorem zero_act (a : Z) : (0 : Map0 Z).act a = 0 := rfl
@[simp] theorem one_act (a : Z) : (1 : Map0 Z).act a = a := rfl
end Map0

namespace Machine
variable (M : Clock.Finite) (X : Type)

abbrev Stack := ListBlank M.Γ
abbrev nil : Stack M := ListBlank.mk []

def halt (c : M.Config) : Prop := ∃ k, M.done (M.advance^[k] c) = true

theorem next {c d : M.Config} (h : TM0.step M.tm c = some d) : halt M c ↔ halt M d := by
  have move : M.advance c = d := by rw [Clock.Finite.advance,h]; rfl
  constructor
  · rintro ⟨_|k,e⟩
    · have eq := (M.done_iff c).mp e
      rw [h] at eq
      contradiction
    · rw [Function.iterate_succ_apply,move] at e
      exact ⟨k,e⟩
  · rintro ⟨k,e⟩
    exact ⟨k+1,by rw [Function.iterate_succ_apply,move]; exact e⟩

theorem initial (p : List Bool) : halt M (M.begin p) ↔ M.value p ≠ none := by
  rw [Option.ne_none_iff_exists']
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨i,_,hi⟩ := (M.byTime p k).mp e
    exact ⟨i,hi⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,((M.value_iff p k).mp hk).1⟩

inductive Point where
  | raw (w : List X)
  | tape (r : Stack M) (w : List X)
  | probe (answer : Stack M → Option (List X))

instance : Zero (Point M X) := ⟨.probe (fun _ => none)⟩

inductive Letter where
  | symbol (x : X)
  | tag (x : X)
  | openTape
  | bottom
  | stop
  | top
  | state (q : M.Λ)
  | left (a : M.Γ)
  | right (a : M.Γ)
  deriving Fintype

variable {X}
open Point Letter

/-- All symbol tags are carried through the calculation unchanged. -/
def answer (q : M.Λ) (r : Stack M) (w : List X) (l : Stack M) : Option (List X) :=
  if halt M ⟨q,Tape.mk' l r⟩ then none else some w

variable (code : X → List Bool)

def action : Letter M X → Point M X → Point M X
  | .symbol x, raw w => raw (x::w)
  | .tag x, tape r w => tape r (x::w)
  | .tag x, probe p => probe fun l => (p l).map (x :: ·)
  | .openTape, raw w => tape (ListBlank.mk ((w.flatMap code).map M.digit)) w
  | .bottom, z => if z = 0 then 0 else raw []
  | .stop, z => if z = 0 then 0 else tape (nil M) []
  | .top, probe p => probe fun _ => p (nil M)
  | .state q, tape r w => probe (answer M q r w)
  | Letter.left a, probe p => probe fun l => p (l.cons a)
  | Letter.right a, tape r w => tape (r.cons a) w
  | _, _ => 0

def op (a : Letter M X) : Map0 (Point M X) :=
  ⟨action M code a,by cases a <;> first | rfl | simp [action]⟩

local notation "g" => (op M code)

theorem halt_op (q : M.Λ) (a : M.Γ) (h : M.tm q a = none) :
    g (state q) * g (Letter.right a) = 0 := by
  ext z
  cases z with
  | tape r w =>
    change probe (answer M q (r.cons a) w) = probe (fun _ => none)
    congr 1; funext l
    have e : halt M ⟨q,Tape.mk' l (r.cons a)⟩ :=
      ⟨0,(M.done_iff _).mpr (by simp [TM0.step,h])⟩
    exact if_pos e
  | _ => rfl

theorem write_op (q t : M.Λ) (a b : M.Γ) (h : M.tm q a = some (t,.write b)) :
    g (state q) * g (Letter.right a) = g (state t) * g (Letter.right b) := by
  ext z
  cases z with
  | tape r w =>
    change probe (answer M q (r.cons a) w) = probe (answer M t (r.cons b) w)
    congr 1; funext l
    have e : TM0.step M.tm ⟨q,Tape.mk' l (r.cons a)⟩ = some ⟨t,Tape.mk' l (r.cons b)⟩ := by
      simp [TM0.step,h,Tape.write_mk']
    simp only [answer,next M e]
  | _ => rfl

theorem right_op (q t : M.Λ) (a : M.Γ) (h : M.tm q a = some (t,.move .right)) :
    g (state q) * g (Letter.right a) = g (Letter.left a) * g (state t) := by
  ext z
  cases z with
  | tape r w =>
    change probe (answer M q (r.cons a) w) = probe (fun l => answer M t r w (l.cons a))
    congr 1; funext l
    have e : TM0.step M.tm ⟨q,Tape.mk' l (r.cons a)⟩ = some ⟨t,Tape.mk' (l.cons a) r⟩ := by
      simp [TM0.step,h,Tape.move_right_mk']
    simp only [answer,next M e]
  | _ => rfl

theorem left_op (q t : M.Λ) (a b : M.Γ) (h : M.tm q a = some (t,.move .left)) :
    g (Letter.left b) * g (state q) * g (Letter.right a) = g (state t) * g (Letter.right b) * g (Letter.right a) := by
  ext z
  cases z with
  | tape r w =>
    change probe (fun l => answer M q (r.cons a) w (l.cons b)) =
      probe (answer M t ((r.cons a).cons b) w)
    congr 1; funext l
    have e : TM0.step M.tm ⟨q,Tape.mk' (l.cons b) (r.cons a)⟩ =
        some ⟨t,Tape.mk' l ((r.cons a).cons b)⟩ := by
      simp [TM0.step,h,Tape.move_left_mk']
    simp only [answer,next M e]
  | _ => rfl

theorem blank : ListBlank.cons (default : M.Γ) (nil M) = nil M :=
  ListBlank.cons_head_tail (nil M)

theorem left_nil : g top * g (Letter.left default) = g top := by
  ext z
  cases z with
  | probe p =>
    change probe (fun _ => p (ListBlank.cons default (nil M))) = probe (fun _ => p (nil M))
    rw [blank]
  | _ => rfl

theorem right_nil : g (Letter.right default) * g stop = g stop := by
  ext z
  rw [Map0.mul_act]
  change action M code _ (if z = 0 then 0 else tape (nil M) []) =
      if z = 0 then 0 else tape (nil M) []
  split
  · rfl
  · change tape (ListBlank.cons default (nil M)) _ = tape _ _
    rw [blank]

theorem tag_top (x : X) : Commute (g (tag x)) (g top) := by
  unfold Commute SemiconjBy
  ext z
  cases z <;> rfl

theorem tag_right (x : X) (a : M.Γ) :
    Commute (g (tag x)) (g (Letter.right a)) := by
  unfold Commute SemiconjBy
  ext z
  cases z <;> rfl

theorem tag_state (x : X) (q : M.Λ) :
    Commute (g (tag x)) (g (state q)) := by
  unfold Commute SemiconjBy
  ext z
  cases z with
  | tape r w =>
    change probe (fun l => (answer M q r w l).map (x :: ·)) = probe (answer M q r (x::w))
    congr 1; funext l; unfold answer; split <;> rfl
  | _ => rfl

def put (v : List M.Γ) : List (Letter M X) := v.map Letter.right

theorem put_tape (v r : List M.Γ) (w : List X) :
    ((put M v).map g).prod.act (tape (ListBlank.mk r) w) =
        tape (ListBlank.mk (v++r)) w := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [put,List.map_cons,List.map_cons,List.prod_cons,Map0.mul_act]
    unfold put at ih
    rw [ih]
    rfl

theorem start_symbol (x : X) :
    g openTape * g (symbol x) = g (tag x) * ((put M ((code x).map M.digit)).map g).prod * g openTape := by
  ext z
  simp only [Map0.mul_act]
  cases z with
  | raw w =>
    change tape (ListBlank.mk (((code x) ++ w.flatMap code).map M.digit)) (x::w) =
      (g _).act (((put M _).map g).prod.act (tape (ListBlank.mk ((w.flatMap code).map M.digit)) w))
    rw [put_tape,List.map_append]
    rfl
  | _ =>
    change 0 = (g _).act (((put M _).map g).prod.act 0)
    rw [Map0.atZero,Map0.atZero]

theorem start_nil : g openTape * g bottom = g stop := by
  ext z
  change action M code openTape (if z = 0 then 0 else raw []) =
    if z = 0 then 0 else tape (nil M) []
  split <;> rfl

def headWord : List (Letter M X) :=
  [top,state default,Letter.right M.a,Letter.right M.b,openTape]

def loaded (w : List X) : Point M X :=
  if M.value (w.flatMap code) = none then probe (fun _ => some w) else 0

theorem head_raw (w : List X) :
    ((headWord M).map g).prod.act (raw w) = loaded M code w := by
  change probe (fun _ => answer M default
    (ListBlank.mk (M.input (w.flatMap code))) w (nil M)) = _
  unfold answer
  change probe (fun _ => if halt M (M.begin (w.flatMap code)) then none else some w) = _
  simp only [initial,loaded]
  by_cases e : M.value (w.flatMap code) = none <;> simp [e]; rfl

theorem head_other {z : Point M X} (h : ((headWord M).map g).prod.act z ≠ 0) :
    ∃ w, z = raw w := by
  cases z with
  | raw w => exact ⟨w,rfl⟩
  | _ => exact False.elim (h rfl)

theorem tail_action (w : List X) (z : Point M X) (hz : z ≠ 0) :
    (tailWord g symbol [bottom] w).act z = raw w := by
  induction w with
  | nil =>
    change (if z = 0 then 0 else raw []) = _
    rw [if_neg hz]
  | cons x w ih =>
    unfold tailWord at *
    rw [List.map_cons,List.prod_cons,mul_assoc,Map0.mul_act,ih]
    rfl

local notation "endOf" => (tailWord g symbol [bottom])
local notation "readHead" => (List.prod (List.map g (headWord M)))

theorem tail_ne (w : List X) : endOf w ≠ 0 := by
  intro e
  have eq := tail_action M code w (raw []) (by intro h; cases h)
  rw [e,Map0.zero_act] at eq
  cases eq

theorem tail_inj : Function.Injective endOf := by
  intro u v e
  apply Point.raw.inj (M := M)
  rw [←tail_action M code u (raw []) (by intro h; cases h),e]
  exact tail_action M code v _ (by intro h; cases h)

theorem peel (x : X) (m : Map0 (Point M X)) (w : List X)
    (e : g (symbol x) * m = endOf w) :
    ∃ u, w = x::u ∧ m = endOf u := by
  have h (z : Point M X) (hz : z ≠ 0) : ∃ v, m.act z = raw v ∧ x::v = w := by
    have eq := tail_action M code w z hz
    rw [← e,Map0.mul_act] at eq
    cases t : m.act z with
    | raw v =>
      rw [t] at eq
      exact ⟨v,rfl,Point.raw.inj eq⟩
    | _ => rw [t] at eq; cases eq
  obtain ⟨u,_,rfl⟩ := h (raw []) (by intro eq; cases eq)
  refine ⟨u,rfl,?_⟩
  ext z
  by_cases hz : z = 0
  · rw [hz,Map0.atZero,Map0.atZero]
  obtain ⟨v,eq,ev⟩ := h z hz
  rw [eq,tail_action _ _ _ _ hz,(List.cons.inj ev).2]

theorem head_zero (w : List X) (h : M.value (w.flatMap code) ≠ none) :
    readHead * endOf w = 0 := by
  ext z
  by_cases hz : z = 0
  · rw [hz,Map0.atZero,Map0.atZero]
  rw [Map0.mul_act,tail_action _ _ _ _ hz,head_raw,loaded,if_neg h,Map0.zero_act]

theorem sound (w : List X) (h : readHead * endOf w = 0) :
    M.value (w.flatMap code) ≠ none := by
  intro ne
  have e := congrArg (fun m => Map0.act m (raw [])) h
  dsimp only at e
  rw [Map0.mul_act,tail_action _ _ _ _ (by intro h; cases h),
    head_raw,loaded,if_pos ne,Map0.zero_act] at e
  exact Option.noConfusion (congrFun (Point.probe.inj e) (nil M))

theorem isolate (m : Map0 (Point M X)) (w : List X)
    (e : readHead * m = readHead * endOf w) (h : readHead * m ≠ 0) :
    m = endOf w := by
  have live : M.value (w.flatMap code) = none :=
    Classical.byContradiction fun he => h (e.trans (head_zero M code w he))
  ext z
  by_cases hz : z = 0
  · rw [hz,Map0.atZero,Map0.atZero]
  have eq := congrArg (fun k => Map0.act k z) e
  dsimp only at eq
  rw [Map0.mul_act,Map0.mul_act,tail_action _ _ _ _ hz,head_raw,loaded,if_pos live] at eq
  have ne : (readHead).act (m.act z) ≠ 0 := by
    rw [eq]
    intro hn
    exact Option.noConfusion (congrFun (Point.probe.inj hn) (nil M))
  obtain ⟨v,hv⟩ := head_other M code ne
  rw [hv,tail_action _ _ _ _ hz]
  rw [hv,head_raw,loaded] at eq
  split at eq
  · exact congrArg Point.raw (Option.some.inj (congrFun (Point.probe.inj eq) (nil M)))
  · exact Option.noConfusion (congrFun (Point.probe.inj eq) (nil M))
end Machine
end
end ShortGroups.Higman
