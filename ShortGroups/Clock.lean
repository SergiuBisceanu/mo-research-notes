import ShortGroups.Binary

/-!
The first halt of a fixed finite machine on a literal bit string.
A halt is absorbing in the bounded simulation. We also give the simulation
by a pair of finite lists, so its bounded test is primitive recursive.
-/

noncomputable section

namespace ShortGroups.Clock

open Turing

structure Finite where
  Γ : Type
  Λ : Type
  [symbols : Fintype Γ]
  [states : Fintype Λ]
  [blank : Inhabited Γ]
  [start : Inhabited Λ]
  tm : TM0.Machine Γ Λ
  a : Γ
  b : Γ
  digit : Bool → Γ

attribute [instance] Finite.symbols Finite.states Finite.blank Finite.start

namespace Finite

variable (M : Finite)

abbrev Config := TM0.Cfg M.Γ M.Λ

def input (p : List Bool) := M.a :: M.b :: p.map M.digit

def begin (p : List Bool) : M.Config := TM0.init (M.input p)

def advance (c : M.Config) : M.Config := (TM0.step M.tm c).getD c

def orbit (p : List Bool) (t : ℕ) := M.advance^[t] (M.begin p)

theorem orbit_succ (p : List Bool) (t : ℕ) :
    M.orbit p (t+1) = M.advance (M.orbit p t) := Function.iterate_succ_apply' _ _ _

def done (c : M.Config) : Bool := (M.tm c.q c.Tape.head).isNone

theorem done_iff (c : M.Config) : M.done c = true ↔ TM0.step M.tm c = none := by
  simp [done,TM0.step]

def stopped (p : List Bool) (t : ℕ) := M.done (M.orbit p t)

open Classical in
def value : Machine := fun p => (Nat.rfind fun k => Part.some (M.stopped p k)).toOption

theorem value_iff (p : List Bool) (t : ℕ) :
    M.value p = some t ↔ M.stopped p t = true ∧ ∀ j < t, M.stopped p j = false := by
  classical
  rw [value,Part.toOption_eq_some_iff,Nat.mem_rfind]
  simp only [Part.mem_some_iff]
  exact ⟨fun h => ⟨h.1.symm,fun _ l => (h.2 l).symm⟩,
    fun h => ⟨h.1.symm,fun l => (h.2 _ l).symm⟩⟩

variable {p : List Bool} {t : ℕ}

theorem stopped_mono {k : ℕ} (ht : M.stopped p t = true) (hle : t ≤ k) :
    M.stopped p k = true := by
  induction k, hle using Nat.le_induction with
  | base => exact ht
  | succ k _ ih =>
    unfold stopped at *
    rw [M.orbit_succ,advance,(M.done_iff _).mp ih]
    exact ih

theorem byTime (p : List Bool) (t : ℕ) :
    M.stopped p t = true ↔ ∃ k ≤ t, M.value p = some k := by
  constructor
  · intro ht
    have e : ∃ k, M.stopped p k = true := ⟨_,ht⟩
    refine ⟨Nat.find e,Nat.find_min' e ht,(M.value_iff ..).mpr ⟨Nat.find_spec e,?_⟩⟩
    intro i hi
    exact Bool.eq_false_iff.mpr (Nat.find_min e hi)
  · rintro ⟨k,le,hk⟩
    exact M.stopped_mono ((M.value_iff ..).mp hk).1 le

theorem reached (p : List Bool) (t : ℕ) :
    Turing.Reaches (TM0.step M.tm) (M.begin p) (M.orbit p t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [orbit_succ,advance]
    cases e : TM0.step M.tm (M.orbit p t) with
    | none => exact ih
    | some c => exact ih.tail e

theorem eval_of_value (ht : M.value p = some t) :
    M.orbit p t ∈ Turing.eval (TM0.step M.tm) (M.begin p) :=
  Turing.mem_eval.mpr ⟨M.reached p t,(M.done_iff _).mp ((M.value_iff p t).mp ht).1⟩

theorem halts (p : List Bool) :
    (M.value p).isSome ↔ (TM0.eval M.tm (M.input p)).Dom := by
  rw [Option.isSome_iff_exists,Part.dom_iff_mem]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,Part.mem_map _ (M.eval_of_value ht)⟩
  · rintro ⟨_,ht⟩
    obtain ⟨c,hc,he⟩ := (Part.mem_map_iff _).mp ht
    obtain ⟨path,last⟩ := Turing.mem_eval.mp hc
    have ex : ∃ k, M.orbit p k = c := by
      clear last ht hc he
      induction path with
      | refl => exact ⟨0,rfl⟩
      | tail _ step ih =>
        obtain ⟨k,rfl⟩ := ih
        refine ⟨k+1,?_⟩
        rw [orbit_succ,advance,Option.mem_def.mp step]; rfl
    obtain ⟨k,rfl⟩ := ex
    obtain ⟨i,_,e⟩ := (M.byTime p k).mp ((M.done_iff _).mpr last)
    exact ⟨i,e⟩

/-- After t steps every nonblank symbol to the right of the head lies
strictly before the old right endpoint plus t. -/
theorem range (p : List Bool) (t i : ℕ) (hi : (M.input p).length + t ≤ i) :
    (M.orbit p t).Tape.nth i = default := by
  induction t generalizing i with
  | zero =>
    change (Turing.Tape.mk₁ (M.input p)).nth i = _
    rw [Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,ListBlank.nth_mk]
    exact List.getI_eq_default _ (by omega)
  | succ t ih =>
    rw [orbit_succ,advance,TM0.step]
    cases M.tm (M.orbit p t).q (M.orbit p t).Tape.head with
    | none => exact ih i (by omega)
    | some pair =>
      rcases pair with ⟨q,(_|b)⟩
      · rename_i d
        cases d with
        | left =>
          change ((M.orbit p t).Tape.move .left).nth i = _
          rw [Turing.Tape.move_left_nth,show (i : ℤ)-1 = ↑(i-1 : ℕ) by omega]
          exact ih _ (by omega)
        | right =>
          change ((M.orbit p t).Tape.move .right).nth i = _
          rw [Turing.Tape.move_right_nth,show (i : ℤ)+1 = ↑(i+1) by omega]
          exact ih _ (by omega)
      · change ((M.orbit p t).Tape.write b).nth i = _
        rw [Turing.Tape.write_nth,if_neg (by omega)]
        exact ih _ (by omega)

section Lists

private abbrev Data := M.Λ × List M.Γ × List M.Γ

private def view (s : M.Data) : M.Config := ⟨s.1,Turing.Tape.mk₂ s.2.1 s.2.2⟩

private def instruction (u : M.Λ × M.Γ) : M.Λ × M.Γ × Bool × Bool :=
  match M.tm u.1 u.2 with
  | none => (u.1,u.2,false,false)
  | some (q,.move .left) => (q,u.2,true,false)
  | some (q,.move .right) => (q,u.2,false,true)
  | some (q,.write a) => (q,a,false,false)

private def move (x : (M.Λ × M.Γ × Bool × Bool) × List M.Γ × List M.Γ) : M.Data :=
  let (q,a,l,r) := x.1
  let (L,R) := x.2
  (q,bif l then (L.tail,L.headI::a::R.tail) else
     bif r then (a::L,R.tail) else (L,a::R.tail))

private def jump (s : M.Data) := M.move (M.instruction (s.1,s.2.2.headI),s.2)

private theorem project (s : M.Data) : M.view (M.jump s) = M.advance (M.view s) := by
  rcases s with ⟨q,l,r⟩
  simp only [jump,move,instruction,view,advance,TM0.step]
  rw [show (Turing.Tape.mk₂ l r).head = r.headI from rfl]
  cases h : M.tm q r.headI with
  | none => rfl
  | some pair =>
    rcases pair with ⟨_,(d|_)⟩
    · cases d <;> rfl
    · rfl

private theorem projects (s : M.Data) (k : ℕ) :
    M.view (M.jump^[k] s) = M.advance^[k] (M.view s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',project,ih]

open Primrec in
private theorem move_pr [Primcodable M.Γ] [Primcodable M.Λ] : Primrec M.move := by
  let lead := fun x : (M.Λ × M.Γ × Bool × Bool) × List M.Γ × List M.Γ => x.1.2.1
  have a : Primrec lead := fst.comp (snd.comp fst)
  have tail : Primrec fun x : (M.Λ × M.Γ × Bool × Bool) × List M.Γ × List M.Γ =>
      x.1.2.1 :: x.2.2.tail := list_cons.comp a (list_tail.comp (snd.comp snd))
  exact (fst.comp fst).pair (Primrec.cond (fst.comp (snd.comp (snd.comp fst)))
    ((list_tail.comp (fst.comp snd)).pair (list_cons.comp (list_headI.comp (fst.comp snd)) tail))
    (Primrec.cond (snd.comp (snd.comp (snd.comp fst)))
      ((list_cons.comp a (fst.comp snd)).pair (list_tail.comp (snd.comp snd)))
      ((fst.comp snd).pair tail)))

open Primrec in
theorem stopped_pr : Primrec₂ M.stopped := by
  letI : Primcodable M.Γ := Primcodable.ofEquiv _ (Fintype.equivFin M.Γ)
  letI : Primcodable M.Λ := Primcodable.ofEquiv _ (Fintype.equivFin M.Λ)
  let start (p : List Bool) : M.Data := (default,[],M.input p)
  let read (s : M.Data) : M.Λ × M.Γ := (s.1,s.2.2.headI)
  have rd : Primrec read := fst.pair (list_headI.comp (snd.comp snd))
  have j : Primrec M.jump := M.move_pr.comp (((dom_finite M.instruction).comp rd).pair snd)
  have init : Primrec start :=
    (const default).pair ((const []).pair (list_cons.comp (const M.a)
      (list_cons.comp (const M.b) (list_map Primrec.id ((dom_finite M.digit).comp snd).to₂))))
  have sim : Primrec fun x : List Bool × ℕ => M.jump^[x.2] (start x.1) :=
    nat_iterate snd (init.comp fst) (j.comp snd).to₂
  let halt (u : M.Λ × M.Γ) := (M.tm u.1 u.2).isNone
  refine ((dom_finite halt).comp (rd.comp sim)).to₂.of_eq ?_
  intro p k
  change M.done (M.view (M.jump^[k] (start p))) = _
  rw [projects]
  rfl

theorem effective : Invariance.Effective M.value :=
  Invariance.effective_of_bounded M.stopped M.stopped_pr.to_comp M.byTime

end Lists

end Finite

end ShortGroups.Clock
