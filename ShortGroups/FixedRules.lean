import ShortGroups.Copies
import ShortGroups.Header
import ShortGroups.WiringRun
import ShortGroups.MonitorQuery
import ShortGroups.Parallel
import ShortGroups.UniversalRules
import ShortGroups.Runner

/-!
One formula works at every sufficiently large width. When the input to
that formula contains a program a, it checks a proposed rule of the
table defined by a at that width. Specialization supplies the same a at
every level. The threshold may be chosen after specialization.
-/
noncomputable section

namespace ShortGroups.Raw.Standard.Wiring
open Arithmetic Physical
set_option maxHeartbeats 2000000

variable (M : Clock.Finite)

structure Request where
  a : List Bool
  g : ℕ
  height : 16 ≤ g
  large : M.threshold ≤ g
  ready : Ready a g
  r : Record g
  fits : r.j < 2^g

def registers : Env (Request M) where
  input x := Physical.input x.a x.r
  cap x := Expr.bound (Physical.input x.a x.r)

def question (x : Request M) :=
  trial M x.height (program (array (base x.a x.g))) x.r

theorem uniform : (registers M).Test (question M) := by
  let E := registers M
  have cap (x : Request M) : 10000*x.g ≤ E.cap x := Nat.le_add_right _ _
  have ht : E.Num Request.g := E.read 2
  have code : E.Num fun x => OAI.SourceBurnside.FiniteTable.Codec.binaryValue x.a := E.read 0
  have len : E.Num fun x => x.a.length := E.read 1
  have hall : E.Word fun x => x.r.packed :=
    (E.read 5).congr fun x => input_data x.a x.r
  have D : Decode E Request.r :=
    decode hall ht cap Request.height Request.fits
  have read (b s : Bool) : Fields.Access E Request.g Request.height
      (fun x => x.r.q.norm.cell b s) :=
    Fields.decoded Request.height (D.slots b s) (ht.pow fun x => by have := cap x; omega)
  apply trial_test M D Request.large ht cap read
  have S := simple (A:=Request.a) Request.ready ht code len
    (fun _ => Nat.le_add_left _ _) (fun x => by have := cap x; omega)
  refine S.run ht (fun x => by have := cap x; omega) read ?_
  intro b t
  cases t
  · have bit := (D.isSome b).atBit (E.const 0) ht (fun x => by have := cap x; omega)
    refine bit.congr fun x => ?_
    have h : 0 < x.g := by have := x.height; omega
    simp [Env.readBit,h]
  · have bit := (D.getD b).atBit (E.const 0) ht (fun x => by have := cap x; omega)
    refine bit.congr fun x => ?_
    have h : 0 < x.g := by have := x.height; omega
    simp [Env.readBit,h]

/-- Every guessed bit outside the first row belongs to just one copy.
The first row stores a single witness shared by all copies. -/
theorem fixed :
    ∃ (a : List Bool) (B : ℕ), 16 ≤ B ∧ ∀ h ≥ B, Even h →
      ∀ hh : 16 ≤ 2*h, Recognizes (array (base a h))
        (Block.checked M.slow hh ((design hh (program (array (base a (2*h))))).tests hh) True) := by
  classical
  obtain ⟨e,he⟩ := uniform M
  have spec (x : Request M) :
      (Expr.checked e).eval (Physical.input x.a x.r) = 1 ↔ question M x := by
    rw [Expr.correct e _ (he x).1]
    have eq : e.eval (Physical.input x.a x.r) = if question M x then 1 else 0 := (he x).2
    rw [eq]
    by_cases v : question M x <;> simp [v]
  obtain ⟨a,m,ha⟩ := launch e
  obtain ⟨b,hb⟩ := OAI.SourceBurnside.ExponentialThreshold.scaled 80 2 2 (by decide)
  refine ⟨a,max 16 (max M.threshold (max m b)),by omega,?_⟩
  intro h height even hh q
  have fit := (ha h (by omega)).1
  have shared : 10*(2*h) ≤ count h := by have := fit.2.2.2.2.1; unfold count; omega
  have room : 20*(2*h)*(2*h) + 1 ≤ count h := by
    have := hb h (by omega)
    unfold count
    nlinarith
  rw [pass_iff even shared,← trial_iff M hh (by omega) room]
  apply exists_congr
  intro w
  apply forall_congr'
  intro j
  apply forall_congr'
  intro small
  have bound : j < 2^(2*h) :=
    (Nat.lt_of_succ_lt small).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let x : Request M := ⟨a,2*h,hh,by omega,(ha (2*h) (by omega)).1,⟨q,w,j⟩,bound⟩
  exact ((ha h (by omega)).2 x.r even).trans (spec x)

theorem exists_rules : ∃ u : UniversalRules, ∀ p,
    u.M p = none ↔ Interpreter.U p = none := by
  obtain ⟨K,diverge,hk⟩ := Clock.runner Invariance.padded_effective
  obtain ⟨a,B,hB,f⟩ := fixed K
  refine ⟨⟨K.slow,K.slow_executes.trans hk,B,hB,fun h => array (base a h),
    fun h hb ev => f h hb ev (by omega)⟩,?_⟩
  intro p
  change K.slow p = none ↔ _
  rw [Clock.Finite.slow, Option.map_eq_none_iff,diverge]

end ShortGroups.Raw.Standard.Wiring

namespace ShortGroups

def universalRules : Raw.Standard.UniversalRules := Raw.Standard.Wiring.exists_rules.choose

open Span.Presentation

/-- The order bound applies to each program at the given bit budget.
The same presentation is infinite in the divergent case. -/
theorem program_groups :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16, ∀ p : List Bool, p.length ≤ m * Nat.log 2 m →
      ∃ d : SyntaxAt (C*m), cost d ≤ C*m ∧ commutator (groupOf d) = ⊤ ∧
        (Finite (groupOf d) ↔ ∃ t, Interpreter.U p = some t) ∧
        ∀ t, Interpreter.U p = some t → t ≤ Nat.card (groupOf d) := by
  let u := universalRules
  refine ⟨u.multiplier,Nat.succ_pos _,fun m hm p len => ?_⟩
  have room : scale (@Fintype.card _ (u.levels.finite 0)) * m ≤ u.multiplier * m :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨d,hp⟩ := Rules.realize_program u.implements (fits len) (exponent_large hm).1
    ((linear_charge _ hm).trans room)
  refine ⟨d.presentation,d.fits,hp,?_,?_⟩
  · rw [d.finite_iff]
    have eq : u.M p = none ↔ Interpreter.U p = none :=
      Raw.Standard.Wiring.exists_rules.choose_spec p
    cases e : u.M p <;> cases f : Interpreter.U p <;> simp_all
  · intro t h
    obtain ⟨s,hs,le⟩ := u.exec p t h
    exact le.trans (d.time_le hs)

/-- Every fixed partial recursive clock has short perfect presentations.
The interpreter reads a fixed prefix followed by the unmodified input,
so both halting and divergence are preserved. Its clock reports
at least 2^(t+1) on an evaluation with output t. -/
theorem exponential_program_groups {V : Machine} (ev : Invariance.Effective V) :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16, ∀ p : List Bool, p.length ≤ m * Nat.log 2 m →
      ∃ d : SyntaxAt (C*m), cost d ≤ C*m ∧ commutator (groupOf d) = ⊤ ∧
        (Finite (groupOf d) ↔ ∃ t, V p = some t) ∧
        ∀ t, V p = some t → 2^(t+1) ≤ Nat.card (groupOf d) := by
  unfold Invariance.Effective Partrec at ev
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp ev
  obtain ⟨C,pos,groups⟩ := program_groups
  let e := Interpreter.tag c
  refine ⟨C * (e.length + 1),Nat.mul_pos pos (Nat.succ_pos _),fun m hm p len => ?_⟩
  let n := (e.length + 1) * m
  have mn : m ≤ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have lg : 1 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have room : (e ++ p).length ≤ n * Nat.log 2 n := by
    rw [List.length_append]
    refine le_trans ?_ (Nat.mul_le_mul_left n (Nat.log_mono_right mn))
    unfold n
    rw [add_mul,one_mul,add_mul]
    exact Nat.add_le_add
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans (Nat.le_mul_of_pos_right _ lg)) len
  rw [Nat.mul_assoc]
  obtain ⟨d,hd,perfect,finite,bound⟩ := groups n (hm.trans mn) (e ++ p) room
  have eval : (Interpreter.program (e ++ p)).eval (Encodable.encode
      (Interpreter.data (e ++ p))) = Part.ofOption (V p) := by
    unfold e
    rw [Interpreter.program_tag,Interpreter.data_tag,hc]
    cases h : V p <;> simp [h]
  refine ⟨d,hd,perfect,?_,?_⟩
  · rw [finite,Interpreter.halts,eval]
    cases V p <;> simp
  · intro t ht
    rw [ht] at eval
    obtain ⟨s,hs,_⟩ := Interpreter.executes _ _ eval
    obtain ⟨k,hk,hclock⟩ := (Interpreter.spec _ _).mp hs
    have ok := (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
    obtain ⟨x,lt,hx⟩ := (Interpreter.check_iff _ _).mp ok
    have xt : x = t :=
      Part.mem_unique (Nat.Partrec.Code.evaln_sound hx) (Part.eq_some_iff.mp eval)
    refine le_trans ?_ (bound s hs)
    rw [← hclock, Interpreter.clock]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem states :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      Beaver.S (n/a) ≤ perfectOrder n ∧ perfectOrder n ≤ maxOrder n ∧
      maxOrder n ≤ Beaver.S (b*n) := universalRules.states

theorem bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      busy V (n * Nat.log 2 n / a) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy V (b * n * Nat.log 2 n) :=
  universalRules.bits ev uv

theorem degree :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (Search.halts n)) :=
  universalRules.degree

theorem perfect_degree :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Search.halts n)) :=
  universalRules.perfect_degree

theorem majorant {f : ℕ → ℕ} (bound : ∀ n, maxOrder n ≤ f n) :
    TuringReducible (fun n => Part.some (Search.halts n)) (fun n => Part.some (f n)) :=
  universalRules.majorant bound

theorem dominates {f : ℕ → ℕ} (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < maxOrder n :=
  universalRules.dominates hf

/-- A single query to any majorant suffices. The input to the query
is computable from the program, before any evaluation takes place. -/
theorem one_query :
    ∃ budget : Nat.Partrec.Code → ℕ, Computable budget ∧
      ∀ f : ℕ → ℕ, (∀ n, maxOrder n ≤ f n) → ∀ c : Nat.Partrec.Code,
        (c.eval 0).Dom ↔ (Nat.Partrec.Code.evaln (f (budget c)) c 0).isSome :=
  Rules.halting_cutoff universalRules.implements
    (universalRules.exec.trans Interpreter.deadline.choose_spec)

theorem not_computable : ¬ Computable maxOrder :=
  Rules.noncomputable_order universalRules.implements
    (universalRules.exec.trans Interpreter.deadline.choose_spec)

/-- The same single query suffices when the oracle only bounds the
orders of perfect groups. The larger budget is still computable from
the program alone. -/
theorem perfect_one_query :
    ∃ budget : Nat.Partrec.Code → ℕ, Computable budget ∧
      ∀ f : ℕ → ℕ, (∀ n, perfectOrder n ≤ f n) → ∀ c : Nat.Partrec.Code,
        (c.eval 0).Dom ↔ (Nat.Partrec.Code.evaln (f (budget c)) c 0).isSome := by
  obtain ⟨budget, computableBudget, cutoff⟩ := one_query
  obtain ⟨A, bound⟩ := universalRules.perfect_majorant
  have enlarge : Computable (fun n : ℕ => A * (n + 16)) :=
    (Primrec.nat_mul.comp (Primrec.const A)
      (Primrec.nat_add.comp .id (Primrec.const 16))).to_comp
  refine ⟨fun c => A * (budget c + 16), enlarge.comp computableBudget, ?_⟩
  intro f major
  exact cutoff (fun n => f (A * (n + 16))) (fun n => (bound n).trans (major _))

theorem effective_program_groups {V : Machine} (ev : Invariance.Effective V) :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16, ∀ p : List Bool, p.length ≤ m * Nat.log 2 m →
      ∃ d : SyntaxAt (C*m), cost d ≤ C*m ∧ commutator (groupOf d) = ⊤ ∧
        (Finite (groupOf d) ↔ ∃ t, V p = some t) ∧
        ∀ t, V p = some t → t ≤ Nat.card (groupOf d) := by
  obtain ⟨C,pos,h⟩ := exponential_program_groups ev
  refine ⟨C,pos,fun m hm p len => ?_⟩
  obtain ⟨d,cost,perfect,finite,bound⟩ := h m hm p len
  refine ⟨d,cost,perfect,finite,fun t ht => le_trans ?_ (bound t ht)⟩
  exact (Nat.le_succ t).trans Nat.lt_two_pow_self.le

/-- A single change of scale works in both directions for every positive budget. -/
theorem linear_comparison :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Beaver.S n ≤ perfectOrder (C*n) ∧ perfectOrder (C*n) ≤ maxOrder (C*n) ∧
      maxOrder n ≤ Beaver.S (C*n) := by
  obtain ⟨a, b, ha, hb, N, bound⟩ := states
  let k := N + 1
  let C := max a (b*k)
  have hc : 0 < C := ha.trans_le (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro n hn
  have large : N ≤ k*n := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right k hn)
  have small : n ≤ k*n := Nat.le_mul_of_pos_left n (Nat.succ_pos N)
  have upper : b*(k*n) ≤ C*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (le_max_right _ _)
  have lower : n ≤ C*n/a := by
    rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm n]
    exact Nat.mul_le_mul_right n (le_max_left _ _)
  have big : N ≤ C*n :=
    large.trans ((Nat.le_mul_of_pos_left (k*n) hb).trans upper)
  exact ⟨(Beaver.S_mono lower).trans (bound _ big).1, perfect_le_max _,
    (maxOrder_mono small).trans ((bound _ large).2.2.trans (Beaver.S_mono upper))⟩

end ShortGroups
