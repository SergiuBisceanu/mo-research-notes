import ShortGroups.Interpreter
import ShortGroups.Program

/-!
Two costs of specialization. First, the numerical evaluator can run a
partially applied program at the very same cutoff as the original program
on paired arguments. Second, on a one-tape machine the duplicated program
field can be supplied by a change of alphabet. This costs no extra tape
cells and at most one extra step. These statements have different resource
measures. The numerical cutoff is not a one-tape running time.
-/

namespace ShortGroups.Diagonal

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

def specialize (b v : Code) := curry b (encode v)

theorem specialize_pr : Primrec₂ specialize :=
  primrec₂_curry.comp Primrec.fst (Primrec.encode.comp Primrec.snd)

private theorem constant {k x n : ℕ} (hx : x ≤ k) (hn : n ≤ k) :
    evaln (k+1) (Code.const n) x = some n := by
  induction n with
  | zero => simp [Code.const,evaln,guard,hx]
  | succ n ih =>
    rw [Code.const,evaln.eq_7]
    simp [ih (by omega),evaln.eq_3,guard,hx,show n ≤ k by omega]

/-- Partial application in this model does not increase the cutoff.
The paired input itself already pays for the constant and the argument. -/
theorem curry_at (b : Code) (v x k : ℕ) :
    evaln k (curry b v) x = evaln k b (Nat.pair v x) := by
  cases k with
  | zero => simp [evaln]
  | succ k =>
    rw [curry,evaln.eq_7]
    by_cases hx : x ≤ k
    · have he : evaln (k+1) Code.id x = some x := by
        simp [Code.id,evaln,guard,hx]
      rw [evaln.eq_6]
      cases h : evaln (k+1) (Code.const v) x with
      | none =>
        have large : k < Nat.pair v x := by
          by_contra! hle
          rw [constant hx ((Nat.left_le_pair v x).trans hle)] at h
          contradiction
        have empty : evaln (k+1) b (Nat.pair v x) = none := by
          cases e : evaln (k+1) b (Nat.pair v x) with
          | none => rfl
          | some y => have := evaln_bound (x := y) e; omega
        simp [guard,hx,h,he,empty,Seq.seq]
      | some y =>
        have eq := evaln_sound (x := y) h
        rw [eval_const,Part.mem_some_iff] at eq
        subst y
        simp [guard,hx,h,he]
    · have empty : evaln (k+1) b (Nat.pair v x) = none := by
        cases e : evaln (k+1) b (Nat.pair v x) with
        | none => rfl
        | some y =>
          have := (Nat.right_le_pair v x).trans_lt (evaln_bound (x := y) e)
          omega
      simp [guard,hx,empty]

def diagonal (v : Code) := specialize v v

/-- There is one primitive recursive transformation of decision
programs. If c expects (literal program, input), then the new program
supplies its own literal prefix as the first argument of c. -/
theorem uniform :
    ∃ build : Code → Code, Primrec build ∧ Primrec (diagonal ∘ build) ∧
      ∀ (c : Code) (x : ℕ), (diagonal (build c)).eval x =
        c.eval (Nat.pair (encode (Interpreter.tag (diagonal (build c)))) x) := by
  let parameter := fun n => Interpreter.tag (diagonal (ofNat Code n))
  have hp : Primrec parameter :=
    Search.Raw.unary_pr.comp (Primrec.encode.comp
      (specialize_pr.comp (Primrec.ofNat Code) (Primrec.ofNat Code)))
  let prepare (n : ℕ) := Nat.pair (encode (parameter n.unpair.1)) n.unpair.2
  have h : Primrec prepare := Primrec₂.natPair.comp
    (Primrec.encode.comp (hp.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec.snd.comp Primrec.unpair)
  obtain ⟨u,hu⟩ := exists_code.mp (Partrec.nat_iff.mp h.to_comp.partrec)
  let build (c : Code) := c.comp u
  have hb : Primrec build := primrec₂_comp.comp .id (Primrec.const u)
  refine ⟨build,hb,specialize_pr.comp hb hb,fun c x => ?_⟩
  change (curry (build c) (encode (build c))).eval x = _
  rw [eval_curry]
  change (u.eval (Nat.pair (encode (build c)) x)).bind c.eval = _
  rw [hu]
  change (Part.some (prepare (Nat.pair (encode (build c)) x))).bind c.eval = _
  simp [prepare,parameter]

/-- The parameter passed to the decision program is its own literal
prefix in the binary interpreter. The decision program may diverge. -/
theorem fixed {D : List Bool → List Bool →. ℕ} (hD : Partrec₂ D) :
    ∃ b : Code, ∀ xs : List Bool,
      (diagonal b).eval (encode xs) = D (Interpreter.tag (diagonal b)) xs ∧
      ∀ k, evaln k (diagonal b) (encode xs) =
        evaln k b (Nat.pair (encode b) (encode xs)) := by
  let input := fun n => (decode (α := List Bool) n).getD []
  have hi : Primrec input := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have h : Partrec (fun n : ℕ => D (input n.unpair.1) (input n.unpair.2)) :=
    hD.comp (hi.comp (Primrec.fst.comp Primrec.unpair)).to_comp
      (hi.comp (Primrec.snd.comp Primrec.unpair)).to_comp
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp h)
  obtain ⟨build,_,_,spec⟩ := uniform
  refine ⟨build c,fun xs => ⟨?_,fun k => curry_at _ _ _ k⟩⟩
  rw [spec,hc]
  simp [input]

theorem literal {D : List Bool → List Bool →. ℕ} (hD : Partrec₂ D) :
    ∃ a : List Bool, ∀ xs : List Bool,
      (∃ t, Interpreter.U (a ++ xs) = some t) ↔ (D a xs).Dom := by
  obtain ⟨b,h⟩ := fixed hD
  refine ⟨Interpreter.tag (diagonal b),fun xs => ?_⟩
  rw [Interpreter.halts,Interpreter.program_tag,Interpreter.data_tag,(h xs).1]

end ShortGroups.Diagonal

namespace ShortGroups.Line.Diagonal

/-!
The one-tape version has a fixed interpreter K. Its program and data
prefixes occupy two tracks padded on the right, followed by a delimiter
and the actual query. A blank bit field is distinct from a zero bit.
A physical prefix symbol (x,y) is read as (x,(y,y)). On the first write
to a cell the ordinary interpreter symbol replaces the physical symbol.
-/

abbrev Field := Option Bool × Option Bool
abbrev Logical (Γ : Type) := Option Γ ⊕ (Option Bool × Option Field)
abbrev Physical (Γ : Type) := Field ⊕ Logical Γ

variable {Γ Q : Type}

def duplicate (b : Bool) : Field := (some b,some b)

def read : Physical Γ → Logical Γ
  | .inl (x,y) => .inr (x,y.map duplicate)
  | .inr a => a

def aligned {α β : Type} (b : List α) (v : List β) :=
  List.ofFn fun i : Fin (max b.length v.length) => (b[i.val]?,v[i.val]?)

theorem diagonal_eq (v : List Bool) : aligned v v = v.map duplicate := by
  apply List.ext_getElem
  · simp [aligned]
  intro i hi hj
  simp only [aligned,List.getElem_ofFn,List.getElem_map]
  have lt : i < v.length := by simpa using hj
  simp [lt,duplicate]

def raw (c : List Field) : List (Physical Γ) := c.map Sum.inl

def header (b : List Bool) (c : List Field) : List (Logical Γ) :=
  (aligned b c).map Sum.inr

def suffix (q : List Γ) : List (Logical Γ) :=
  .inl none :: q.map (fun x => .inl (some x))

def tail (q : List Γ) : List (Physical Γ) := (suffix q).map Sum.inr

theorem decoded (b v : List Bool) (q : List Γ) :
    (raw (aligned b v) ++ tail q).map read = header b (aligned v v) ++ suffix q := by
  rw [List.map_append]
  congr 1
  · rw [diagonal_eq]
    apply List.ext_getElem
    · simp [raw,header,aligned]
    intro i hi hj
    simp only [raw,header,aligned,List.getElem_map,List.getElem_ofFn,read,List.getElem?_map]
  · simp [tail,List.map_map,Function.comp_def,read]

/-- Same states as K. The new alphabet is independent of the program.
Every control step reads through the fixed finite map above. -/
def machine (K : Machine (Logical Γ) Q) : Machine (Physical Γ) Q where
  blank := .inr K.blank
  start := K.start
  accept := K.accept
  finish := .inr K.finish
  transition q a :=
    let d := K.transition q (read a)
    (.inr d.1,d.2)
  freeze := by simp [read,K.freeze]

def project (s : Config (Physical Γ) Q) : Config (Logical Γ) Q :=
  ⟨read ∘ s.tape,s.head,s.state⟩

variable (K : Machine (Logical Γ) Q)

theorem projected_step (s : Config (Physical Γ) Q) :
    project ((machine K).next s) = K.next (project s) := by
  simp only [project,Machine.next,machine,Function.comp_apply,Config.mk.injEq]
  refine ⟨funext (fun i => ?_),trivial,trivial⟩
  simp only [Function.comp_apply]
  split <;> rfl

theorem loaded (u : List (Physical Γ)) :
    read ∘ (machine K).load u = K.load (u.map read) := by
  funext i
  simp only [Function.comp_apply,Machine.load,List.getElem?_map]
  split
  · rfl
  · cases u[i.toNat]? <;> rfl

theorem projected (u : List (Physical Γ)) (t : ℕ) :
    project ((machine K).run ((machine K).load u) t) = K.run (K.load (u.map read)) t := by
  induction t with
  | zero =>
    change Config.mk (read ∘ (machine K).load u) 0 K.start = Config.mk _ 0 K.start
    rw [loaded]
  | succ t ih => rw [Machine.run_succ,Machine.run_succ,projected_step,ih]

theorem forward (u : List (Physical Γ)) {t : ℕ}
    (h : (machine K).Accepts ((machine K).load u) t) :
    K.Accepts (K.load (u.map read)) t := by
  obtain ⟨j,hj,e⟩ := h
  refine ⟨j,hj,?_⟩
  rw [← projected]
  exact congrArg (fun c : Cell (Physical Γ) Q => (read c.1,c.2)) e

private theorem finish (s : Config (Physical Γ) Q) (h : (project s).cell 0 = K.accepting) :
    ((machine K).next s).cell 0 = (machine K).accepting := by
  obtain ⟨w,i,q⟩ := s
  by_cases hi : 0 = i
  · subst i
    simp [project,Config.cell,Machine.accepting] at h
    obtain ⟨e,rfl⟩ := h
    simp [Machine.next,machine,Config.cell,Machine.accepting,e,K.freeze,Move.shift]
  · simp [project,Config.cell,Machine.accepting,hi] at h

/-- If the final cell has never been written, the frozen accepting
transition writes it in the ordinary alphabet on the next step. -/
theorem backward (u : List (Physical Γ)) {t : ℕ}
    (h : K.Accepts (K.load (u.map read)) t) :
    (machine K).Accepts ((machine K).load u) (t+1) := by
  rw [Machine.accepts_last,Machine.run_succ]
  apply finish
  rw [projected]
  exact (K.accepts_last _ _).mp h

/-- A fixed alphabet projection is enough to allow arbitrary strings as
template parameters. On binary program strings it is a left inverse. -/
def digit : Physical Γ → Bool
  | .inl (x,_) => x.getD false
  | .inr _ => false

def literal (b : List Bool) : List (Physical Γ) := raw (b.map duplicate)

def pair (b v : List (Physical Γ)) := raw (Γ := Γ) (aligned (b.map digit) (v.map digit))

theorem recover (b : List Bool) : (literal (Γ := Γ) b).map digit = b := by
  simp [literal,raw,List.map_map,Function.comp_def,digit,duplicate]

theorem same (b : List Bool) :
    pair (literal (Γ := Γ) b) (literal b) = literal b := by
  rw [pair,recover,diagonal_eq]
  rfl

variable {X : ℕ → Type} (query : (h : ℕ) → X h → List Γ)
  (D : List (Physical Γ) → (h : ℕ) → X h → Prop)

/-- The only programming assumption. Program b handles arbitrary code
parameters on the ordinary interpreter. Both independent bit fields of
the parameter are available to b. Its polynomial may depend on the fixed
parameter but must hold for all queries. -/
def Ordinary (b : List Bool) : Prop :=
  ∀ c : List Field, ∃ a d : ℕ, ∀ h (x : X h),
    let u := header b c ++ suffix (query h x)
    u.length ≤ a * (h+1)^d ∧
    ∀ t ≥ a * (h+1)^d, K.Accepts (K.load u) t ↔ D (raw c) h x

variable {K query D}

theorem template {b : List Bool} (decides : Ordinary K query D b) :
    (machine K).Template (fun h x => tail (query h x)) pair D (literal b) := by
  intro v
  obtain ⟨a,d,time⟩ := decides (aligned (v.map digit) (v.map digit))
  refine ⟨a+1,d,fun h x => ?_⟩
  let u := pair (literal b) v ++ tail (query h x)
  have he : u.map read = header b (aligned (v.map digit) (v.map digit)) ++ suffix (query h x) := by
    unfold u
    rw [pair,recover,decoded]
  obtain ⟨len,run⟩ := time h x
  have large : a * (h+1)^d + 1 ≤ (a+1)*(h+1)^d := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  refine ⟨?_,fun t ht => ⟨fun e => ?_,fun e => ?_⟩⟩
  · have eq := congrArg List.length he
    rw [List.length_map] at eq
    exact eq.le.trans (len.trans (by omega))
  · have ok := forward K u e
    rw [he] at ok
    exact (run t (by omega)).mp ok
  · have ok : K.Accepts (K.load (u.map read)) (t-1) := by
      rw [he]
      exact (run _ (by omega)).mpr e
    have result := backward K u ok
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at result
    exact result

/-- The diagonal input contains b itself. No additional program has to
obtain, copy or interpret a description of its own transition table. -/
theorem self {b : List Bool} (decides : Ordinary K query D b) :
    ∃ a d : ℕ, ∀ h (x : X h),
      let u := literal b ++ tail (query h x)
      u.length ≤ a * (h+1)^d ∧ ∀ t ≥ a * (h+1)^d,
        (machine K).Accepts ((machine K).load u) t ↔ D (literal b) h x := by
  have e := template decides (literal b)
  rw [same] at e
  exact e

open Room Tableau

variable [Fintype Γ] [Fintype Q]

/-- At every large enough width the packed verifier checks the decision
with this same literal prefix, including all of its own program bits. -/
theorem checked {b : List Bool} (decides : Ordinary K query D b) :
    ∃ H, 4 ≤ H ∧ ∀ h ≥ H,
      let T := rows h - 1
      ∃ (N : ℕ) (C : Circuit (Wire (Physical Γ) Q T) N),
        Fintype.card (Addr (Wire (Physical Γ) Q T) N T) < 2^h-1 ∧
        Fintype.card (Check (Wire (Physical Γ) Q T) N T) < 2^h-1 ∧
        ∀ x : X (2*h),
          let u := literal b ++ tail (query (2*h) x)
          4 * u.length < rows h ∧
          ((∃ (k : ℕ) (v : Addr (Wire (Physical Γ) Q T) N T → Bool),
            (C.region ((machine K).final T) k v).body.length + 1 = 2^h+1 ∧
            v ∘ seed = bits ((machine K).startRow ((machine K).load u) T) ∧
            C.Accepts ((machine K).final T) k v) ↔
          D (literal b) (2*h) x) := by
  obtain ⟨a,d,time⟩ := self decides
  obtain ⟨i,lim⟩ := time_room (4*a) d
  obtain ⟨j,hj,ready⟩ := (machine K).at_widths
  refine ⟨max i j,by omega,fun h hh => ?_⟩
  obtain ⟨N,C,ha,hc,proof⟩ := ready h (by omega)
  refine ⟨N,C,ha,hc,fun x => ?_⟩
  obtain ⟨len,run⟩ := time (2*h) x
  have ht := lim h (by omega)
  rw [Nat.mul_assoc] at ht
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 4 len) ht,
    (proof _ (by omega)).trans (run _ (by omega))⟩

end ShortGroups.Line.Diagonal
