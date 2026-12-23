import ShortGroups.Control
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
A tableau for a bounded computation with a fixed one-step NAND circuit.
The construction is uniform in the circuit and the number of steps. It
counts addresses and tests, and interprets each test by three head registers.
The explicit packing below assigns one position to each addressed bit.
The runtime of indexing and the embedding in other block layouts are separate.
-/

noncomputable section

namespace ShortGroups.Tableau

open Verifier Control

variable {S : Type} {N T : ℕ}

/-- An input bit of gate number i is read from the previous row or
from a gate of smaller index within the same step. -/
structure Circuit (S : Type) (N : ℕ) where
  left : (i : Fin N) → S ⊕ Fin i.val
  right : (i : Fin N) → S ⊕ Fin i.val
  output : S → S ⊕ Fin N

def extend (i : Fin N) : S ⊕ Fin i.val → S ⊕ Fin N :=
  Sum.map id (Fin.castLE i.isLt.le)

namespace Circuit

variable (C : Circuit S N)

noncomputable def gate (r : S → Bool) (i : Fin N) : Bool :=
  let v : Fin i.val → Bool := fun j => gate r (Fin.castLE i.isLt.le j)
  !(Sum.elim r v (C.left i) && Sum.elim r v (C.right i))
termination_by i.val
decreasing_by exact j.isLt

def step (r : S → Bool) (s : S) : Bool :=
  Sum.elim r (C.gate r) (C.output s)

def GateLaw (r : S → Bool) (g : Fin N → Bool) : Prop :=
  ∀ i, g i = !(Sum.elim r g (extend i (C.left i)) &&
    Sum.elim r g (extend i (C.right i)))

theorem gate_law (r : S → Bool) : C.GateLaw r (C.gate r) := by
  intro i
  have hw (a : S ⊕ Fin i.val) : Sum.elim r (C.gate r) (extend i a) =
      Sum.elim r (fun j => C.gate r (Fin.castLE i.isLt.le j)) a := by
    cases a <;> rfl
  rw [hw, hw, gate]

theorem unique {r : S → Bool} {g : Fin N → Bool} (h : C.GateLaw r g) : g = C.gate r := by
  have eq (k : ℕ) : ∀ i : Fin N, i.val < k → g i = C.gate r i := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have hw (a : S ⊕ Fin i.val) : Sum.elim r g (extend i a) =
          Sum.elim r (C.gate r) (extend i a) := by
        cases a with
        | inl => rfl
        | inr j => exact ih (Fin.castLE i.isLt.le j) (lt_of_lt_of_le j.isLt (by omega))
      rw [h i, hw, hw, C.gate_law r i]
  exact funext fun i => eq N i i.isLt

end Circuit

/-- External inputs are separate from the guessed rows and gate values. -/
abbrev Guess (S : Type) (N T : ℕ) := (Fin (T + 1) × S) ⊕ (Fin T × Fin N)
abbrev Addr (S : Type) (N T : ℕ) := S ⊕ Guess S N T
abbrev Check (S : Type) (N T : ℕ) := S ⊕ (Fin T × Fin N) ⊕ (Fin T × S) ⊕ Unit

theorem guesses [Fintype S] : Fintype.card (Guess S N T) =
    (T + 1) * Fintype.card S + T * N := by
  simp [Guess]

theorem addresses [Fintype S] : Fintype.card (Addr S N T) =
    Fintype.card S + ((T + 1) * Fintype.card S + T * N) := by
  simp [Addr]

theorem checks [Fintype S] : Fintype.card (Check S N T) =
    Fintype.card S + T * N + T * Fintype.card S + 1 := by
  simp [Check, Nat.add_assoc]

theorem size [Fintype S] :
    Fintype.card (Addr S N T) ≤ (T + 2) * (Fintype.card S + N + 1) ∧
    Fintype.card (Check S N T) ≤ (T + 2) * (Fintype.card S + N + 1) := by
  rw [addresses, checks]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]
  omega


def seed (s : S) : Addr S N T := .inl s

def row (t : Fin (T + 1)) (s : S) : Addr S N T := .inr (.inl (t, s))

def wire (t : Fin T) (i : Fin N) : Addr S N T := .inr (.inr (t, i))

def source (t : Fin T) : S ⊕ Fin N → Addr S N T :=
  Sum.elim (row t.castSucc) (wire t)

def triple {A : Type} (x y z : A) (j : Fin 3) : A :=
  if j = 0 then x else if j = 1 then y else z

@[simp] theorem triple_zero {A : Type} (x y z : A) : triple x y z 0 = x := rfl
@[simp] theorem triple_one {A : Type} (x y z : A) : triple x y z 1 = y := rfl
@[simp] theorem triple_two {A : Type} (x y z : A) : triple x y z 2 = z := rfl

theorem read_source (v : Addr S N T → Bool) (t : Fin T) (a : S ⊕ Fin N) :
    v (source t a) = Sum.elim (v ∘ row t.castSucc) (v ∘ wire t) a := by
  cases a <;> rfl

/-- Each comparison uses two registers. The unused probes may read the
same wire again, since they act on different bits. -/
def test : Check S N T → Bits → Bool
  | .inl _, b => b 0 == b 1
  | .inr (.inl _), b => b 2 == !(b 0 && b 1)
  | .inr (.inr (.inl _)), b => b 0 == b 1
  | .inr (.inr (.inr _)), b => b 0

namespace Circuit

variable (C : Circuit S N) (final : S)

/-- The four families compare the first row with the input, check each
NAND gate, compare the next row with its sources and inspect the last bit. -/
def probes : Check S N T → Fin 3 → Addr S N T
  | .inl s => triple (row 0 s) (seed s) (seed s)
  | .inr (.inl (t, i)) => triple (source t (extend i (C.left i)))
      (source t (extend i (C.right i))) (wire t i)
  | .inr (.inr (.inl (t, s))) =>
      triple (row t.succ s) (source t (C.output s)) (row t.succ s)
  | .inr (.inr (.inr _)) => fun _ => row (Fin.last T) final

def Pass (v : Addr S N T → Bool) : Prop :=
  ∀ c, test c (fun j => v (C.probes final c j)) = true

structure Correct (v : Addr S N T → Bool) : Prop where
  start : (v ∘ row 0) = v ∘ seed
  gates : ∀ t : Fin T, C.GateLaw (v ∘ row t.castSucc) (v ∘ wire t)
  update : ∀ (t : Fin T) s, v (row t.succ s) =
    Sum.elim (v ∘ row t.castSucc) (v ∘ wire t) (C.output s)
  finish : v (row (Fin.last T) final) = true

theorem tests_iff (v : Addr S N T → Bool) : C.Pass final v ↔ C.Correct final v := by
  constructor
  · intro h
    constructor
    · funext s
      simpa [probes, test] using h (.inl s)
    · intro t i
      simpa [probes, test, read_source] using h (.inr (.inl (t, i)))
    · intro t s
      simpa [probes, test, read_source] using h (.inr (.inr (.inl (t, s))))
    · exact h (.inr (.inr (.inr ())))
  · rintro h (s | (⟨t, i⟩ | (⟨t, s⟩ | _)))
    · simpa [probes, test] using congrFun h.start s
    · simpa [probes, test, read_source] using h.gates t i
    · simpa [probes, test, read_source] using h.update t s
    · exact h.finish

end Circuit


namespace Circuit

variable (C : Circuit S N) (final : S)

theorem trace {v : Addr S N T → Bool} (h : C.Correct final v) (t : Fin (T + 1)) :
    v ∘ row t = C.step^[t.val] (v ∘ seed) := by
  induction t using Fin.induction with
  | zero => exact h.start
  | succ t ih =>
    change v ∘ row t.castSucc = C.step^[t.val] (v ∘ seed) at ih
    rw [Fin.val_succ, Function.iterate_succ_apply', ← ih]
    funext s
    rw [Function.comp_apply, h.update t s, C.unique (h.gates t)]
    rfl

def fill (T : ℕ) (input : S → Bool) : Addr S N T → Bool
  | .inl s => input s
  | .inr (.inl (t, s)) => C.step^[t.val] input s
  | .inr (.inr (t, i)) => C.gate (C.step^[t.val] input) i

theorem fill_passes {input : S → Bool} (h : C.step^[T] input final = true) :
    C.Pass final (C.fill T input) := by
  rw [C.tests_iff]
  constructor
  · rfl
  · exact fun t => C.gate_law (C.step^[t.val] input)
  · intro t s
    change C.step^[t.val + 1] input s = C.step (C.step^[t.val] input) s
    rw [Function.iterate_succ_apply']
  · exact h

theorem sound {input : S → Bool} {v : Addr S N T → Bool}
    (init : v ∘ seed = input) (h : C.Pass final v) : C.step^[T] input final = true := by
  have hc := (C.tests_iff final v).mp h
  have he := C.trace final hc (Fin.last T)
  rw [Fin.val_last, init] at he
  rw [← he]
  exact hc.finish

/-- All guessed rows and gate values are forced by the external input. -/
theorem fill_unique {input : S → Bool} {v : Addr S N T → Bool}
    (init : v ∘ seed = input) (h : C.Pass final v) : v = C.fill T input := by
  have hc := (C.tests_iff final v).mp h
  have rows (t : Fin (T + 1)) : v ∘ row t = C.step^[t.val] input := by
    rw [C.trace final hc, init]
  funext a
  rcases a with s | ⟨t, s⟩ | ⟨t, i⟩
  · exact congrFun init s
  · exact congrFun (rows t) s
  · have eq := C.unique (hc.gates t)
    rw [rows t.castSucc] at eq
    exact congrFun eq i

theorem check_iff (input : S → Bool) :
    (∃ v : Addr S N T → Bool, v ∘ seed = input ∧ C.Pass final v) ↔
      C.step^[T] input final = true :=
  ⟨fun ⟨_, init, pass⟩ => C.sound final init pass,
    fun h => ⟨C.fill T input, rfl, C.fill_passes final h⟩⟩

end Circuit


variable {A I : Type}

open scoped Classical in
noncomputable def successor : List I → I → Option I
  | [], _ => none
  | a :: xs, i => if i = a then xs.head? else successor xs i

theorem ordered {D : Type} {P : Plan D I} {w : List I} (h : w.Nodup)
    (e : ∀ i ∈ w, P.next i = successor w i) : Ordered P w := by
  induction w with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    apply Ordered.cons
    · simpa [successor] using e a (by simp)
    · apply ih h.2
      intro i hi
      have ne : i ≠ a := fun eq => h.1 (eq ▸ hi)
      simpa [successor, ne] using e i (by simp [hi])

/-- An elementary packing with one named bit per position, arbitrary
trailing padding and one final stop. -/
inductive Letter (A : Type)
  | bit (a : A) (b : Bool)
  | pad
  | stop
  deriving Fintype

namespace Letter

open scoped Classical in
def slot (a : A) : Letter A → Option Bool
  | .bit x b => if x = a then some b else none
  | _ => none

def first (a : A) : Letter A → Prop
  | .bit x _ => x = a
  | _ => False

open scoped Classical in
theorem read_many (v : A → Bool) (a : A) (u : List A) (h : u.Nodup) :
    ((u.map fun x => bit x (v x)).filterMap (slot a)) =
      if a ∈ u then [v a] else [] := by
  classical
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.nodup_cons] at h
    by_cases he : x = a
    · subst x
      simp [slot, ih h.2, h.1]
    · simp [slot, ih h.2, he, Ne.symm he]

theorem read_once (v : A → Bool) (a : A) (u : List A) (h : u.Nodup) (ha : a ∈ u)
    (k : ℕ) :
    ((u.map fun x => bit x (v x)) ++ List.replicate k pad ++ [stop]).filterMap (slot a) =
      [v a] := by
  have ep : (List.replicate k pad).filterMap (slot a) = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih, slot]
  simp [List.filterMap_append, read_many v a u h, ep, ha, slot]

end Letter


open scoped Classical

variable [Fintype S]

def schedule (S : Type) [Fintype S] (N T : ℕ) : List (Check S N T) :=
  Finset.univ.toList

def rest (N T : ℕ) (final : S) : List (Addr S N T) :=
  (Finset.univ.erase (seed final)).toList

theorem repeated (final : S) : seed final ∉ rest N T final := by
  simp [rest]

theorem covers (final : S) (a : Addr S N T) : a ∈ seed final :: rest N T final := by
  by_cases he : a = seed final
  · simp [he]
  · simp [rest, he]

theorem distinct (final : S) : (seed final :: rest N T final).Nodup :=
  List.nodup_cons.mpr ⟨repeated final, Finset.nodup_toList _⟩

namespace Circuit

variable (C : Circuit S N) (final : S)

def plan (T : ℕ) : Plan (Letter (Addr S N T)) (Check S N T) where
  mask c a j := (Letter.slot (C.probes final c j) a).getD false
  test := test
  next := successor (schedule S N T)
  first := Letter.first (seed final)
  last := (· = .stop)

theorem scheduled : Ordered (C.plan final T) (schedule S N T) :=
  ordered (Finset.nodup_toList _) fun _ _ => rfl

theorem covers_schedule (i : Check S N T) : i ∈ schedule S N T := by
  simp [schedule]

def wiring (T : ℕ) : (C.plan final T).Wiring (Addr S N T) where
  address := C.probes final
  slot := Letter.slot
  mask_eq _ _ _ := rfl
  stop u a h := by
    change a = .stop at h
    subst a
    rfl

def region (k : ℕ) (v : Addr S N T → Bool) : (C.plan final T).Region where
  first := .bit (seed final) (v (seed final))
  more := ((rest N T final).map fun a => .bit a (v a)) ++ List.replicate k .pad
  last := .stop
  start := rfl
  finish := rfl

variable (k : ℕ) (v : Addr S N T → Bool)

theorem written : (C.wiring final T).Stores (C.region final k v) v := by
  intro i j
  exact Letter.read_once v (C.probes final i j) _ (distinct final) (covers final _) k

theorem length :
    (C.region final k v).body.length + 1 = Fintype.card (Addr S N T) + k + 1 := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty (Addr S N T) from ⟨seed final⟩)
  rw [addresses] at hn
  simp [Plan.Region.body, region, rest, Finset.card_erase_of_mem]
  omega

end Circuit


namespace Circuit

variable (C : Circuit S N) (final : S) (k : ℕ) (v : Addr S N T → Bool)

theorem endpoints : (C.region final k v).Distinct := by
  constructor
  · intro p a s eq hf
    cases p with
    | nil => rfl
    | cons b p =>
      have hm : a ∈ (C.region final k v).more ++ [(C.region final k v).last] := by
        rw [List.cons_append, Plan.Region.body, List.cons_append, List.cons.injEq] at eq
        rw [← eq.2]
        simp
      simp only [region, List.mem_append, List.mem_map, List.mem_replicate,
        List.mem_singleton] at hm
      rcases hm with ((⟨x, hx, rfl⟩ | ⟨_, rfl⟩) | rfl)
      · change x = seed final at hf
        exact (repeated final (hf ▸ hx)).elim
      · exact hf.elim
      · exact hf.elim
  · intro p a s eq hl
    have he := congrArg List.dropLast eq
    rw [List.dropLast_append_cons, List.dropLast_append_cons, List.dropLast_singleton,
      List.append_nil] at he
    cases s with
    | nil => simpa using he
    | cons b s =>
      change a = .stop at hl
      subst a
      have hm : Letter.stop ∈ (C.region final k v).body := by
        rw [← he, List.dropLast_cons₂]
        simp
      simp [Plan.Region.body, region, List.mem_replicate] at hm

def Accepts (k : ℕ) (v : Addr S N T → Bool) : Prop :=
  let R := C.region final k v
  (C.plan final T).Path (R.entry (schedule S N T)) (R.atEnd (.joint none) blank)

theorem accepts_iff : C.Accepts final k v ↔ C.Pass final v :=
  (C.wiring final T).accepts _ (C.endpoints final k v) (C.scheduled final)
    covers_schedule (C.written final k v)

theorem safe : (C.plan final T).table.Survives
    ((C.region final k v).entry (schedule S N T)) :=
  (C.region final k v).survives (C.endpoints final k v) (C.scheduled final) covers_schedule

theorem physical_iff (input : S → Bool) :
    (∃ v : Addr S N T → Bool, v ∘ seed = input ∧ C.Accepts final k v) ↔
      C.step^[T] input final = true := by
  simp only [C.accepts_iff, C.check_iff]

/-- At every admissible length we obtain a finite alphabet and explicit
local moves, with exactly the desired acceptance test. -/
theorem packed_iff (input : S → Bool) (L : ℕ)
    (room : Fintype.card (Addr S N T) + 1 ≤ L) :
    (∃ (k : ℕ) (v : Addr S N T → Bool), (C.region final k v).body.length + 1 = L ∧
        v ∘ seed = input ∧ C.Accepts final k v) ↔ C.step^[T] input final = true := by
  constructor
  · rintro ⟨k, v, _, init, pass⟩
    exact (C.physical_iff final k input).mp ⟨v, init, pass⟩
  · intro h
    let k := L - (Fintype.card (Addr S N T) + 1)
    obtain ⟨v, init, pass⟩ := (C.physical_iff final k input).mpr h
    refine ⟨k, v, ?_, init, pass⟩
    rw [C.length]
    unfold k
    omega

end Circuit

end ShortGroups.Tableau
