import ShortGroups.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log

/-!
A prefix-free encoding of the actual syntax from Bounds. All counts
are in unary, but their total is linear. Only the name of each signed
occurrence requires a binary field. The initial parameter gives the
width and bounds all the finite sets needed to decode by enumeration.
-/

namespace ShortGroups.Coding

variable {A : Type} {n m : ℕ}

def Separates (f : A → List Bool) : Prop :=
  ∀ {a b : A} {u v : List Bool}, f a ++ u = f b ++ v → a = b ∧ u = v

def unary (n : ℕ) := List.replicate n true ++ [false]

theorem unary_separates : Separates unary := by
  intro a b u v
  induction a generalizing b with
  | zero => cases b <;> simp [unary,List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [unary,List.replicate_succ]
    | succ b =>
      change true :: (unary a ++ u) = true :: (unary b ++ v) → _
      intro h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

private theorem fixed {f : A → List Bool} (hf : Separates f)
    {a b : List A} {u v : List Bool} (len : a.length = b.length)
    (e : a.flatMap f ++ u = b.flatMap f ++ v) : a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a t ih =>
    cases b with
    | nil => simp at len
    | cons b s =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,h⟩ := hf e
      obtain ⟨rfl,rfl⟩ := ih (by simpa using len) h
      exact ⟨rfl,rfl⟩

def sequence (f : A → List Bool) (a : List A) :=
  unary a.length ++ a.flatMap f

theorem sequence_separates {f : A → List Bool} (hf : Separates f) :
    Separates (sequence f) := by
  intro a b u v e
  rw [sequence,sequence,List.append_assoc,List.append_assoc] at e
  obtain ⟨len,eq⟩ := unary_separates e
  exact fixed hf len eq

def letter (n : ℕ) (x : Fin m × Bool) :=
  x.2 :: List.ofFn (fun j : Fin (Nat.log 2 n + 1) => x.1.val.testBit j.val)

theorem letter_separates (hm : m ≤ n) : Separates (letter (m := m) n) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ l r e
  have eq := List.append_inj_left e (by simp [letter])
  refine ⟨?_,List.append_inj_right e (by simp [letter])⟩
  have s := List.cons.inj eq
  refine Prod.ext (Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)) s.1
  by_cases hi : i < Nat.log 2 n + 1
  · exact congrFun (List.ofFn_injective s.2) ⟨i,hi⟩
  · have h : n < 2 ^ i := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (by omega : a.val < 2 ^ i),Nat.div_eq_of_lt (by omega : b.val < 2 ^ i)]

def rows (p : SyntaxAt n) :=
  List.ofFn fun i => List.ofFn (p.2.2.2 i)

def encode (p : SyntaxAt n) :=
  unary n ++ (unary p.1.val ++ sequence (sequence (letter n)) (rows p))

def pack (p : Σ n, SyntaxAt n) := encode p.2

private theorem rows_injective (d : Fin (n+1)) :
    Function.Injective (β := List (List (Fin d.val × Bool))) (fun y => rows (n := n) ⟨d,y⟩) := by
  rintro ⟨r,l,x⟩ ⟨s,m,y⟩ h
  have hrs : r = s := Fin.ext (by simpa [rows] using congrArg List.length h)
  subst s
  have eq := List.ofFn_injective h
  have hl : l = m := funext fun i => Fin.ext
    (by simpa using congrArg List.length (congrFun eq i))
  subst m
  have hx : x = y := funext fun i => List.ofFn_injective (congrFun eq i)
  subst y
  rfl

theorem prefix_free : Separates pack := by
  rintro ⟨n,d,p⟩ ⟨m,e,q⟩ u v h
  simp only [pack,encode,List.append_assoc] at h
  obtain ⟨rfl,h⟩ := unary_separates h
  obtain ⟨de,h⟩ := unary_separates h
  obtain rfl : d = e := Fin.ext de
  have dl : d.val ≤ n := Nat.le_of_lt_succ d.isLt
  obtain ⟨eq,rfl⟩ := sequence_separates (sequence_separates (letter_separates dl)) h
  obtain rfl := rows_injective d eq
  exact ⟨rfl,rfl⟩

theorem injective : Function.Injective pack := by
  intro p q eq
  exact (prefix_free (a := p) (b := q) (u := []) (v := []) (by rw [eq])).1

private theorem sequence_length (f : A → List Bool) (x : Fin m → A) :
    (sequence f (List.ofFn x)).length = m + 1 + ∑ i, (f (x i)).length := by
  rw [sequence,unary,List.length_append,List.length_append,List.length_replicate,
    List.length_ofFn,List.length_singleton,List.flatMap_def,List.length_flatten,
    List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  rfl

private theorem relator_length (x : Fin m → Fin n × Bool) (b : ℕ) :
    (sequence (letter b) (List.ofFn x)).length = 1 + m * (Nat.log 2 b + 3) := by
  rw [sequence_length]
  simp [letter,Nat.mul_add]
  omega

theorem length (p : SyntaxAt n) :
    (encode p).length = n + p.1.val + 2*p.2.1.val + 3 + cost p * (Nat.log 2 n + 3) := by
  unfold encode rows
  rw [List.length_append,List.length_append,sequence_length]
  simp only [unary,List.length_append,List.length_replicate,List.length_singleton,
    relator_length, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,← Finset.sum_mul,cost]
  omega

theorem length_bound (hn : 2 ≤ n) {p : SyntaxAt n} (hp : cost p ≤ n) :
    (encode p).length ≤ 12 * n * Nat.log 2 n := by
  have h := Nat.mul_le_mul_right (Nat.log 2 n + 3) hp
  have hlo : n ≤ n * Nat.log 2 n :=
    Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) hn)
  rw [length,Nat.mul_assoc]
  rw [Nat.mul_add n] at h
  omega

end ShortGroups.Coding
