import ShortGroups.Storage

/-!
The variable-width input to the arithmetic verifier is a single
little-endian integer. Sign presence and sign value occupy separate
intervals. Missing blocks, and the unused side of a zero query, never
affect the meaning of the normalized query.
-/
namespace ShortGroups.Raw.Standard

open Arithmetic Label.Encoding Transfer Block
noncomputable section

variable {g : ℕ}

theorem Query.accepts_norm (q : Query g) (U : Table (Cell g)) :
    q.norm.accepts U ↔ q.accepts U := by
  cases q with
  | mk m a signs slots =>
    cases m <;> cases a <;> rfl

namespace Wiring

structure Decode {X : Type} (E : Env X) {g : X → ℕ} (r : ∀ x, Record (g x)) : Prop where
  j : E.Num fun x => (r x).j
  w : E.Word fun x => (r x).w
  slots : ∀ b s, E.Word fun x => (r x).q.norm.slots b s
  isSome : ∀ b, E.Word fun x (i : Fin (g x)) => ((r x).q.norm.signs b i).isSome
  getD : ∀ b, E.Word fun x (i : Fin (g x)) => ((r x).q.norm.signs b i).getD false
  mode : E.Bit fun x => (r x).q.norm.mode
  arity : E.Bit fun x => (r x).q.norm.arity

namespace Record

variable (r : Record g)

private theorem j_bit (i : Fin g) :
    r.bit (414*g + i.val) = r.j.testBit i.val := by
  unfold bit source
  repeat rw [dif_neg (by omega)]
  rw [if_neg (by omega),if_pos (by omega)]
  simp [eval,Nat.testBit_eq_decide_div_mod_eq]

private theorem w_bit (i : Fin (10*g)) :
    r.bit (404*g + i.val) = r.w i := by
  unfold bit source
  repeat rw [dif_neg (by omega)]
  rw [if_pos (by omega)]
  simp [eval,Env.readBit,i.isLt]

private theorem mode_bit (hg : 16 ≤ g) : r.bit (415*g) = r.q.norm.mode := by
  unfold bit source
  repeat rw [dif_neg (by omega)]
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl]
  rfl

private theorem arity_bit (hg : 16 ≤ g) : r.bit (415*g+1) = r.q.norm.arity := by
  unfold bit source
  repeat rw [dif_neg (by omega)]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  rfl


private theorem some_bit (b : Bool) (i : Fin g) :
    r.bit ((if b then 2 else 0)*g + i.val) = (r.q.norm.signs b i).isSome := by
  cases b
  · rw [if_neg Bool.false_ne_true,Nat.zero_mul,Nat.zero_add,bit,source,dif_pos i.isLt]
    rfl
  · rw [if_pos rfl,bit,source,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    simp [eval]

private theorem value_bit (b : Bool) (i : Fin g) :
    r.bit ((if b then 3 else 1)*g + i.val) = (r.q.norm.signs b i).getD false := by
  cases b
  · rw [if_neg Bool.false_ne_true,Nat.one_mul,bit,source,dif_neg (by omega),dif_pos (by omega)]
    simp [eval]
  · rw [if_pos rfl,bit,source,dif_neg (by omega),dif_neg (by omega),
      dif_neg (by omega),dif_pos (by omega)]
    simp [eval]

def slotOffset (b s : Bool) : ℕ :=
  if b then (if s then 304 else 204) else (if s then 104 else 4)

private theorem slot_bit (b s : Bool) (i : Fin (100*g)) :
    r.bit (slotOffset b s * g + i.val) = r.q.norm.slots b s i := by
  cases b <;> cases s <;> simp only [slotOffset, Bool.false_eq_true,if_false,if_true] <;>
    rw [bit,source] <;> (repeat rw [dif_neg (by omega)]) <;>
    rw [dif_pos (by omega)] <;> simp [eval]

end Record

private theorem from_binary (j g : ℕ) (hj : j < 2^g) :
    Codec.value (fun i : Fin g => j.testBit i.val) = j := by
  induction g generalizing j with
  | zero =>
    have e : j = 0 := by simpa using hj
    exact e.symm
  | succ g ih =>
    rw [Codec.next_value]
    change Nat.bit (j.testBit 0)
      (Codec.value (fun i : Fin g => j.testBit (i.val+1))) = j
    simp only [Nat.testBit_succ,Nat.testBit_zero,Nat.bit_val]
    rw [ih _ (by rw [pow_succ] at hj; omega)]
    by_cases h : j % 2 = 1 <;> simp [h] <;> omega


variable {X : Type} {E : Env X} {g : X → ℕ} {r : ∀ x, Record (g x)}
  (packed : E.Word fun x => (r x).packed) (size : E.Num g)
  (cap : ∀ x, 10000*g x ≤ E.cap x)

include packed size cap

private theorem field (off : ℕ) {n : X → ℕ} (width : E.Num n) {t : ∀ x, Vec (n x)}
    (fit : ∀ x, off*g x + n x ≤ 10000*g x)
    (match_bit : ∀ x (i : Fin (n x)), (r x).bit (off*g x + i.val) = t x i) :
    E.Word t := by
  have slice := packed.cut ((E.const off).mul size) width fit cap
  refine Env.Num.congr slice fun x => congrArg Codec.value ?_
  funext i
  have bound : off*g x + i.val < 10000*g x := by have := fit x; omega
  dsimp only [Env.slice]
  rw [Env.readBit,dif_pos bound]
  exact match_bit x i

private theorem flag (a : ℕ) {t : X → Bool} (fit : ∀ x, 415*g x + a < 10000*g x)
    (match_bit : ∀ x, (r x).bit (415*g x + a) = t x) : E.Bit t := by
  have bit := packed.atBit (((E.const 415).mul size).add (E.const a)) ((E.const 10000).mul size) cap
  refine bit.congr fun x => ?_
  rw [Env.readBit,dif_pos (fit x)]
  exact match_bit x

theorem decode (wide : ∀ x, 16 ≤ g x) (fits : ∀ x, (r x).j < 2 ^ g x) : Decode E r where
  j := by
    have js := field packed size cap 414 size (t := fun x i => (r x).j.testBit i.val)
      (fun x => by omega) (fun x => (r x).j_bit)
    exact Env.Num.congr js fun x => from_binary _ _ (fits x)
  w := field packed size cap 404 ((E.const 10).mul size) (fun x => by omega) (fun x => (r x).w_bit)
  slots b s := field packed size cap (Record.slotOffset b s) ((E.const 100).mul size)
    (fun x => by cases b <;> cases s <;> simp only [Record.slotOffset, Bool.false_eq_true,
      if_false,if_true] <;> omega) (fun x => (r x).slot_bit b s)
  isSome b := field packed size cap (if b then 2 else 0) size
    (fun x => by split <;> omega) (fun x => (r x).some_bit b)
  getD b := field packed size cap (if b then 3 else 1) size
    (fun x => by split <;> omega) (fun x => (r x).value_bit b)
  mode := flag packed size cap 0 (fun x => by have := wide x; omega)
    (fun x => (r x).mode_bit (wide x))
  arity := flag packed size cap 1 (fun x => by have := wide x; omega)
    (fun x => (r x).arity_bit (wide x))

end Wiring
end
end ShortGroups.Raw.Standard
