import ShortGroups.Label
import Mathlib.Data.Nat.Bits

/-!
A fixed-field encoding of the mutable part of a symbol. It uses 2h+18
bits before zero padding. Decoding splits at fixed offsets and re-encodes
the result to reject impossible tags, noncanonical fields and stray bits.
There is no enumeration over the alphabet.
-/

namespace ShortGroups.Label

open Control

namespace Encoding

abbrev Vec (n : ℕ) := Fin n → Bool

structure Codec (A : Type) (n : ℕ) where
  put : A → Vec n
  get : Vec n → A
  recover : Function.LeftInverse get put

namespace Codec

variable {A B : Type} {m n : ℕ}

def via (c : Codec A n) (f : B → A) (g : A → B) (h : Function.LeftInverse g f) :
    Codec B n where
  put b := c.put (f b)
  get v := g (c.get v)
  recover b := by dsimp only; rw [c.recover,h]

def pair (c : Codec A m) (d : Codec B n) : Codec (A × B) (m+n) where
  put a := Fin.append (c.put a.1) (d.put a.2)
  get v := (c.get (fun i => v (Fin.castAdd n i)),d.get (fun i => v (Fin.natAdd m i)))
  recover a := by simp only [Fin.append_left,Fin.append_right,c.recover _,d.recover _]

def pad (c : Codec A m) (le : m ≤ n) : Codec A n where
  put a i := if h : i.val < m then c.put a ⟨i.val,h⟩ else false
  get v := c.get (fun i => v (Fin.castLE le i))
  recover a := by simp only [Fin.coe_castLE,Fin.isLt,dif_pos,c.recover _]

def single : Codec Bool 1 where
  put b _ := b
  get a := a 0
  recover _ := rfl

def vector (n : ℕ) : Codec (Vec n) n := ⟨id,id,fun _ => rfl⟩

def binary (n : ℕ) : ℕ → Vec n :=
  Nat.rec (motive := fun m => ℕ → Vec m) (fun _ => Fin.elim0)
    (fun _ recBits k => Fin.cons k.bodd (recBits k.div2)) n

def value {n : ℕ} : Vec n → ℕ :=
  Nat.rec (motive := fun m => Vec m → ℕ) (fun _ => 0)
    (fun _ recValue b => Nat.bit (b 0) (recValue (Fin.tail b))) n

theorem next_binary (n k : ℕ) :
    binary (n+1) k = Fin.cons k.bodd (binary n k.div2) := rfl

theorem next_value {n : ℕ} (b : Vec (n+1)) :
    value b = Nat.bit (b 0) (value (Fin.tail b)) := rfl

theorem value_binary (n k : ℕ) (bound : k < 2^n) :
    value (binary n k) = k := by
  induction n generalizing k with
  | zero => rw [pow_zero] at bound; change 0 = k; omega
  | succ n ih =>
    rw [pow_succ] at bound
    rw [next_binary,next_value,Fin.cons_zero,Fin.tail_cons,ih _ (by rw [Nat.div2_val]; omega),
      Nat.bit_bodd_div2]

def number (m n : ℕ) (pos : 0 < m) (le : m ≤ 2^n) : Codec (Fin m) n where
  put i := binary n i.val
  get v := if h : value v < m then ⟨value v,h⟩ else ⟨0,pos⟩
  recover i := by
    have e := value_binary n i.val (i.isLt.trans_le le)
    simp only [e,Fin.isLt,dif_pos]

end Codec

variable {h : ℕ}

def slots (a : Pos h × Bool × Bool × Bool × Bool × Bool × Bool) : Payload h :=
  let (p,r,m,b,x,y,g) := a
  ⟨p,r,m,b,fun s => if s then y else x,g⟩

def payload (h : ℕ) : Codec (Payload h) (h+1+6) := by
  let bit := Codec.single
  let flags := bit.pair (bit.pair (bit.pair (bit.pair (bit.pair bit))))
  let pos := Codec.number (2^h+1) (h+1) (Nat.succ_pos _)
    (by have := Nat.two_pow_pos h; rw [pow_succ]; omega)
  apply (pos.pair flags).via Payload.fields slots
  rintro ⟨i,a,m,b,s,g⟩
  have he : (fun x : Bool => if x then s true else s false) = s :=
    funext (by intro x; cases x <;> rfl)
  simp only [slots,Payload.fields,he]

def phaseFields : Phase (Index h) → Fin 9 × Index h
  | .joint none => (0,⟨0,Nat.two_pow_pos _⟩)
  | .joint (some i) => (1,i)
  | .travel i .readOut => (2,i)
  | .travel i .readBack => (3,i)
  | .travel i .undoOut => (4,i)
  | .travel i .undoBack => (5,i)
  | .before i => (6,i)
  | .after i => (7,i)
  | .exit i => (8,i)

def unphase (a : Fin 9 × Index h) : Phase (Index h) :=
  match a.1.val with
  | 0 => .joint none
  | 1 => .joint (some a.2)
  | 2 => .travel a.2 .readOut
  | 3 => .travel a.2 .readBack
  | 4 => .travel a.2 .undoOut
  | 5 => .travel a.2 .undoBack
  | 6 => .before a.2
  | 7 => .after a.2
  | _ => .exit a.2

def phase (h : ℕ) : Codec (Phase (Index h)) (4+h) :=
  ((Codec.number 9 4 (by decide) (by decide)).pair
    (Codec.number (2^h) h (Nat.two_pow_pos _) le_rfl)).via phaseFields unphase (by
      intro q
      cases q with
      | joint i => cases i <;> rfl
      | travel i l => cases l <;> rfl
      | before | after | exit => rfl)

abbrev Frame (h : ℕ) :=
  Fin 5 × Payload h × Bool × Phase (Index h) × Verifier.Bits

def fields : Mutable h → Frame h
  | .idle i b => (0,⟨i,false,false,false,fun _ => b,false⟩,false,.joint none,Verifier.blank)
  | .left a => (1,a,false,.joint none,Verifier.blank)
  | .cursor a s => (2,a,s,.joint none,Verifier.blank)
  | .head a s q r => (3,a,s,q,r)
  | .right a => (4,a,false,.joint none,Verifier.blank)

def unpack (f : Frame h) : Mutable h :=
  let (tag,a,s,q,r) := f
  match tag.val with
  | 0 => .idle a.pos (a.bits false)
  | 1 => .left a
  | 2 => .cursor a s
  | 3 => .head a s q r
  | _ => .right a

def label (h : ℕ) : Codec (Mutable h) (3 + (h+1+6 + (1 + (4+h+3)))) :=
  ((Codec.number 5 3 (by decide) (by decide)).pair
    ((payload h).pair (Codec.single.pair ((phase h).pair (Codec.vector 3))))).via
      fields unpack (by intro x; cases x <;> rfl)

def packed (hh : 4 ≤ h) : Codec (Mutable h) (100*h) :=
  (label h).pad (by omega)

end Encoding

open Encoding
variable {h : ℕ}

/-- The mutable fields fit in the reserved vector, with no ambiguity. -/
def encode (hh : 4 ≤ h) : Mutable h ↪ (Fin (100*h) → Bool) :=
  ⟨(packed hh).put,(packed hh).recover.injective⟩

/-- Only canonical inputs are accepted. -/
def decode (hh : 4 ≤ h) (b : Fin (100*h) → Bool) : Option (Mutable h) :=
  let x := (packed hh).get b
  if encode hh x = b then some x else none

@[simp] theorem decode_encode (hh : 4 ≤ h) (x : Mutable h) :
    decode hh (encode hh x) = some x := by
  change decode hh ((packed hh).put x) = _
  unfold decode
  simp only [(packed hh).recover x,encode,Function.Embedding.coeFn_mk,if_true]

theorem decode_eq_some_iff (hh : 4 ≤ h) (v : Fin (100*h) → Bool) (x : Mutable h) :
    decode hh v = some x ↔ encode hh x = v := by
  constructor
  · intro e
    unfold decode at e
    dsimp only at e
    split at e
    next he => exact (Option.some.inj e) ▸ he
    · contradiction
  · rintro rfl
    exact decode_encode _ _

theorem idle_inj (hh : 4 ≤ h) (i j : Pos h) (x y : Bool) :
    encode hh (.idle i x) = encode hh (.idle j y) ↔ i = j ∧ x = y := by
  rw [(encode hh).injective.eq_iff,Mutable.idle.injEq]

theorem idle_ne_marked (hh : 4 ≤ h) (i : Pos h) (b : Bool)
    {x : Mutable h} (hx : x.mark ≠ .idle) : encode hh (.idle i b) ≠ encode hh x := by
  intro e
  exact hx (congrArg Mutable.mark ((encode hh).injective e).symm)

theorem card (hh : 4 ≤ h) : Fintype.card (Mutable h) ≤ 2^(100*h) := by
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective (encode hh) (encode hh).injective

end ShortGroups.Label
