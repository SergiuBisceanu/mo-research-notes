import ShortGroups.BinaryTable

/-!
The binary printer starts with a blank tape. At every chunk boundary the
head scans a zero, with i consecutive ones on its left and the data already
printed on its right. The selector counts those ones in its finite control.
At their left end it adds one more and returns to the separator carrying
the chosen node. The same unary counter can be shifted one cell left to
insert a new bit immediately before the data. Printing the chunks and their
bits in reverse order leaves the original string in forward order.
-/

namespace ShortGroups.Beaver.Binary
open Turing Printer
noncomputable section

namespace Print

variable {n w d : ℕ}

inductive Label (n w d : ℕ)
  | scan (i : Fin (n+1))
  | send (u : Node w) (r : Node d)
  | bounce (u : Node w) (r : Node d)
  | gap (u : Node w) (r : Node d)
  | seek (u : Node w) (r : Node d)
  | erase
  | off
  | prefixing (r : Node d)
  | done

private def fields : Label n w d → Fin (n+1) ⊕ Fin 4 × Node w × Node d ⊕ Node d ⊕ Fin 3
  | .scan i => .inl i
  | .send u r => .inr (.inl (0,u,r))
  | .bounce u r => .inr (.inl (1,u,r))
  | .gap u r => .inr (.inl (2,u,r))
  | .seek u r => .inr (.inl (3,u,r))
  | .prefixing r => .inr (.inr (.inl r))
  | .erase => .inr (.inr (.inr 0))
  | .off => .inr (.inr (.inr 1))
  | .done => .inr (.inr (.inr 2))

private theorem fields_injective : Function.Injective (fields (n := n) (w := w) (d := d)) := by
  intro a b
  cases a <;> cases b <;> simp [fields]

instance labelFintype (n w d : ℕ) : Fintype (Label n w d) :=
  Fintype.ofInjective _ fields_injective

theorem count (n w d : ℕ) :
    Fintype.card (Label n w d) ≤ n+1 + (4 * (Fintype.card (Node w) *
      Fintype.card (Node d)) + (Fintype.card (Node d) + 3)) := by
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective (fields (n := n) (w := w) (d := d)) fields_injective

def nil : Node d := ⟨[],Nat.zero_le _⟩

def rev (u : Node d) : Node d := ⟨u.val.reverse,by simpa using u.property⟩

def beginChunk : Label n w d := .send nil nil

variable (parts : List (Node w)) (pre : Node d) (code : Bool → Node d)

def program : Program (Label n w d)
  | .scan i,true =>
    if h : i.val < n then some (.scan ⟨i.val+1,by omega⟩,true,.left) else none
  | .scan i,false =>
    match parts.reverse[i.val]? with
    | some u => some (.send (rev u) nil,true,.right)
    | none => some (.erase,false,.right)
  | .send u r,true => some (.send u r,true,.right)
  | .send u ⟨b::r,h⟩,false => some (.gap u ⟨r,by simp at h; omega⟩,b,.left)
  | .send ⟨b::u,h⟩ ⟨[],_⟩,false =>
    some (.bounce ⟨u,by simp at h; omega⟩ (rev (code b)),false,.left)
  | .send ⟨[],_⟩ ⟨[],_⟩,false => some (.scan 0,false,.left)
  | .bounce u r,b => some (.send u r,b,.right)
  | .gap u r,_ => some (.seek u r,false,.left)
  | .seek u r,true => some (.seek u r,true,.left)
  | .seek u r,false => some (.send u r,true,.right)
  | .erase,true => some (.erase,false,.right)
  | .erase,false => some (.off,false,.right)
  | .off,b => some (.prefixing (rev pre),b,.left)
  | .prefixing ⟨b::r,h⟩,_ => some (.prefixing ⟨r,by simp at h; omega⟩,b,.left)
  | .prefixing ⟨[],_⟩,_ => some (.done,false,.right)
  | .done,_ => none

def ones (i : ℕ) := List.replicate i true

theorem ones_succ (i : ℕ) : ones (i+1) = true :: ones i := List.replicate_succ

def pos (q : Label n w d) (l r : List Bool) : Position (Label n w d) :=
  ⟨q,Turing.Tape.mk₂ l r⟩

private theorem left {q r : Label n w d} {b x : Bool} (l t : List Bool)
    (e : program parts pre code q b = some (r,x,.left)) :
    Path (program parts pre code) (pos q l (b::t)) (pos r l.tail (l.headI::x::t)) :=
  one (P := program parts pre code) (q := q) (r := r) (d := .left)
    (b := x) (Turing.Tape.mk₂ l (b::t)) e

private theorem right {q r : Label n w d} {b x : Bool} (l t : List Bool)
    (e : program parts pre code q b = some (r,x,.right)) :
    Path (program parts pre code) (pos q l (b::t)) (pos r (x::l) t) :=
  one (P := program parts pre code) (q := q) (r := r) (d := .right)
    (b := x) (Turing.Tape.mk₂ l (b::t)) e

private theorem blank_left (q : Label n w d) (r : List Bool) :
    pos q [false] r = pos q [] r := by
  have eq : ListBlank.mk [false] = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  unfold pos Turing.Tape.mk₂
  rw [eq]

/-- Position just to the left of the indicated split. -/
private def before (q : Label n w d) (l r : List Bool) :=
  pos q l.tail (l.headI::r)

local notation "P" => program (n := n) parts pre code

private theorem sweep (u : Node w) (r : Node d) (l i : ℕ) (t : List Bool) :
    Path P (pos (.send u r) (ones l) (ones i ++ false::t))
      (pos (.send u r) (ones (l+i)) (false::t)) := by
  induction i generalizing l with
  | zero => exact .refl
  | succ i ih =>
    rw [ones_succ,List.cons_append]
    have h := right parts pre code (q := .send u r) (r := .send u r) (b := true) (x := true)
      (n := n) (ones l) (ones i ++ false::t) (by simp [program])
    rw [← ones_succ] at h
    rw [show l + (i+1) = l+1+i by omega]
    exact h.trans (ih (l+1))

private theorem shift (u : Node w) (r : Node d) (l i : ℕ) (t : List Bool) :
    Path P (before (.seek u r) (ones l) (ones i ++ false::t))
      (pos (.send u r) (ones (l+i+1)) (false::t)) := by
  induction l generalizing i with
  | zero =>
    have h := right parts pre code (q := .seek u r) (r := .send u r) (b := false) (x := true)
      (n := n) [] (ones i ++ false::t) rfl
    rw [show 0 + i + 1 = 1 + i by omega]
    exact h.trans (sweep parts pre code u r 1 i t)
  | succ l ih =>
    have h := left parts pre code (q := .seek u r) (r := .seek u r) (b := true) (x := true)
      (n := n) (ones l) (ones i ++ false::t) rfl
    rw [show l + 1 + i + 1 = l + (i+1) + 1 by omega,ones_succ l]
    have next := ih (i+1)
    rw [ones_succ i,List.cons_append] at next
    exact h.trans next

private theorem push (u : Node w) (r : Node d) (i : ℕ) (t : List Bool) :
    Path P (pos (.send u r) (ones (i+1)) (false::t))
      (pos (.send u nil) (ones (i+1)) (false :: (r.val.reverse ++ t))) := by
  obtain ⟨r,hr⟩ := r
  induction r generalizing t with
  | nil => exact .refl
  | cons b r ih =>
    have small : r.length ≤ d := by simp at hr; omega
    let a : Node d := ⟨r,small⟩
    have write := left parts pre code (q := .send u ⟨b::r,hr⟩) (r := .gap u a)
      (b := false) (x := b) (n := n) (ones (i+1)) t (by simp [program,a])
    have gap := left parts pre code (q := .gap u a) (r := .seek u a)
      (b := true) (x := false) (n := n) (ones i) (b::t) rfl
    rw [ones_succ] at write
    rw [ones_succ i]
    have path := write.trans (gap.trans ((shift parts pre code u a i 0 (b::t)).trans
      (ih (b::t) small)))
    simpa [ones_succ i] using path

private theorem chunk (u : Node w) (i : ℕ) (t : List Bool) :
    Path P (pos (.send u nil) (ones (i+1)) (false::t))
      (pos beginChunk (ones (i+1))
        (false :: (u.val.reverse.flatMap (fun b => (code b).val) ++ t))) := by
  obtain ⟨u,hu⟩ := u
  induction u generalizing t with
  | nil => exact .refl
  | cons b u ih =>
    have small : u.length ≤ w := by simp at hu; omega
    let a : Node w := ⟨u,small⟩
    have start := left parts pre code (q := .send ⟨b::u,hu⟩ nil)
      (r := .bounce a (rev (code b))) (b := false) (x := false) (n := n) (ones (i+1)) t rfl
    rw [ones_succ] at start
    have turn := right parts pre code (q := .bounce a (rev (code b)))
      (r := .send a (rev (code b))) (b := true) (x := true) (n := n) (ones i) (false::t) rfl
    have bits := push (n := n) parts pre code a (rev (code b)) i t
    rw [ones_succ i] at bits
    simp only [rev,List.reverse_reverse] at bits
    have next := ih ((code b).val ++ t) small
    rw [ones_succ i] at next
    have path := start.trans (turn.trans (bits.trans next))
    simpa [ones_succ i] using path

private theorem introBits (r : Node d) (t : List Bool) :
    Path P (pos (.prefixing r) [] (false::t))
      (pos .done [] (r.val.reverse ++ t)) := by
  obtain ⟨r,hr⟩ := r
  induction r generalizing t with
  | nil =>
    have h := right parts pre code (q := .prefixing nil) (r := .done)
      (b := false) (x := false) (n := n) [] t rfl
    rw [blank_left] at h
    exact h
  | cons b r ih =>
    have small : r.length ≤ d := by simp at hr; omega
    have start := left parts pre code (q := .prefixing ⟨b::r,hr⟩)
      (r := .prefixing ⟨r,small⟩) (b := false) (x := b) (n := n) [] t rfl
    simpa using start.trans (ih (b::t) small)

private theorem erase (i : ℕ) (t : List Bool) :
    Path P (pos .erase [] (ones i ++ false::t))
      (pos .done [] (pre.val ++ t)) := by
  induction i with
  | zero =>
    let T := Turing.Tape.mk₂ [] (false::t)
    have h := @one _ P .erase .off false .right T rfl
    have k := @one _ P .off (.prefixing (rev pre)) (T.move .right).head .left (T.move .right) rfl
    rw [Turing.Tape.write_self,Turing.Tape.move_right_left] at k
    have e := introBits (n := n) parts pre code (rev pre) t
    simp only [rev,List.reverse_reverse] at e
    exact h.trans (k.trans e)
  | succ i ih =>
    rw [ones_succ,List.cons_append]
    have h := right parts pre code (q := .erase) (r := .erase)
      (b := true) (x := false) (n := n) [] (ones i ++ false::t) rfl
    rw [blank_left] at h
    exact h.trans ih

private theorem scan (l i : ℕ) (le : i+l ≤ n) (t : List Bool) :
    Path P (before (.scan ⟨i,by omega⟩) (ones l) (ones i ++ false::t))
      (pos (.scan ⟨i+l,by omega⟩) [] (false :: (ones (i+l) ++ false::t))) := by
  induction l generalizing i with
  | zero => exact .refl
  | succ l ih =>
    have h := left parts pre code (q := .scan ⟨i,by omega⟩) (r := .scan ⟨i+1,by omega⟩)
      (b := true) (x := true) (n := n) (ones l) (ones i ++ false::t)
      (by simp [program,show i < n by omega])
    have next := ih (i+1) (by omega)
    rw [ones_succ i,List.cons_append] at next
    rw [ones_succ l]
    simpa only [show i+1+l = i+(l+1) by omega] using h.trans next

private theorem select (i : ℕ) (le : i ≤ n) (t : List Bool) :
    Path P (pos beginChunk (ones i) (false::t))
      (pos (.scan ⟨i,by omega⟩) [] (false :: (ones i ++ false::t))) := by
  have h := left parts pre code (q := beginChunk) (r := .scan 0) (b := false)
    (x := false) (n := n) (ones i) t rfl
  have next := scan (n := n) parts pre code i 0 (by omega) t
  simpa only [Nat.zero_add] using h.trans next

private theorem emit (i : ℕ) (le : i ≤ n) (t : List Bool) (u : Node w)
    (e : parts.reverse[i]? = some u) :
    Path P (pos beginChunk (ones i) (false::t))
      (pos beginChunk (ones (i+1))
        (false :: (u.val.flatMap (fun b => (code b).val) ++ t))) := by
  have h := select parts pre code i le t
  have advance := right parts pre code (q := .scan ⟨i,by omega⟩) (r := .send (rev u) nil)
    (b := false) (x := true) (n := n) [] (ones i ++ false::t) (by simp [program,e])
  have ret := sweep (n := n) parts pre code (rev u) nil 1 i t
  rw [Nat.add_comm 1 i] at ret
  have bits := chunk (n := n) parts pre code (rev u) i t
  simp only [rev,List.reverse_reverse] at bits
  exact h.trans (advance.trans (ret.trans bits))

private theorem finish (i : ℕ) (le : i ≤ n) (t : List Bool)
    (e : parts.reverse[i]? = none) :
    Path P (pos beginChunk (ones i) (false::t)) (pos .done [] (pre.val ++ t)) := by
  have h := select parts pre code i le t
  have advance := right parts pre code (q := .scan ⟨i,by omega⟩) (r := .erase)
    (b := false) (x := false) (n := n) [] (ones i ++ false::t) (by simp [program,e])
  rw [blank_left] at advance
  exact h.trans (advance.trans (erase parts pre code i t))

private theorem rounds (hp : parts.length ≤ n) (l i : ℕ) (h : i+l = parts.length)
    (t : List Bool) :
    Path P (pos beginChunk (ones i) (false::t))
      (pos .done [] (pre.val ++ (((parts.reverse.drop i).reverse.flatMap Subtype.val).flatMap
        (fun b => (code b).val) ++ t))) := by
  induction l generalizing i t with
  | zero =>
    have e : parts.reverse.length ≤ i := by rw [List.length_reverse]; omega
    rw [List.drop_eq_nil_of_le e]
    exact finish parts pre code i (by omega) t (List.getElem?_eq_none e)
  | succ l ih =>
    have lt : i < parts.reverse.length := by rw [List.length_reverse]; omega
    have path := emit (n := n) parts pre code i (by omega) t _ (List.getElem?_eq_getElem lt)
    have next := ih (i+1) (by omega)
      (parts.reverse[i].val.flatMap (fun b => (code b).val) ++ t)
    rw [List.drop_eq_getElem_cons lt]
    simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc] using path.trans next

/-- All immutable program data reside in the exits from the unary selector.
The tape starts blank and ends with the prescribed bit string. -/
theorem printed (hp : parts.length ≤ n) :
    Path P ⟨beginChunk,Turing.Tape.mk₁ []⟩
      ⟨.done,Turing.Tape.mk₁ (pre.val ++ (parts.flatMap Subtype.val).flatMap
        (fun b => (code b).val))⟩ := by
  have path := rounds parts pre code hp parts.length 0 (by omega) []
  rw [List.drop_zero,List.reverse_reverse,List.append_nil] at path
  exact path

end Print
end
end ShortGroups.Beaver.Binary
