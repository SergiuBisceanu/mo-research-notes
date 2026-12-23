import ShortGroups.Wiring
import ShortGroups.Access

/-!
Arithmetizing the lookup of one clause. A data wire has a physical
address or a bit supplied by the index of the current tableau. The
machine always reads three registers. A supplied bit masks out the
corresponding register in the truth test, even when its dummy address
happens to match the current cell.
-/

namespace ShortGroups.Raw.Standard.Wiring
open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open Label Block Arithmetic Fields
noncomputable section

variable {X : Type} {E : Env X} {h : X → ℕ} {hh : ∀ x, 16 ≤ h x}

private theorem chooseBit {p : X → Prop} [DecidablePred p] {b c : X → Bool}
    (k : E.Test p) (u : E.Bit b) (v : E.Bit c) :
    E.Bit fun x => if p x then b x else c x :=
  ((k.and u.toTest).or (k.not.and v.toTest)).congr fun x => by
    by_cases e : p x <;> simp [e]

private theorem fixedBit (E : Env X) (b : Bool) : E.Bit fun _ => b :=
  E.fixed (b = true)

private theorem testTable {bits : X → Verifier.Bits} (hb : ∀ i, E.Bit fun x => bits x i)
    {truth : X → Reg → Bool} (k : ∀ r, E.Bit fun x => truth x r) :
    E.Bit fun x => truth x (fun i => Addressable.bit (bits x i)) := by
  classical
  let f (x : X) (r : Verifier.Bits) := bits x = r ∧ truth x (fun i => Addressable.bit (r i)) = true
  have check (r : Verifier.Bits) : E.Test fun x => f x r :=
    (regEq (a := bits) (b := fun _ => r) (fun i => (hb i).eq (fixedBit E (r i)))).and (k _)
  have ex (s : Finset Verifier.Bits) : E.Test fun x => ∃ r ∈ s, f x r := by
    induction s using Finset.induction_on with
    | empty => exact (E.fixed False).congr fun _ => by simp
    | @insert a s _ ih => exact ((check a).or ih).congr fun _ => by simp
  exact (ex Finset.univ).congr fun x => by simp [f]

private def supplied (g j i : ℕ) (b : Bool) : Bool :=
  if i < 414*g then b else
  if i < 415*g then decide (j / 2^((i-414*g) % g) % 2 = 1) else
  if i ≤ 415*g+1 then b else false

private theorem supply_source (g j i : ℕ) (b : Bool) :
    supplied g j i b = supply (source g j i) b := by
  unfold supplied source
  by_cases e0 : i < g
  · rw [dif_pos e0,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e0]
  by_cases e1 : i < 2*g
  · rw [dif_pos e1,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e1]
  by_cases e2 : i < 3*g
  · rw [dif_pos e2,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e2]
  by_cases e3 : i < 4*g
  · rw [dif_pos e3,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e3]
  by_cases e4 : i < 104*g
  · rw [dif_pos e4,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e4]
  by_cases e5 : i < 204*g
  · rw [dif_pos e5,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e5]
  by_cases e6 : i < 304*g
  · rw [dif_pos e6,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e6]
  by_cases e7 : i < 404*g
  · rw [dif_pos e7,if_pos (by omega : i < 414*g)]
    rfl
  rw [dif_neg e7]
  by_cases e8 : i < 414*g
  · rw [if_pos e8,if_pos e8]
    rfl
  rw [if_neg e8,if_neg e8]
  by_cases e9 : i < 415*g
  · rw [if_pos e9,if_pos e9,Nat.mod_eq_of_lt (by omega : i-414*g < g)]
    rfl
  rw [if_neg e9,if_neg e9]
  by_cases f : i = 415*g
  · rw [if_pos f,if_pos (by omega : i ≤ 415*g+1)]
    rfl
  rw [if_neg f]
  by_cases t : i = 415*g+1
  · rw [if_pos t,if_pos (by omega : i ≤ 415*g+1)]
    rfl
  rw [if_neg t,if_neg (by omega : ¬ i ≤ 415*g+1)]
  rfl

private theorem simpleSupply {g j i : X → ℕ} {b : X → Bool}
    (ng : E.Num g) (pos : ∀ x, 0 < g x) (cap : ∀ x, g x ≤ E.cap x)
    (nj : E.Num j) (ni : E.Num i) (hb : E.Bit b) :
    E.Bit fun x => supply (source (g x) (j x) (i x)) (b x) := by
  have lo := (E.const 414).mul ng
  have hi := (E.const 415).mul ng
  have shift := ((ni.sub lo).mod ng).pow fun x => (Nat.mod_lt _ (pos x)).le.trans (cap x)
  have test := (((nj.div shift).mod (E.const 2)).eq (E.const 1))
  have bit : E.Bit fun x => decide (j x / 2^((i x-414*g x) % g x) % 2 = 1) :=
    test.congr fun x => by simp
  exact (chooseBit (ni.lt lo) hb (chooseBit (ni.lt hi) bit
    (chooseBit (ni.le (hi.add (E.const 1))) hb (fixedBit E false)))).congr
      fun _ => supply_source _ _ _ _

private theorem supply_route {g j n : X → ℕ} {a : ∀ x, Address (n x)} {b : X → Bool}
    (ng : E.Num g) (pos : ∀ x, 0 < g x) (cap : ∀ x, g x ≤ E.cap x)
    (nj : E.Num j) (na : ∀ k, E.Num fun x => AddressFormula.record (a x) k) (hb : E.Bit b) :
    E.Bit fun x => supply (route (g x) (j x) (a x)) (b x) := by
  refine (chooseBit ((na 0).eq (E.const 0))
    (simpleSupply ng pos cap nj (na 3) hb) hb).congr ?_
  intro x
  cases a x <;> rfl

private def gate {k : ℕ} (a : Datum k) (b : Bool) (i : ℕ) (v : Bool) :=
  if b = a.2.block ∧ i = a.2.pos.val ∧ i < 2^k then v else false

private def front {k : ℕ} (a : Datum k) (v : Bool) : Bool :=
  let w := Block.view (a.1,fun _ => false) 0
  if v then w.getD false else w.isSome

private def tapAt {k : ℕ} (a : Datum k) (g i : ℕ) :=
  if i < g then gate a false i (front a false)
  else if i < 2*g then gate a false (i-g) (front a true)
  else if i < 3*g then gate a true (i-2*g) (front a false)
  else if i < 4*g then gate a true (i-3*g) (front a true)
  else if i < 104*g then gate a false (i-4*g) (a.2.bits false)
  else if i < 204*g then gate a false (i-104*g) (a.2.bits true)
  else if i < 304*g then gate a true (i-204*g) (a.2.bits false)
  else if i < 404*g then gate a true (i-304*g) (a.2.bits true)
  else if i < 414*g then gate a false (i-404*g) a.2.guess
  else if i = 415*g+1 then gate a false 0 a.2.arity
  else gate a false 0 a.2.mode

private theorem tap_source {k : ℕ} (a : Datum k) (g j i : ℕ) :
    tapAt a g i = (read (source g j i)).tap a := by
  unfold tapAt source
  by_cases e0 : i < g
  · rw [dif_pos e0,if_pos e0]
    rfl
  rw [dif_neg e0,if_neg e0]
  by_cases e1 : i < 2*g
  · rw [dif_pos e1,if_pos e1]
    rfl
  rw [dif_neg e1,if_neg e1]
  by_cases e2 : i < 3*g
  · rw [dif_pos e2,if_pos e2]
    rfl
  rw [dif_neg e2,if_neg e2]
  by_cases e3 : i < 4*g
  · rw [dif_pos e3,if_pos e3]
    rfl
  rw [dif_neg e3,if_neg e3]
  by_cases e4 : i < 104*g
  · rw [dif_pos e4,if_pos e4]
    rfl
  rw [dif_neg e4,if_neg e4]
  by_cases e5 : i < 204*g
  · rw [dif_pos e5,if_pos e5]
    rfl
  rw [dif_neg e5,if_neg e5]
  by_cases e6 : i < 304*g
  · rw [dif_pos e6,if_pos e6]
    rfl
  rw [dif_neg e6,if_neg e6]
  by_cases e7 : i < 404*g
  · rw [dif_pos e7,if_pos e7]
    rfl
  rw [dif_neg e7,if_neg e7]
  by_cases e8 : i < 414*g
  · rw [if_pos e8,if_pos e8]
    rfl
  rw [if_neg e8,if_neg e8]
  by_cases e9 : i < 415*g
  · rw [if_pos e9,if_neg (by omega : ¬ i = 415*g+1)]
    rfl
  rw [if_neg e9]
  by_cases e10 : i = 415*g
  · rw [if_pos e10,if_neg (by omega : ¬ i = 415*g+1)]
    rfl
  rw [if_neg e10]
  by_cases e11 : i = 415*g+1
  · rw [if_pos e11,if_pos e11]
    rfl
  rw [if_neg e11,if_neg e11]
  rfl

variable {f : ∀ x, Block.Cell (h x)} (A : Access E h hh f)

private abbrev datum (hh : ∀ x, 16 ≤ h x) (f : ∀ x, Block.Cell (h x)) (x : X) :
    Datum (h x) := ((f x).1,base (sample hh f x))

include A

private theorem gateBit (size : E.Num fun x => 2^(h x))
    (b : Bool) {i : X → ℕ} (ni : E.Num i) {v : X → Bool} (k : E.Bit v) :
    E.Bit fun x => gate (datum hh f x) b (i x) (v x) :=
  chooseBit (((fixedBit E b).eq A.block).and ((ni.eq A.pos).and (ni.lt size)))
    k (fixedBit E false)

private theorem dataTap (size : E.Num fun x => 2^(h x))
    (sign : ∀ t, E.Bit fun x => front (datum hh f x) t)
    {g i : X → ℕ} (ng : E.Num g) (ni : E.Num i) (j : X → ℕ) :
    E.Bit fun x => (read (source (g x) (j x) (i x))).tap (datum hh f x) := by
  have far (v : ℕ) := (E.const v).mul ng
  have emit := gateBit A size
  have mode := emit false (E.const 0) A.mode
  have arity := emit false (E.const 0) A.arity
  have t10 := chooseBit (ni.eq ((far 415).add (E.const 1))) arity mode
  have t9 := chooseBit (ni.lt (far 414)) (emit false (ni.sub (far 404)) A.guess) t10
  have t8 := chooseBit (ni.lt (far 404)) (emit true (ni.sub (far 304)) (A.bits true)) t9
  have t7 := chooseBit (ni.lt (far 304)) (emit true (ni.sub (far 204)) (A.bits false)) t8
  have t6 := chooseBit (ni.lt (far 204)) (emit false (ni.sub (far 104)) (A.bits true)) t7
  have t5 := chooseBit (ni.lt (far 104)) (emit false (ni.sub (far 4)) (A.bits false)) t6
  have t4 := chooseBit (ni.lt (far 4)) (emit true (ni.sub (far 3)) (sign true)) t5
  have t3 := chooseBit (ni.lt (far 3)) (emit true (ni.sub (far 2)) (sign false)) t4
  have t2 := chooseBit (ni.lt (far 2)) (emit false (ni.sub ng) (sign true)) t3
  have t1 := chooseBit (ni.lt ng) (emit false ni (sign false)) t2
  exact t1.congr fun x => tap_source (datum hh f x) (g x) (j x) (i x)

private theorem routeTap (size : E.Num fun x => 2^(h x))
    (sign : ∀ t, E.Bit fun x => front (datum hh f x) t)
    {g j n : X → ℕ} {a : ∀ x, Address (n x)} (ng : E.Num g) (nj : E.Num j)
    (nn : E.Num n) (na : ∀ k, E.Num fun x => AddressFormula.record (a x) k) :
    E.Bit fun x => (read (route (g x) (j x) (a x))).tap (datum hh f x) := by
  have data := dataTap A size sign ng (na 3) j
  have extra := gateBit A size false (((nj.add (E.const 1)).mul nn).add (na 3)) A.guess
  refine (chooseBit ((na 0).eq (E.const 0)) data extra).congr ?_
  intro x
  cases a x <;> rfl

omit A

namespace Simple

variable {c : ∀ x, Base (h x)} {q : ∀ x, Query (h x)}
    (s : Simple E c) (size : E.Num h) (cap : ∀ x, 1000*h x ≤ E.cap x)

private abbrev residue {g : ℕ} (i : Index g) : Fin (count g) :=
  ⟨i.val % count g,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

include size cap in
private theorem scale : E.Num (fun x => count (h x)) := by
  apply (size.div (E.const 2)).pow
  intro x
  have := cap x
  omega

include s size cap

private theorem testing {r : X → Verifier.Bits} (hr : ∀ j, E.Bit fun x => r x j)
    {i : ∀ x, Index (h x)} (ni : E.Num fun x => (i x).val) (hh : ∀ x, 16 ≤ h x) :
    E.Bit fun x => (program (array (c x))).test (i x) (r x) := by
  have nn := scale size cap
  have ng := (E.const 2).mul size
  have nj := ni.div nn
  let k := fun x => residue (i x)
  have nk : E.Num fun x => (k x).val := ni.mod nn
  let vals := fun x t => supply (route (2*h x) ((i x).val / count (h x))
    ((c x (k x)).address t)) (r x t)
  have hv : ∀ t, E.Bit fun x => vals x t := by
    intro t
    have low (x) : 0 < 2 * h x := by have := hh x; omega
    have high (x) : 2 * h x ≤ E.cap x := by have := cap x; omega
    exact supply_route (a := fun x => (c x (k x)).address t) ng low high nj
      (s.address k nk t) (hr t)
  have test := testTable (bits := vals) hv (truth := fun x => (c x (k x)).truth) (s.test k nk)
  refine (chooseBit ((nj.add (E.const 1)).lt nn) test (fixedBit E true)).congr ?_
  intro x
  change _ = (array (c x) (i x)).test (r x)
  unfold array
  split <;> rfl

private theorem masking (A : Access E h hh f) (sign : ∀ t, E.Bit fun x => front (datum hh f x) t)
    {i : ∀ x, Index (h x)} (ni : E.Num fun x => (i x).val) (j : Fin 3) :
    E.Bit fun x => (program (array (c x))).mask (i x) (datum hh f x) j := by
  have nh := size.pow (fun x => by have := cap x; omega)
  have nn := scale size cap
  have ng := (E.const 2).mul size
  have nj := ni.div nn
  let k := fun x => residue (i x)
  have nk : E.Num fun x => (k x).val := ni.mod nn
  have yes := routeTap A nh sign (a := fun x => (c x (k x)).address j) ng nj nn (s.address k nk j)
  have no := gateBit A nh false (E.const 0) A.mode
  refine (chooseBit ((nj.add (E.const 1)).lt nn) yes no).congr ?_
  intro x
  change _ = ((array (c x) (i x)).read j).tap (datum hh f x)
  unfold array
  split <;> rfl

theorem run (readable : ∀ b t, Access E h hh (fun x => (q x).cell b t))
    (sign : ∀ b t : Bool, E.Bit fun x =>
      let a := (q x).signs b ⟨0,by have := hh x; omega⟩
      if t then a.getD false else a.isSome) :
    Run E h hh (fun x => program (array (c x))) q := by
  let label := fun b t x => sample hh (fun y => (q y).cell b t) x
  constructor
  · intro b t
    exact s.testing size cap (r := fun x => reg (label b t x)) (readable b t).reg
      (i := fun x => index (label b t x)) (readable b t).index hh
  · intro b t b' t' j
    refine s.masking size cap (readable b' t') ?_ (i := fun x => index (label b t x))
      (readable b t).index j
    intro v
    refine (sign b' v).congr fun x => ?_
    have pos : 0 < h x := by have := hh x; omega
    simp only [front,Block.view,Query.cell,dif_pos pos]

end Simple

end
end ShortGroups.Raw.Standard.Wiring
