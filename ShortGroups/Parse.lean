import ShortGroups.Raw
import ShortGroups.Relabel

/-!
Static parsing of a marked interval in the raw bit alphabet. A local
specification gives the relation between the packed fields and the
controller, including placement of non-travel phases at the last stop.
The released word is decoded directly, with no hypothesis about an
earlier history or a path starting in an idle word.
-/

noncomputable section

namespace ShortGroups.Block.Parse

open Transfer Ownership Label Input Acquire

variable {h g : ℕ} (hh : 16 ≤ h) (K : Raw.Scheme h)

def protocol : Protocol (Cell h) (Cell h) (Raw.Datum h) (Index h) where
  plan := K.K.plan
  order := K.K.order
  ordered := K.K.ordered
  covers := K.K.covers
  read s a := (a.1, (alphabet hh).tag a.2.pos (a.2.bits s))
  idle := id
  left a := (a.1, (alphabet hh).pack (.left a.2))
  right a := (a.1, (alphabet hh).pack (.right a.2))
  cursor a s := (a.1, (alphabet hh).pack (.cursor a.2 s))
  head a s q r := (a.1, (alphabet hh).pack (.head a.2 s q r))
  join := K.join
  replace := True

def freeze (x : Cell h) : Raw.Datum h :=
  (x.1, match (alphabet hh).label x with
    | .idle i b => ⟨i,false,false,false,fun _ => b,false⟩
    | .left a | .right a | .cursor a _ | .head a _ _ _ => a)

def release (s : Bool) (x : Cell h) : Cell h :=
  (x.1, (alphabet hh).tag ((alphabet hh).layout.pos x) (((alphabet hh).label x).read s))

variable {M : Machine} {d : Tests h} {monitor : Prop}

/-- Only local conditions on one packed cell or an adjacent pair.
The marker and the layout are the decoded raw fields. -/
structure Rules (M : Machine) (d : Tests h) (monitor : Prop) : Prop where
  table : (protocol hh K).Includes (checked M hh d monitor)
  start : ∀ x, ¬(checked M hh d monitor).zero [x] → (alphabet hh).layout.cut x →
    (alphabet hh).mark x ≠ .idle → K.K.plan.first (freeze hh x)
  finish : ∀ x y, ¬(checked M hh d monitor).zero [x] → ¬(checked M hh d monitor).zero [y] →
    ¬(checked M hh d monitor).zero [x,y] → (alphabet hh).layout.cut y →
    ((alphabet hh).mark x = .head ∨ (alphabet hh).mark x = .right) →
    K.K.plan.last (freeze hh x)
  inside : ∀ x y, ¬(checked M hh d monitor).zero [x] → ¬(checked M hh d monitor).zero [y] →
    ¬(checked M hh d monitor).zero [x,y] → ¬(alphabet hh).layout.cut y →
    (alphabet hh).mark x ≠ .idle → (alphabet hh).mark y ≠ .idle →
    K.join (freeze hh x) (freeze hh y)
  geom : Raw.Positional K
  position : ∀ x a s q r, ¬(checked M hh d monitor).zero [x] →
    (alphabet hh).label x = .head a s q r →
    (∃ i l, q = .travel i l) ∨ K.K.plan.last (freeze hh x)
  pad : ∀ x s, ¬(checked M hh d monitor).zero [x] →
    (alphabet hh).mark x ≠ .idle → 200*h ≤ ((alphabet hh).layout.pos x).val →
    ((alphabet hh).label x).read s = false

variable {hh K}

theorem unary {T : Table (Cell h)} {x : Cell h} {w : List (Cell h)}
    (clear : ¬T.Exposed w) (mem : x ∈ w) : ¬T.zero [x] := by
  intro bad
  obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp mem
  exact clear ⟨p, [x], q, by simpa using eq, bad⟩

theorem canonical {x : Cell h} (clear : ¬(checked M hh d monitor).zero [x]) :
    (alphabet hh).pack ((alphabet hh).label x) = x.2 := by
  have good : (alphabet hh).unaryOK x := by
    by_contra no
    exact clear ((alphabet hh).unary M _ monitor no)
  apply (Label.decode_eq_some_iff _ _ _).mp
  have h := good.1
  change (alphabet hh).unpack x.2 = some ((alphabet hh).label x)
  unfold Alphabet.label
  cases eq : (alphabet hh).unpack x.2 with
  | none => simp [eq] at h
  | some => rfl

theorem idle_release {x : Cell h} (clear : ¬(checked M hh d monitor).zero [x])
    (m : (alphabet hh).mark x = .idle) (s : Bool) : release hh s x = x := by
  obtain ⟨i,b,e⟩ := (Mutable.mark_idle_iff _).mp m
  have h := canonical clear
  rw [e] at h
  exact Prod.ext rfl (by simpa [release, Alphabet.layout, e, Alphabet.tag] using h)

theorem commit (K : Raw.Scheme h) (s : Bool) (w : List (Cell h)) :
    (protocol hh K).commit s (w.map (freeze hh)) = w.map (release hh s) := by
  rw [Protocol.commit, List.map_map, List.map_inj_left]
  intro a _
  simp only [Function.comp_apply, protocol, id_eq, freeze, release, Alphabet.layout]
  cases (alphabet hh).label a <;> rfl


namespace Rules

variable (H : Rules hh K M d monitor)

include H

theorem pad_all {x : Cell h} (s : Bool) (hc : ¬(checked M hh d monitor).zero [x])
    (hi : 200*h ≤ ((alphabet hh).layout.pos x).val) :
    ((alphabet hh).label x).read s = false := by
  by_cases hm : (alphabet hh).mark x = .idle
  · obtain ⟨i,b,e⟩ := (Mutable.mark_idle_iff _).mp hm
    have pos : (alphabet hh).layout.pos x = i := congrArg Mutable.pos e
    rw [pos] at hi
    have eq := canonical hc
    rw [e] at eq
    rw [e]
    cases b with
    | false => rfl
    | true =>
      have he : x = (x.1, (alphabet hh).tag i true) := Prod.ext rfl eq.symm
      exact (hc (he.symm ▸ bad_pad hh i x.1 hi)).elim
  · exact H.pad x s hc hm hi

theorem chunk (s : Bool) (w : List (Cell h)) (len : w.length = 2^h + 1)
    (position : ∀ i (hi : i < w.length), ((alphabet hh).layout.pos w[i]).val = i)
    (hc : ¬(checked M hh d monitor).Exposed w) (gg : g = 2*h) :
    ∃ b : Cell g, spells (alphabet hh).tag (w.map (release hh s)) b := by
  let val (i : ℕ) (hi : i < w.length) := ((alphabet hh).label w[i]).read s
  have room := space hh
  let data : Data h := fun i => (w[i.val]'(by rw [len]; exact i.isLt)).1
  let b : Cell g := (fun i => view (w[i.val]'(by omega)) 0, fun i => val i (by omega))
  have eq : w.map (release hh s) = List.ofFn (idle (alphabet hh).tag b data) := by
    apply List.ext_getElem (by simpa)
    intro i hi _
    rw [List.getElem_map, List.getElem_ofFn]
    have lt : i < w.length := by simpa using hi
    let j : Place h := ⟨i, by omega⟩
    have pos : (alphabet hh).layout.pos w[i] = j := Fin.ext (position i lt)
    have bit : slot b i = val i lt := by
      unfold slot
      split
      · rfl
      · exact (H.pad_all s (unary hc (List.getElem_mem _))
          (by rw [position i lt]; omega)).symm
    exact Prod.ext rfl (by simp [release, idle, pos, bit, val, j])
  refine ⟨b,data,eq,fun i hi => ⟨by omega,?_⟩⟩
  have read : view b i = view (w[i]'(by omega)) 0 := by simp [view,hi,b]
  rw [read]
  rfl

theorem decode {a : Cell h} {p : List (Cell h)} (s : Bool)
    (start : (alphabet hh).layout.cut a)
    (hc : ¬(checked M hh d monitor).Exposed (a :: p))
    (len : (a :: p).length = 2^h+1 ∨ (a :: p).length = 2 * (2^h+1))
    (gg : g = 2*h) :
    ∃ u : List (Cell g), Blocks (spells (alphabet hh).tag) ((a :: p).map (release hh s)) u := by
  let A := alphabet hh
  let w := a :: p
  let L := 2^h + 1
  have chain : w.IsChain A.layout.Fits := by
    apply (List.isChain_isInfix w).imp
    rintro u v ⟨l,r,he⟩
    by_contra hf
    exact hc ⟨l,[u,v],r,he.symm,A.pair _ _ _ (fun h => hf h.1)⟩
  have pos (i : ℕ) (hi : i < w.length) : (A.layout.pos w[i]).val = i % L := by
    induction i with
    | zero => exact start.1
    | succ i ih =>
      have eq := ih (by omega)
      rcases chain.getElem i hi with ⟨e,_⟩ | ⟨u,v,_⟩
      · rw [e, ← Nat.mod_add_mod]
        have lt : i % L + 1 < L := by rw [← eq, ← e]; exact (A.layout.pos w[i+1]).isLt
        rw [Nat.mod_eq_of_lt lt, eq]
      · rw [v, ← Nat.mod_add_mod, ← eq, u]
        exact (Nat.mod_self _).symm
  change w.length = L ∨ w.length = 2 * L at len
  change ¬(checked M hh d monitor).Exposed w at hc
  change ∃ _, Blocks _ (w.map _) _
  rcases len with len | len
  · obtain ⟨b,hb⟩ := H.chunk s w len (fun i hi =>
      (pos i hi).trans (Nat.mod_eq_of_lt (by omega))) hc gg
    exact ⟨[b], by simpa using Blocks.cons hb Blocks.nil⟩
  · have e := List.take_append_drop L w
    have joined : ¬(checked M hh d monitor).Exposed (w.take L ++ w.drop L) := by simpa
    obtain ⟨b,hb⟩ := H.chunk s (w.take L) (by simp; omega) (by
      intro i hi
      have lt : i < L := by simp at hi; omega
      rw [List.getElem_take, pos, Nat.mod_eq_of_lt lt])
      (fun bad => joined (bad.context [] (w.drop L))) gg
    obtain ⟨c,hc⟩ := H.chunk s (w.drop L) (by simp; omega) (by
      intro i hi
      have lt : i < L := by simp at hi; omega
      rw [List.getElem_drop, pos, Nat.add_mod_left, Nat.mod_eq_of_lt lt])
      (fun bad => joined (by simpa using bad.context (w.take L) [])) gg
    refine ⟨[b,c], ?_⟩
    simpa [← List.map_append] using Blocks.cons hb (Blocks.cons hc Blocks.nil)

end Rules


private theorem map_self {A : Type} {f : A → A} {p : List A} (h : ∀ a ∈ p, f a = a) :
    p.map f = p := by
  have e : p.map f = p.map id := List.map_inj_left.mpr h
  simpa using e

theorem wing_left (K : Raw.Scheme h) (p : List (Cell h))
    (clear : ¬(checked M hh d monitor).Exposed p)
    (mark : ∀ x ∈ p, (alphabet hh).mark x = .left) :
    (p.map (freeze hh)).map (protocol hh K).left = p := by
  rw [List.map_map]
  apply map_self
  intro x hx
  have lab := mark x hx
  have eq := canonical (unary clear hx)
  unfold Alphabet.mark at lab
  simp only [Function.comp_apply, protocol, freeze]
  cases he : (alphabet hh).label x <;> simp [he, Mutable.mark] at lab
  rw [he] at eq
  exact Prod.ext rfl eq

theorem wing_right (K : Raw.Scheme h) (p : List (Cell h))
    (clear : ¬(checked M hh d monitor).Exposed p)
    (mark : ∀ x ∈ p, (alphabet hh).mark x = .right) :
    (p.map (freeze hh)).map (protocol hh K).right = p := by
  rw [List.map_map]
  apply map_self
  intro x hx
  have lab := mark x hx
  have eq := canonical (unary clear hx)
  unfold Alphabet.mark at lab
  simp only [Function.comp_apply, protocol, freeze]
  cases he : (alphabet hh).label x <;> simp [he, Mutable.mark] at lab
  rw [he] at eq
  exact Prod.ext rfl eq

theorem uncut_pre {A : Type} {f : A → Prop} {p q : List A}
    (mid : Uncut f (p ++ q).tail) : Uncut f p.tail := by
  cases p with
  | nil => intro a ha; cases ha
  | cons a p => exact fun b h => mid b (List.mem_append_left _ h)

namespace Rules

variable (H : Rules hh K M d monitor)

include H

theorem joined {w : List (Cell h)}
    (mid : Uncut (alphabet hh).layout.cut w.tail)
    (clear : ¬(checked M hh d monitor).Exposed w)
    (active : ∀ x ∈ w, (alphabet hh).mark x ≠ .idle) :
    (w.map (freeze hh)).IsChain K.join := by
  rw [List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro a b p q rfl
  have hm : b ∈ (p ++ a :: b :: q).tail := by cases p <;> simp
  exact H.inside a b (unary clear (by simp)) (unary clear (by simp))
    (fun bad => clear ⟨p,[a,b],q,by simp,bad⟩) (mid b hm)
    (active a (by simp)) (active b (by simp))

theorem cursor {p q : List (Cell h)} {x : Cell h}
    (first : ∀ a ∈ (p ++ x :: q).head?, (alphabet hh).layout.cut a)
    (mid : Uncut (alphabet hh).layout.cut (p ++ x :: q).tail)
    (clear : ¬(checked M hh d monitor).Exposed (p ++ x :: q))
    (left : ∀ a ∈ p, (alphabet hh).mark a = .left)
    (head : (alphabet hh).mark x = .cursor)
    (tail : ∀ a ∈ q, (alphabet hh).mark a = .idle) :
    ∃ s, Spelling (checked M hh d monitor) (p ++ x :: q)
      ((p ++ x :: q).map (release hh s)) := by
  have he : ¬(checked M hh d monitor).zero [x] := unary clear (by simp)
  have e := canonical he
  unfold Alphabet.mark at head
  cases lab : (alphabet hh).label x <;> simp [lab, Mutable.mark] at head
  case cursor b s =>
    have here : (protocol hh K).cursor (freeze hh x) s = x := by
      rw [lab] at e
      exact Prod.ext rfl (by simpa [freeze, protocol, lab] using e)
    have inuse : ∀ a ∈ p ++ [x], (alphabet hh).mark a ≠ .idle := by
      intro a ha
      rcases List.mem_append.mp ha with m | m
      · rw [left a m]; decide
      · obtain rfl := List.eq_of_mem_singleton m
        simp [Alphabet.mark, lab, Mutable.mark]
    rw [← List.singleton_append (x := x), ← List.append_assoc] at first mid clear ⊢
    have chain := H.joined (uncut_pre mid)
      (fun bad => clear (bad.context [] q)) inuse
    rw [List.map_append, List.map_singleton] at chain
    have hf : ∀ a ∈ (p.map (freeze hh) ++ [freeze hh x]).head?, K.K.plan.first a := by
      cases p with
      | nil =>
        intro a ha
        obtain rfl : freeze hh x = a := Option.some.inj ha
        exact H.start x he (first x rfl) (inuse x (by simp))
      | cons a p =>
        intro y hy
        obtain rfl : freeze hh a = y := Option.some.inj hy
        exact H.start a (unary clear (by simp)) (first a rfl) (inuse a (by simp))
    have step := Spelling.cursor (protocol hh K) s (p.map (freeze hh)) (freeze hh x)
      q H.table hf chain
    have fly := wing_left K p
      (fun bad => clear (by simpa using bad.context [] (x :: q))) left
    have hz : q.map (release hh s) = q := map_self fun a ha =>
      idle_release (unary clear (by simp [ha])) (tail a ha) s
    rw [Protocol.partialWord, fly, here, ← List.map_singleton (f := freeze hh),
      ← List.map_append, commit] at step
    refine ⟨s, ?_⟩
    rw [List.map_append, hz]
    exact step

end Rules


private theorem put_idle (a : Raw.Rest h) :
    Raw.put hh (.idle a) = Raw.putIdle hh a := rfl
private theorem put_cursor (a : Raw.Datum h) (s : Bool) :
    Raw.put hh (.cursor a s) = (a.1,(alphabet hh).pack (.cursor a.2 s)) := rfl
private theorem put_head (a : Raw.Datum h) (s : Bool) (q : Control.Phase (Index h)) (r : Verifier.Bits) :
    Raw.put hh (.lock (.head a s q r)) = (a.1,(alphabet hh).pack (.head a.2 s q r)) := rfl
private theorem put_left (a : Raw.Datum h) :
    Raw.put hh (.lock (.left a)) = (a.1,(alphabet hh).pack (.left a.2)) := rfl
private theorem put_right (a : Raw.Datum h) :
    Raw.put hh (.lock (.right a)) = (a.1,(alphabet hh).pack (.right a.2)) := rfl

attribute [local simp] put_idle put_cursor put_head put_left put_right

theorem includes {E : Readout.Setup.Extra (Raw.Rest h) (Raw.Datum h) (Index h)}
    (geom : Raw.Positional K) (enabled : K.K.replace)
    (F : Relabel.Forward (K.table E) (checked M hh d monitor) (Raw.put hh)) :
    (protocol hh K).Includes (checked M hh d monitor) := by
  have H := F.includes (K.includes E)
  have side (s : Bool) : K.side s = s := by simp [Readout.Setup.side, enabled]
  constructor
  · intro a s hf
    simpa [Relabel.protocol, Readout.Setup.protocol, protocol, geom.read_eq, side,
      Raw.putIdle, Raw.read] using H.start a s hf
  · intro a b s join
    simpa [Relabel.protocol, Readout.Setup.protocol, protocol, geom.read_eq, side,
      Raw.putIdle, Raw.read] using H.take a b s join
  · intro a s hl
    simpa [Relabel.protocol, Readout.Setup.protocol, protocol, side] using H.enter a s hl
  · intro x y he join s
    have eq : (Relabel.protocol (Raw.put hh) K.protocol).embed s = (protocol hh K).embed s := by
      funext a
      cases a <;> simp [Protocol.embed, Relabel.protocol, Readout.Setup.protocol, protocol,
        side]
    simpa only [eq] using H.travel he join s
  · intro a q r hf s
    simpa [Relabel.protocol, Readout.Setup.protocol, protocol, side] using H.fault a q r hf s
  · intro _ a hl
    simpa [Relabel.protocol, Readout.Setup.protocol, protocol, side] using H.change enabled a hl
  · exact fun h => (h trivial).elim


private theorem make_region {P : Control.Plan (Raw.Datum h) (Index h)}
    {w : List (Raw.Datum h)} (length : 2 ≤ w.length)
    (start : ∀ a ∈ w.head?, P.first a) (finish : ∀ a ∈ w.getLast?, P.last a) :
    ∃ R : P.Region, w = R.body ++ [R.last] := by
  cases w with
  | nil => simp at length
  | cons a w =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨p,b,rfl⟩
    · simp at length
    · exact ⟨⟨a,p,b,start a rfl,finish b (by rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]; rfl)⟩, rfl⟩

private theorem locked {Q : Raw.Scheme h} (geom : Raw.Positional Q)
    {p q : List (Raw.Datum h)} {a : Raw.Datum h} {t : Control.Phase (Index h)} {r : Verifier.Bits}
    (R : Q.K.plan.Region)
    (eq : p ++ a :: q = R.body ++ [R.last])
    (chain : (p ++ a :: q).IsChain Q.join)
    (site : (∃ i l, t = .travel i l) ∨ Q.K.plan.last a) :
    R.Locked (Control.Plan.focus p.reverse a q t r) := by
  rcases site with ⟨i,l,rfl⟩ | last
  · exact .moving i l r _ a q (by simpa)
  · cases q with
    | nil =>
      have he := congrArg List.reverse eq
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq, List.reverse_inj] at he
      obtain ⟨rfl,rfl⟩ := he
      exact .stopped _ _
    | cons b q =>
      exact (geom.terminal a b chain.right_of_append.rel_head last).elim

namespace Rules

variable (H : Rules hh K M d monitor)

include H

theorem head {p q : List (Cell h)} {x b : Cell h}
    (first : ∀ a ∈ (p ++ x :: q).head?, (alphabet hh).layout.cut a)
    (mid : Uncut (alphabet hh).layout.cut (p ++ x :: q).tail)
    (final : (alphabet hh).layout.cut b)
    (clear : ¬(checked M hh d monitor).Exposed ((p ++ x :: q) ++ [b]))
    (left : ∀ a ∈ p, (alphabet hh).mark a = .left)
    (head : (alphabet hh).mark x = .head)
    (right : ∀ a ∈ q, (alphabet hh).mark a = .right)
    (length : 2 ≤ (p ++ x :: q).length) :
    ∃ s, Spelling (checked M hh d monitor) (p ++ x :: q)
      ((p ++ x :: q).map (release hh s)) := by
  have hc : ¬(checked M hh d monitor).Exposed (p ++ x :: q) :=
    fun bad => clear (bad.context [] [b])
  have active : ∀ a ∈ p ++ x :: q, (alphabet hh).mark a ≠ .idle := by
    intro a ha
    rcases List.mem_append.mp ha with m | m
    · rw [left a m]; decide
    · rcases List.mem_cons.mp m with rfl | m
      · rw [head]; decide
      · rw [right a m]; decide
  have chain := H.joined mid hc active
  have enter : ∀ a ∈ ((p ++ x :: q).map (freeze hh)).head?, K.K.plan.first a := by
    cases p with
    | nil =>
      intro a ha
      obtain rfl : freeze hh x = a := Option.some.inj ha
      exact H.start x (unary hc (by simp)) (first x rfl) (active x (by simp))
    | cons a p =>
      intro d hd
      obtain rfl : freeze hh a = d := Option.some.inj hd
      exact H.start a (unary hc (by simp)) (first a rfl) (active a (by simp))
  have exit : ∀ a ∈ ((p ++ x :: q).map (freeze hh)).getLast?, K.K.plan.last a := by
    have endCell (y : Cell h) (z : List (Cell h)) (eq : p ++ x :: q = z ++ [y])
        (mark : (alphabet hh).mark y = .head ∨ (alphabet hh).mark y = .right) :
        K.K.plan.last (freeze hh y) := by
      exact H.finish y b (unary clear (by simp [eq])) (unary clear (by simp))
        (fun bad => clear ⟨z,[y,b],[],by simp [eq],bad⟩) final mark
    rcases List.eq_nil_or_concat' q with rfl | ⟨q,y,rfl⟩
    · simpa using endCell x p rfl (Or.inl head)
    · rw [← List.cons_append, ← List.append_assoc, List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simpa using endCell y (p ++ x :: q) (by simp) (Or.inr (right y (by simp)))
  obtain ⟨R, eq⟩ := make_region (by simpa using length) enter exit
  have he : ¬(checked M hh d monitor).zero [x] := unary hc (by simp)
  have e := canonical he
  unfold Alphabet.mark at head
  cases lab : (alphabet hh).label x <;> simp [lab, Mutable.mark] at head
  case head a s t r =>
    have here : (protocol hh K).head (freeze hh x) s t r = x := by
      rw [lab] at e
      exact Prod.ext rfl (by simpa [freeze, protocol, lab] using e)
    have loc := H.position _ _ _ _ _ he lab
    rw [List.map_append, List.map_cons] at chain
    have lock := locked H.geom (r := r) R (by simpa only [List.map_append, List.map_cons] using eq)
      chain loc
    have spelling := Spelling.locked (protocol hh K) R s _ H.table
      (by rw [← eq, List.map_append, List.map_cons]; exact chain) lock
    have lp := wing_left K p (fun bad => hc (bad.context [] (x :: q))) left
    have rq := wing_right K q (fun bad => hc (by simpa using bad.context (p ++ [x]) [])) right
    rw [← eq, commit] at spelling
    refine ⟨s, ?_⟩
    have lp' : ((p.map (freeze hh)).map Control.Cell.left).map ((protocol hh K).embed s) = p := by
      rw [List.map_map]
      exact lp
    have rq' : ((q.map (freeze hh)).map Control.Cell.right).map ((protocol hh K).embed s) = q := by
      rw [List.map_map]
      exact rq
    rw [Control.Plan.focus, List.reverse_reverse, List.map_append, List.map_cons,
      lp', rq', Protocol.embed, here] at spelling
    exact spelling

end Rules


namespace Rules

variable (H : Rules hh K M d monitor)

include H

theorem spelling {a : Cell h} {p : List (Cell h)} {b : Cell h}
    (active : (alphabet hh).mark a ≠ .idle)
    (start : (alphabet hh).layout.cut a)
    (mid : Uncut (alphabet hh).layout.cut p)
    (final : (alphabet hh).layout.cut b)
    (clear : ¬(checked M hh d monitor).Exposed (a :: (p ++ [b])))
    (shape : Shape ((a :: p).map (alphabet hh).mark))
    (len : (a :: p).length = 2^h+1 ∨ (a :: p).length = 2 * (2^h+1)) :
    ∃ s, Spelling (checked M hh d monitor) (a :: p) ((a :: p).map (release hh s)) := by
  let A := alphabet hh
  have length : 2 ≤ (a :: p).length := by have := Nat.two_pow_pos h; omega
  have st : ∀ c ∈ (a :: p).head?, A.layout.cut c := by
    intro c hc
    obtain rfl : a = c := Option.some.inj hc
    exact start
  have middle : Uncut A.layout.cut (a :: p).tail := mid
  change ¬(checked M hh d monitor).Exposed ((a :: p) ++ [b]) at clear
  rcases shape with ⟨n,eq⟩ | ⟨i,j,eq⟩ | ⟨i,j,eq⟩
  · have h := List.mem_map_of_mem (f := A.mark) (List.mem_cons_self (a := a) (l := p))
    rw [eq] at h
    exact (active (List.mem_replicate.mp h).2).elim
  · obtain ⟨m,n,e,hm,hn⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x,q,rfl,hx,hq⟩ := List.map_eq_cons_iff.mp hn
    rw [e] at st middle clear ⊢
    exact H.cursor st middle (fun bad => clear (bad.context [] [b]))
      (fun c h => (List.mem_replicate.mp (hm ▸ List.mem_map_of_mem (f := A.mark) h)).2)
      hx (fun c h => (List.mem_replicate.mp (hq ▸ List.mem_map_of_mem (f := A.mark) h)).2)
  · obtain ⟨m,n,e,hm,hn⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x,q,rfl,hx,hq⟩ := List.map_eq_cons_iff.mp hn
    rw [e] at st middle clear length ⊢
    exact H.head st middle final clear
      (fun c h => (List.mem_replicate.mp (hm ▸ List.mem_map_of_mem (f := A.mark) h)).2)
      hx (fun c h => (List.mem_replicate.mp (hq ▸ List.mem_map_of_mem (f := A.mark) h)).2)
      length

/-- The non-idle case of the parsing obligation for the raw hierarchy. -/
theorem parse {a : Cell h} {p : List (Cell h)} {b : Cell h}
    (active : (alphabet hh).mark a ≠ .idle)
    (start : (alphabet hh).layout.cut a)
    (mid : Uncut (alphabet hh).layout.cut p)
    (final : (alphabet hh).layout.cut b)
    (clear : ¬(checked M hh d monitor).Exposed (a :: (p ++ [b])))
    (shape : Shape ((a :: p).map (alphabet hh).mark))
    (len : (a :: p).length = 2^h+1 ∨ (a :: p).length = 2 * (2^h+1))
    (gg : g = 2*h) :
    ∃ y, ∃ u : List (Cell g), Spelling (checked M hh d monitor) (a :: p) y ∧
      Blocks (spells (alphabet hh).tag) y u := by
  obtain ⟨s,h⟩ := H.spelling active start mid final clear shape len
  obtain ⟨u,enc⟩ := H.decode s start (fun bad => clear (bad.context [] [b])) len gg
  exact ⟨_,u,h,enc⟩

end Rules

end ShortGroups.Block.Parse
