import ShortGroups.Standard

/-!
Verification of the raw syntax checks and the conditions on one frozen
payload. The rank is its distance from the left end of the claimed region.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Input Label Transfer Readout Ownership

variable {h g : ℕ} {a b : Datum h}

theorem Join.positions (j : Join a b) :
    (b.2.pos.val = a.2.pos.val + 1 ∧ b.2.block = a.2.block) ∨
    (a.2.pos.val = 2^h ∧ b.2.pos.val = 0 ∧ a.2.block = false ∧ b.2.block = true) := by
  have ha := a.2.pos.isLt
  have hb := b.2.pos.isLt
  have r := j.rise
  cases h₁ : a.2.block <;> cases h₂ : b.2.block <;> simp [rank,h₁,h₂] at r ⊢ <;> try omega
  exact ⟨by omega, Fin.ext (show b.2.pos.val = 0 by omega)⟩

theorem Join.terminal (j : Join a b) : ¬ Last a := by
  rintro ⟨_,pos,part⟩
  rcases j.positions with ⟨next,_⟩ | ⟨_,_,p,q⟩
  · have := b.2.pos.isLt
    omega
  · have eq := j.right.second q
    exact Bool.false_ne_true (p.symm.trans (part.trans (j.arity.trans eq)))

theorem Join.positive (j : Join a b) : ¬ (b.2.block = false ∧ b.2.pos.val = 0) := by
  rintro ⟨part,pos⟩
  have r := j.rise
  simp [rank,part,pos] at r

variable (hh : 16 ≤ h) (P : Program h)

theorem positional : Positional (scheme P) where
  read_eq := rfl
  first _ h := h.2
  last _ h := h.2
  rise _ _ h := h.rise
  terminal _ _ h := h.terminal

def name : Letter h → Mutable h
  | .idle a => .idle a.2.1 a.2.2
  | .cursor a s => .cursor a.2 s
  | .lock (.left a) => .left a.2
  | .lock (.right a) => .right a.2
  | .lock (.head a s q r) => .head a.2 s q r

def coord (s : Bool) : Letter h → Rest h
  | .idle a => a
  | .cursor d _ | .lock (.left d) | .lock (.right d) | .lock (.head d _ _ _) => read s d

theorem packed (x : Letter h) : (put hh x).2 = (alphabet hh).pack (name x) := by
  cases x with
  | idle | cursor => rfl
  | lock a => cases a <;> rfl

theorem label (x : Letter h) : (alphabet hh).label (put hh x) = name x := by
  simp [Alphabet.label,packed,Alphabet.back]

theorem marked (x : Letter h) : mark hh x = (name x).mark :=
  congrArg Mutable.mark (label hh x)

theorem location (s : Bool) (x : Letter h) :
    (alphabet hh).layout.pos (put hh x) = (coord s x).2.1 := by
  rw [Alphabet.layout]
  simp only [label]
  cases x with
  | idle | cursor => rfl
  | lock a => cases a <;> rfl

theorem value (s : Bool) (x : Letter h) :
    ((alphabet hh).label (put hh x)).read s = (coord s x).2.2 := by
  rw [label]
  cases x with
  | idle | cursor => rfl
  | lock a => cases a <;> rfl

theorem frozen_data (x : Letter h) (s : Bool) : read s (frozen hh x) = coord s x := by
  simp only [frozen,Parse.freeze,label]
  cases x with
  | idle | cursor => rfl
  | lock a => cases a <;> rfl

theorem marked_cut {x : Letter h} (act : mark hh x ≠ .idle) :
    cut hh x ↔ (frozen hh x).2.block = false ∧ (frozen hh x).2.pos.val = 0 := by
  rw [marked] at act
  simp only [cut,Layout.cut,Alphabet.layout,label,frozen,Parse.freeze]
  cases x with
  | idle => exact (act rfl).elim
  | cursor a s => cases he : a.2.block <;> simp [name,Mutable.pos,part,he]
  | lock g =>
    cases g with
    | left a | right a | head a => cases he : a.2.block <;> simp [name,Mutable.pos,part,he]

theorem syntaxOK : Syntax hh (design hh P) where
  start x hx cut act := by
    have ux : Unary hh x := not_not.mp hx
    exact ⟨ux.2.1 act,(marked_cut hh act).mp cut⟩
  finish x y _ _ hxy := (show Pair hh x y from not_not.mp hxy).2.1
  inside x y _ _ hxy := (show Pair hh x y from not_not.mp hxy).2.2
  position x a s q r hx := (show Unary hh x from not_not.mp hx).2.2.1 a s q r
  pad x s hx act hi := by
    have good := (show Unary hh x from not_not.mp hx).2.1 act
    rw [location hh s, ← frozen_data hh] at hi
    rw [value hh, ← frozen_data hh]
    exact good.pad hi s

theorem faults : Faults hh (design hh P).ambient := by
  refine ⟨fun _ bad => Or.inr fun e => bad e.1, fun _ _ bad e => bad e.1, ?_⟩
  exact fun a i w hi h => Or.inr fun e => e.2.2.2 i w hi h


theorem idle_unary (a : Rest h) (pad : 200*h ≤ a.2.1.val → a.2.2 = false) :
    Unary hh (.idle a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Alphabet.unaryOK,packed,Alphabet.back,Alphabet.mark,label,name]
  · simp [marked,name]
  · simp [Placed,label,name]
  · intro i w hi he
    have e := (alphabet hh).pack.injective (congrArg Prod.snd he)
    obtain ⟨eq,hb⟩ := Mutable.idle.inj e
    rw [← eq] at hi
    exact Bool.false_ne_true ((pad hi).symm.trans hb)

theorem quiet : Quiet (design hh P).ambient := by
  constructor
  · intro i v h
    rcases h with ⟨_,_,_,he⟩ | he
    · cases he
    · exact he (idle_unary hh _ (fun _ => rfl))
  · intro i j v w hij
    change ¬¬Pair hh _ _
    apply not_not.mpr
    refine ⟨(alphabet hh).adjacent v w hij, ?_, ?_⟩
    · simp [Far,marked,name]
    · simp [marked,name]

variable {hh P}

theorem chain_data {w : List (Datum h)} {d : Datum h}
    (j : (w ++ [d]).IsChain Join) (last : Last d) :
    ∀ a ∈ w ++ [d], Good a ∧ a.2.mode = d.2.mode ∧ a.2.arity = d.2.arity := by
  induction w with
  | nil =>
    intro a ha
    obtain rfl := List.eq_of_mem_singleton ha
    exact ⟨last.1,rfl,rfl⟩
  | cons a w ih =>
    have step := ih j.tail
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · obtain ⟨c,q,e⟩ := List.exists_cons_of_ne_nil
        (show w ++ [d] ≠ [] by simp)
      rw [List.cons_append, e] at j
      have link := j.rel_head
      have h := step c (by rw [e]; simp)
      exact ⟨link.left,link.mode.trans h.2.1,link.arity.trans h.2.2⟩
    · exact step b m

/-- Only the truth conditions on the verified higher-level rules
remain. The indexing and slot placement checks are independent of them. -/
structure Sound (hh : 16 ≤ h) (P : Program h) (U : Table (Cell g)) : Prop where
  move : ∀ (R : (plan P).Region) u v, (R.body ++ [R.last]).IsChain Join →
    Verifier.Valid ((schedule h).map R.clause) → ¬zero R.last →
    Modes.region (spell hh) (Modes.data (scheme P) R false) u →
    Modes.region (spell hh) (Modes.data (scheme P) R true) v → U.replace u v
  kill : ∀ (R : (plan P).Region) u, (R.body ++ [R.last]).IsChain Join →
    Verifier.Valid ((schedule h).map R.clause) → zero R.last →
    Modes.region (spell hh) (Modes.data (scheme P) R false) u → U.zero u

theorem slots {U : Table (Cell g)} (gg : g = 2*h) (sound : Sound hh P U) :
    Slots hh (scheme P) U zero where
  switches := trivial
  stop _ h := h.1
  equal R j hz a ha := by
    obtain ⟨good,mode,_⟩ := chain_data j hz.1 a ha
    exact good.equal (mode.trans hz.2)
  pad R j a ha hi := by
    obtain ⟨good,_⟩ := chain_data j R.finish a ha
    exact good.pad (by omega)
  move := sound.move
  kill := sound.kill

end ShortGroups.Raw.Standard
