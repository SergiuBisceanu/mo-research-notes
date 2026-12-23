import ShortGroups.Geometry

/-!
The actual one- and two-letter rules on bit strings, given the program
specifying tests and the remaining format checks. Registers, slots,
windows and block positions are present in the alphabet. A replacement
is written in the table only on the canonical representations.
-/

namespace ShortGroups.Raw
open Block Input Label Transfer Readout Control
noncomputable section

abbrev Extra (h : ℕ) := Setup.Extra (Rest h) (Datum h) (Index h)
variable {h : ℕ} (hh : 16 ≤ h) {Q : Scheme h} {E : Extra h}

def materialize (T : Table (Letter h)) : Tests h where
  move x y := ∃ a b, x = a.map (put hh) ∧ y = b.map (put hh) ∧ T.replace a b
  bad x := ∃ a, x = a.map (put hh) ∧ T.zero a

def law (x y : List (Letter h)) :=
  (x.map (put hh)).map Block.view = (y.map (put hh)).map Block.view ∧
  mayStart (alphabet hh).tag (x.map (put hh)) ∧ mayStart (alphabet hh).tag (y.map (put hh))

theorem law.reverse {x y : List (Letter h)} (e : law hh x y) : law hh y x :=
  ⟨e.1.symm,e.2.2,e.2.1⟩

private theorem marked {a : Block.Cell h} {w : List (Block.Cell h)}
    (e : (alphabet hh).mark a ≠ .idle) : mayStart (alphabet hh).tag (a :: w) := by
  intro i v t he
  obtain rfl := (List.cons.inj he).1
  exact e (by simp [Alphabet.mark,Alphabet.read_idle])

private theorem locked {a : Glyph (Datum h) (Index h)} {w : List (Letter h)} :
    mayStart (alphabet hh).tag ((Readout.Symbol.lock a :: w).map (put hh)) := by
  apply marked
  cases a <;> simp [put,Alphabet.mark,Alphabet.label,Alphabet.back,Mutable.mark]

private theorem cursored {a : Datum h} {s : Bool} {w : List (Letter h)} :
    mayStart (alphabet hh).tag ((Readout.Symbol.cursor a s :: w).map (put hh)) := by
  apply marked
  simp [put,Alphabet.mark,Alphabet.label,Alphabet.back,Mutable.mark]

private theorem observe (w : Window h) (bits : Block.Bits h) :
    Block.view (w,bits) = fun i => if z : i < h then w ⟨i,z⟩ else none := rfl

private theorem swept {x y : List (Control.Cell (Datum h) (Index h))} (s : Bool)
    (e : Q.K.plan.Local x y) :
    law hh ((x.map (Glyph.put s)).map Readout.Symbol.lock)
      ((y.map (Glyph.put s)).map Readout.Symbol.lock) := by
  cases e <;> refine ⟨?_,locked hh,locked hh⟩ <;>
    simp only [List.map_cons,List.map_nil,Glyph.put,put,observe]

theorem step_law (spec : Positional Q) {x y : List (Letter h)} (e : Q.Op x y) : law hh x y := by
  cases e with
  | start a s _ hf =>
    rw [spec.read_eq]
    refine ⟨rfl,?_,cursored hh⟩
    intro i v t he
    have eq := congrArg Prod.snd (List.cons.inj he).1
    have z := (Mutable.idle.inj ((alphabet hh).pack.injective eq)).1
    have val := congrArg Fin.val z
    have := (spec.first a hf).2
    change a.2.pos.val = i.val+1 at val
    omega
  | take a b s _ _ =>
    rw [spec.read_eq]
    exact ⟨rfl,cursored hh,locked hh⟩
  | enter => exact ⟨rfl,cursored hh,locked hh⟩
  | check h _ =>
    cases h with
    | switch => exact ⟨rfl,locked hh,locked hh⟩
    | control s _ h =>
      rcases h with m | m
      · exact swept hh (Q := Q) s m
      · exact (swept hh (Q := Q) s m).reverse

def Faults (E : Extra h) :=
  (∀ a, ¬ (alphabet hh).unaryOK (put hh a) → E.unary a) ∧
  (∀ a b, ¬ (alphabet hh).pairOK (put hh a) (put hh b) → E.pair a b) ∧
  (∀ a (i : Place h) (w : Window h), 200*h ≤ i.val →
    put hh a = (w,(alphabet hh).tag i true) → E.unary a)

def Quiet (E : Extra h) :=
  (∀ i (v : ℕ → Sign), ¬ E.unary (.idle (fun r => v r.val,index i,false))) ∧
  (∀ (i j : Fin (2^h-1)) (v w : ℕ → Sign), j.val = i.val+1 →
    ¬ E.pair (.idle (fun r => v r.val,index i,false)) (.idle (fun r => w r.val,index j,false)))


variable {M : Machine} {monitor : Prop} {x y : List (Letter h)}

abbrev raw (M : Machine) (hh : 16 ≤ h) (Q : Scheme h) (E : Extra h) (monitor : Prop) :=
  checked M hh (materialize hh (Q.table E)) monitor

theorem emit (spec : Positional Q) (e : (Q.table E).replace x y) :
    (raw M hh Q E monitor).replace (x.map (put hh)) (y.map (put hh)) := by
  obtain ⟨xl,xu,_⟩ := (Q.table E).size e
  have v : law hh x y := e.elim (step_law hh spec) (fun h => (step_law hh spec h).reverse)
  exact ⟨Or.inl ⟨x,y,rfl,rfl,e⟩,v.1,by simpa,by simpa,v.2⟩

private theorem quiet_one (hq : Quiet E) (i : Fin (2^h-1)) (v : ℕ → Sign) :
    ¬ (Q.table E).zero [.idle (fun r => v r.val,index i,false)] := by
  rintro (⟨a,he,_⟩|⟨_,he,bad⟩|⟨_,_,he,_⟩)
  · cases a <;> simp at he
  · obtain rfl := (List.cons.inj he).1
    exact hq.1 _ _ bad
  · simp at he

private theorem quiet_pair (hq : Quiet E) (i j : Fin (2^h-1)) (v w : ℕ → Sign)
    (hj : j.val = i.val + 1) :
    ¬ (Q.table E).zero [.idle (fun r => v r.val,index i,false),.idle (fun r => w r.val,index j,false)] := by
  rintro (⟨a,he,_⟩|⟨_,he,_⟩|⟨_,_,he,bad⟩)
  · cases a <;> simp at he
  · simp at he
  · simp only [List.cons.injEq,and_true] at he
    obtain ⟨rfl,rfl⟩ := he
    exact hq.2 _ _ _ _ hj bad

theorem emit_zero (hq : Quiet E) (e : (Q.table E).zero x) :
    (raw M hh Q E monitor).zero (x.map (put hh)) := by
  refine Or.inl ⟨Or.inl (Or.inl ⟨x,rfl,e⟩),?_,by simpa using (Q.table E).zero_size e⟩
  have inj := List.map_injective_iff.mpr (put_injective hh)
  rintro (⟨i,v,he⟩|⟨i,j,v,w,hj,he⟩)
  · have eq : x = [.idle (fun r => v r.val,index i,false)] := inj he
    exact quiet_one (Q := Q) hq i v (eq ▸ e)
  · have eq : x = [.idle (fun r => v r.val,index i,false),.idle (fun r => w r.val,index j,false)] := inj he
    exact quiet_pair (Q := Q) hq i j v w hj (eq ▸ e)

theorem read_back {z : List (Block.Cell h)}
    (e : (raw M hh Q E monitor).replace (x.map (put hh)) z) :
    ∃ b, z = b.map (put hh) ∧ (Q.table E).replace x b := by
  have inj := List.map_injective_iff.mpr (put_injective hh)
  rcases e.1 with ⟨a,b,ea,eb,t⟩|⟨a,b,ea,eb,t⟩
  · obtain rfl := inj ea
    exact ⟨b,eb,t⟩
  · obtain rfl := inj eb
    exact ⟨a,ea,(Q.table E).reverse t⟩

theorem back_zero (f : Faults hh E)
    (e : (raw M hh Q E monitor).zero (x.map (put hh)))
    (no : ¬ ∃ a, x.map (put hh) = [a] ∧ monitor ∧
        Sampling.Trigger (byTime (run M) h) none h (Block.view a)) :
    (Q.table E).zero x := by
  have inj := List.map_injective_iff.mpr (put_injective hh)
  rcases (e.resolve_right no).1 with (⟨a,ea,t⟩|⟨i,w,hi,he⟩)|⟨a,ea,t⟩|⟨a,b,ea,t⟩
  · exact inj ea ▸ t
  · obtain ⟨a,rfl,ha⟩ := List.map_eq_singleton_iff.mp he
    exact Or.inr (Or.inl ⟨_,rfl,f.2.2 _ _ _ hi ha⟩)
  · obtain ⟨b,rfl,hb⟩ := List.map_eq_singleton_iff.mp ea
    exact Or.inr (Or.inl ⟨_,rfl,f.1 b (by rwa [hb])⟩)
  · cases x with
    | nil => contradiction
    | cons c x =>
      obtain ⟨rfl,he⟩ := List.cons.inj ea
      obtain ⟨b,rfl,hb⟩ := List.map_eq_singleton_iff.mp he
      exact Or.inr (Or.inr ⟨_,_,rfl,f.2.1 c b (by rwa [hb])⟩)

end
end ShortGroups.Raw
