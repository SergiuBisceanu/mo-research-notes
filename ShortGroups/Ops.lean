import ShortGroups.Fields

/-!
Explicit predicates for the one-cell and two-cell changes. The two
orientations are added only after enumerating the elementary cases.
The sole two-cell operation which uses an addressed bit is a sweep.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Control Verifier Readout
noncomputable section

variable {h : ℕ} (P : Program h)

def Turn (a : Datum h) (q t : Phase (Index h)) (r : Verifier.Bits) : Prop :=
  let i := idx q
  (q = .joint (some i) ∧ t = .travel i .readOut ∧ Last a) ∨
  (q = .travel i .readOut ∧ t = .travel i .readBack ∧ First a) ∨
  (q = .travel i .readBack ∧ t = .before i ∧ Last a) ∨
  (q = .before i ∧ t = .after i ∧ Last a ∧ P.test i r = true) ∨
  (q = .after i ∧ t = .travel i .undoOut ∧ Last a) ∨
  (q = .travel i .undoOut ∧ t = .travel i .undoBack ∧ First a) ∨
  (q = .travel i .undoBack ∧ t = .exit i ∧ Last a) ∨
  (q = .exit i ∧ t = .joint ((plan P).next i) ∧ Last a ∧ r = blank)

def Single (w : Window h) (m n : Mutable h) : Prop :=
  (tag m = 0 ∧ tag n = 2 ∧ (base m).pos = (base n).pos ∧
    (base m).bits false = (base n).bits (side n) ∧ First (w,base n)) ∨
  (tag m = 2 ∧ tag n = 3 ∧ base m = base n ∧ side m = side n ∧
    phase n = .joint (schedule h).head? ∧ reg n = blank ∧ Last (w,base m)) ∨
  (tag m = 3 ∧ tag n = 3 ∧ base m = base n ∧ reg m = reg n ∧
    ((side m = side n ∧ Turn P (w,base m) (phase m) (phase n) (reg m)) ∨
    (side n = !(side m) ∧ phase m = .joint none ∧ phase n = .joint none ∧
      reg m = blank ∧ Last (w,base m))))

def Double (w z : Window h) (m n a b : Mutable h) : Prop :=
  (tag m = 2 ∧ tag n = 0 ∧ tag a = 1 ∧ tag b = 2 ∧ base m = base a ∧
    (base n).pos = (base b).pos ∧ (base n).bits false = (base b).bits (side m) ∧
    side m = side b ∧ Join (w,base m) (z,base b)) ∨
  (tag m = 1 ∧ tag n = 3 ∧ tag a = 3 ∧ tag b = 4 ∧ base m = base a ∧ base n = base b ∧
    side n = side a ∧ phase n = phase a ∧ Join (w,base m) (z,base n) ∧
    ∃ l, phase n = .travel (index n) l ∧
      reg a = toggle ((plan P).change (index n) l (w,base m)) (reg n))

def Simple : List (Letter h) → List (Letter h) → Prop
  | [x],[y] => Single P (coord false x).1 (name x) (name y)
  | [x,y],[a,b] => Double P (coord false x).1 (coord false y).1 (name x) (name y)
      (name a) (name b)
  | _,_ => False

private theorem turns {a : Datum h} {q t : Phase (Index h)} {r : Verifier.Bits}
    (ht : Turn P a q t r) :
    (plan P).Local [.head a q r] [.head a t r] := by
  generalize he : idx q = i at ht
  unfold Turn at ht
  rw [he] at ht
  rcases ht with ⟨rfl,rfl,hl⟩|⟨rfl,rfl,hf⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl,ok⟩|
    ⟨rfl,rfl,hl⟩|⟨rfl,rfl,hf⟩|⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl,rfl⟩
  · exact .read _ _ _ hl
  · exact .readTurn _ _ _ hf
  · exact .before _ _ _ hl
  · exact .cross _ _ _ hl ok
  · exact .undo _ _ _ hl
  · exact .undoTurn _ _ _ hf
  · exact .exit _ _ _ hl
  · exact .advance _ _ hl

private theorem basic {x y : List (Control.Cell (Datum h) (Index h))}
    (e : (plan P).Local x y) (s : Bool)
    (j : (x.map Control.Plan.payload).IsChain Join) :
    Simple P ((x.map (Glyph.put s)).map Symbol.lock)
      ((y.map (Glyph.put s)).map Symbol.lock) := by
  cases e with
  | move a b i l r =>
    exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,j.rel_head,l,rfl,rfl⟩
  | _ =>
    right; right
    refine ⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,?_⟩⟩
    simp [Turn,phase,name,reg,base,idx,Glyph.put,coord,read]
    first | assumption | exact ⟨by assumption,by assumption⟩

theorem simple_of_op {x y : List (Letter h)} (e : (scheme P).Op x y) :
    Simple P x y ∨ Simple P y x := by
  cases e with
  | start a s _ hf => exact Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,hf⟩)
  | take a b s _ hj => exact Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hj⟩)
  | enter a s _ hl => exact Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,hl⟩))
  | check e j =>
    cases e with
    | switch a s _ hl =>
      exact Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,Or.inr ⟨rfl,rfl,rfl,rfl,hl⟩⟩))
    | control s _ e =>
      rw [Glyph.strip] at j
      rcases e with e | e
      · exact Or.inl (basic P e s j)
      · exact Or.inr (basic P e s (by cases e <;> exact j))

private theorem unpack_idle (w : Window h) {m : Mutable h} (e : tag m = 0) :
    ofMutable w m = .idle (w,(base m).pos,(base m).bits false) := by
  cases m <;> first | rfl | cases e

private theorem unpack_left (w : Window h) {m : Mutable h} (e : tag m = 1) :
    ofMutable w m = .lock (.left (w,base m)) := by
  cases m <;> first | rfl | cases e

private theorem unpack_cursor (w : Window h) {m : Mutable h} (e : tag m = 2) :
    ofMutable w m = .cursor (w,base m) (side m) := by
  cases m <;> first | rfl | cases e

private theorem unpack_head (w : Window h) {m : Mutable h} (e : tag m = 3) :
    ofMutable w m = .lock (.head (w,base m) (side m) (phase m) (reg m)) := by
  cases m <;> first | rfl | cases e

private theorem unpack_right (w : Window h) {m : Mutable h} (e : tag m = 4) :
    ofMutable w m = .lock (.right (w,base m)) := by
  cases m <;> first | rfl | cases e

theorem single_op {w : Window h} {m n : Mutable h} (e : Single P w m n) :
    (scheme P).Op [ofMutable w m] [ofMutable w n] := by
  have allowed (s : Bool) : (scheme P).K.Allowed s := Or.inr trivial
  rcases e with ⟨x,y,pos,bit,hf⟩ | ⟨x,y,a,s,q,r,hl⟩ | ⟨x,y,a,r,h⟩
  · rw [unpack_idle w x,unpack_cursor w y,pos,bit]
    exact .start _ _ (allowed _) hf
  · rw [unpack_cursor w x,unpack_head w y,← a,← s,q,r]
    exact .enter _ _ (allowed _) hl
  · rw [unpack_head w x,unpack_head w y,← a,← r]
    rcases h with ⟨s,t⟩|⟨s,q,t,v,hl⟩
    · rw [← s]
      exact .check (.control _ (allowed _) (Or.inl (turns P t))) (.singleton _)
    · rw [s,q,t,v]
      exact .check (.switch _ _ trivial hl) (.singleton _)

theorem double_op {w z : Window h} {m n a b : Mutable h} (e : Double P w z m n a b) :
    (scheme P).Op [ofMutable w m,ofMutable z n] [ofMutable w a,ofMutable z b] := by
  have allowed (s : Bool) : (scheme P).K.Allowed s := Or.inr trivial
  rcases e with ⟨x,y,u,v,p,pos,bit,s,j⟩ | ⟨x,y,u,v,p,t,s,q,j,l,eq,r⟩
  · rw [unpack_cursor w x,unpack_idle z y,unpack_left w u,unpack_cursor z v,
      ← p,pos,bit,← s]
    exact .take _ _ _ (allowed _) j
  · rw [unpack_left w x,unpack_head z y,unpack_head w u,unpack_right z v,
      ← p,← t,← s,← q,eq,r]
    exact .check (.control _ (allowed _) (Or.inl (.move _ _ _ _ _)))
      (.cons_cons j (.singleton _))

variable (hh : 16 ≤ h) (M : Machine)

theorem canonical_put (a : Letter h) : canonical hh (put hh a) := by
  rw [canonical,label,packed]

theorem put_recover {x : Block.Cell h} (e : canonical hh x) :
    put hh (recover hh x) = x := by rw [recover,put_ofMutable,e]

private theorem decoded {x y : List (Block.Cell h)}
    (e : (checked M hh ((design hh P).tests hh) False).replace x y) :
    (∀ a ∈ x, canonical hh a) ∧ (∀ b ∈ y, canonical hh b) ∧
    ((scheme P).Op (x.map (recover hh)) (y.map (recover hh)) ∨
     (scheme P).Op (y.map (recover hh)) (x.map (recover hh))) := by
  have canon (w : List (Letter h)) : ∀ a ∈ w.map (put hh), canonical hh a := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact canonical_put hh v
  have back (w : List (Letter h)) : (w.map (put hh)).map (recover hh) = w :=
    by simp [List.map_map,Function.comp_def,recover_put]
  rcases e.1 with ⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩
  · rw [back,back]
    exact ⟨canon _,canon _,h⟩
  · rw [back,back]
    exact ⟨canon _,canon _,Or.symm h⟩

private theorem get_name (a : Block.Cell h) :
    name (recover hh a) = (alphabet hh).label a := by
  unfold recover
  cases (alphabet hh).label a <;> rfl

private theorem get_window (a : Block.Cell h) :
    (coord false (recover hh a)).1 = a.1 := by
  unfold recover
  cases (alphabet hh).label a <;> rfl

theorem replace_single {x y : Block.Cell h} (same : x.1 = y.1) :
    (checked M hh ((design hh P).tests hh) False).replace [x] [y] ↔
      canonical hh x ∧ canonical hh y ∧
        (Single P x.1 ((alphabet hh).label x) ((alphabet hh).label y) ∨
          Single P y.1 ((alphabet hh).label y) ((alphabet hh).label x)) := by
  constructor
  · intro e
    obtain ⟨a,b,h⟩ := decoded P hh M e
    refine ⟨a _ (by simp),b _ (by simp),?_⟩
    have v := h.elim (simple_of_op P) (fun k => (simple_of_op P k).symm)
    simpa only [List.map_singleton,Simple,get_name,get_window] using v
  · rintro ⟨a,b,h⟩
    have op : (design hh P).rules.replace [recover hh x] [recover hh y] := by
      unfold recover
      rcases h with h|h
      · rw [← same]
        exact Or.inl (single_op P h)
      · rw [same]
        exact Or.inr (single_op P h)
    simpa only [List.map_singleton,put_recover hh a,put_recover hh b] using
      emit hh (M := M) (monitor := False) (positional P) op

theorem replace_double {x y a b : Block.Cell h} (one : x.1 = a.1) (two : y.1 = b.1) :
    (checked M hh ((design hh P).tests hh) False).replace [x,y] [a,b] ↔
      canonical hh x ∧ canonical hh y ∧ canonical hh a ∧ canonical hh b ∧
        (Double P x.1 y.1 ((alphabet hh).label x) ((alphabet hh).label y)
          ((alphabet hh).label a) ((alphabet hh).label b) ∨
        Double P a.1 b.1 ((alphabet hh).label a) ((alphabet hh).label b)
          ((alphabet hh).label x) ((alphabet hh).label y)) := by
  constructor
  · intro e
    obtain ⟨l,r,h⟩ := decoded P hh M e
    refine ⟨l _ (by simp),l _ (by simp),r _ (by simp),r _ (by simp),?_⟩
    have v := h.elim (simple_of_op P) (fun k => (simple_of_op P k).symm)
    simpa only [List.map_cons,List.map_nil,Simple,get_name,get_window] using v
  · rintro ⟨hx,hy,ha,hb,h⟩
    have op : (design hh P).rules.replace
        [recover hh x,recover hh y] [recover hh a,recover hh b] := by
      unfold recover
      rcases h with h|h
      · rw [← one,← two]
        exact Or.inl (double_op P h)
      · rw [one,two]
        exact Or.inr (double_op P h)
    simpa only [List.map_cons,List.map_nil,put_recover hh hx,put_recover hh hy,
      put_recover hh ha,put_recover hh hb] using
      emit hh (M := M) (monitor := False) (positional P) op

end
end ShortGroups.Raw.Standard.Fields
