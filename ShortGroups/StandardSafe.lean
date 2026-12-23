import ShortGroups.StandardSyntax

/-!
Preservation of all auxiliary syntax tests. There are three separate
facts to check. The selected data occupy complete cycles of positions.
The marks have the required order. Each joined marked edge carries
compatible frozen payloads. The same conditions also control exterior
edges between neighbouring tiles.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Input Label Transfer Readout Ownership

variable {h g : ℕ} {hh : 16 ≤ h} {P : Program h}
    {U : Table (Cell g)} {x y : Letter h} {w : List (Letter h)} {u : List (Cell g)}

def Follows (a b : Rest h) :=
  b.2.1.val = a.2.1.val + 1 ∨ (a.2.1.val = 2^h ∧ b.2.1.val = 0)

structure Regular (z : List (Rest h)) : Prop where
  pad : ∀ a ∈ z, 200*h ≤ a.2.1.val → a.2.2 = false
  first : ∀ a ∈ z.head?, a.2.1.val = 0
  last : ∀ a ∈ z.getLast?, a.2.1.val = 2^h
  links : z.IsChain Follows

theorem spell_regular {z : List (Rest h)} {b : Cell g} (gg : g = 2*h)
    (e : spell hh z b) : Regular z := by
  have len := spell_size hh e
  constructor
  · intro a ha hi
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
    have ep := spell_pos hh e
    obtain ⟨d,eq,_⟩ := e
    rw [List.map_append, List.map_cons] at eq
    have field := List.getElem_of_eq (i := (p.map (putIdle hh)).length) eq (by simp)
    rw [List.getElem_append_right le_rfl, List.getElem_ofFn] at field
    simp only [Nat.sub_self, List.getElem_cons_zero] at field
    have same := (alphabet hh).pack.injective (congrArg Prod.snd field)
    have bit := (Mutable.idle.inj same).2
    simpa [slot, show ¬p.length < 100*g by omega] using bit
  · intro a ha
    obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp ha
    exact spell_pos (p := []) hh e
  · intro a ha
    rcases List.eq_nil_or_concat' z with rfl | ⟨p,d,rfl⟩
    · simp at ha
    obtain rfl : d = a := by simpa using ha
    have ep := spell_pos hh e
    rw [List.length_append, List.length_singleton] at len
    omega
  · rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    rintro a b p q rfl
    have ha := spell_pos hh e
    have hb := spell_pos (p := p ++ [a]) (a := b) (q := q) hh (by simpa using e)
    exact Or.inl (by simpa [ha] using hb)

theorem Regular.append {v z : List (Rest h)} (hv : Regular v) (hz : Regular z) :
    Regular (v ++ z) := by
  constructor
  · intro a ha
    exact (List.mem_append.mp ha).elim (hv.pad a) (hz.pad a)
  · intro a ha
    cases v with
    | nil => exact hz.first a ha
    | cons => exact hv.first a ha
  · intro a ha
    by_cases h : z = []
    · subst z
      exact hv.last a (by simpa using ha)
    · rw [List.getLast?_append_of_ne_nil _ h] at ha
      exact hz.last a ha
  · exact hv.links.append hz.links (fun a ha b hb => Or.inr ⟨hv.last a ha,hz.first b hb⟩)

theorem blocks_regular {z : List (Rest h)} (gg : g = 2*h)
    (e : Blocks (spell hh) z u) : Regular z := by
  induction e with
  | nil => exact ⟨by simp, by simp, by simp, .nil⟩
  | cons h _ ih => exact (spell_regular gg h).append ih

variable (hh : 16 ≤ h)

/-- The conditions on each pair of internal marks, with the frozen
data joined precisely when both ends are marked. -/
def Link (x y : Letter h) :=
  Inside (mark hh x) (mark hh y) ∧
  (mark hh x ≠ .idle → mark hh y ≠ .idle → Join (frozen hh x) (frozen hh y))

structure Form (w : List (Letter h)) : Prop where
  cells : ∀ x ∈ w, (mark hh x ≠ .idle → Good (frozen hh x)) ∧ Placed hh x
  first : ∀ x ∈ w.head?, mark hh x ≠ .right ∧ (mark hh x ≠ .idle → First (frozen hh x))
  last : ∀ x ∈ w.getLast?, mark hh x ≠ .left ∧ (Far (mark hh x) → Last (frozen hh x))
  links : w.IsChain (Link hh)

variable {hh}

theorem part_marked (hx : mark hh x ≠ .idle) :
    (alphabet hh).layout.part (put hh x) =
      if (frozen hh x).2.block then .second else .first := by
  rw [marked] at hx
  simp only [Alphabet.layout, label, frozen, Parse.freeze]
  cases x with
  | idle => exact (hx rfl).elim
  | cursor => rfl
  | lock g => cases g <;> rfl

theorem part_idle (hx : mark hh x = .idle) :
    (alphabet hh).layout.part (put hh x) = .idle := by
  rw [marked] at hx
  simp only [Alphabet.layout, label]
  cases x with
  | idle => rfl
  | cursor => cases hx
  | lock g => cases g <;> cases hx

theorem Link.follows (e : Link hh x y) (hy : mark hh y ≠ .idle) :
    Join (frozen hh x) (frozen hh y) := by
  apply e.2 _ hy
  intro hx
  have i := e.1
  rw [hx] at i
  exact hy i

theorem Link.pair (e : Link hh x y) {s : Bool} (i : Follows (coord s x) (coord s y)) :
    Pair hh x y := by
  by_cases hy : mark hh y = .idle
  · have py := part_idle hy
    have mx : mark hh x = .idle ∨ mark hh x = .cursor := by
      have m := e.1
      rw [hy] at m
      cases he : mark hh x <;> simp [he,Inside] at m ⊢
    have nl : mark hh x ≠ .left := by rcases mx with h | h <;> rw [h] <;> decide
    refine ⟨⟨?_,fun _ => nl,fun _ => e.1⟩, ?_, ?_⟩
    · unfold Layout.Fits
      rw [location hh s, location hh s, py]
      rcases i with hx | ⟨hx,hz⟩
      · exact Or.inl ⟨hx,Or.inr rfl⟩
      · exact Or.inr ⟨by omega,hz,fun h => by cases h⟩
    · intro _ far
      rcases mx with h | h <;> simp [Far,h] at far
    · intro _ _ bad
      exact (bad hy).elim
  · have j := e.follows hy
    have hx : mark hh x ≠ .idle := by
      intro hx
      have m := e.1
      rw [hx] at m
      exact hy m
    have nc : ¬cut hh y := fun c => j.positive ((marked_cut hh hy).mp c)
    refine ⟨⟨?_,fun c => (nc c).elim,fun _ => e.1⟩, fun c => (nc c).elim, fun _ _ _ => j⟩
    unfold Layout.Fits
    rw [location hh s, location hh s, ← frozen_data hh, ← frozen_data hh,
      part_marked hx, part_marked hy]
    rcases j.positions with ⟨step,same⟩ | ⟨last,first,left,right⟩
    · exact Or.inl ⟨step,Or.inl (by rw [same])⟩
    · exact Or.inr ⟨congrArg (· + 1) last,first,fun _ => by simp [left]⟩


structure Valid (hh : 16 ≤ h) (w : List (Letter h)) : Prop where
  form : Form hh w
  regular : ∃ s, Regular (w.map (coord s))

namespace Valid

theorem unary (v : Valid hh w) (hx : x ∈ w) : Unary hh x := by
  obtain ⟨good,place⟩ := v.form.cells x hx
  refine ⟨⟨by simp [packed,Alphabet.back],?_⟩,good,place,?_⟩
  · intro c right
    change mark hh x = .right at right
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hx
    rcases List.eq_nil_or_concat' p with rfl | ⟨p,d,rfl⟩
    · exact (v.form.first x rfl).1 right
    · have h := v.form.links
      rw [List.append_assoc,List.singleton_append] at h
      have j := h.right_of_append.rel_head.follows (show mark hh x ≠ .idle by rw [right]; decide)
      exact j.positive ((marked_cut hh (by rw [right]; decide)).mp c)
  · intro i w' hi e
    obtain ⟨s,r⟩ := v.regular
    have pos := location hh s x
    have val := value hh s x
    rw [e] at pos val
    simp [Alphabet.layout,Alphabet.label,Alphabet.tag,Alphabet.back] at pos val
    have pad := r.pad (coord s x) (List.mem_map_of_mem hx) (by rwa [← pos])
    exact Bool.false_ne_true (pad.symm.trans val)

theorem pairs (v : Valid hh w) : w.IsChain (Pair hh) := by
  obtain ⟨s,r⟩ := v.regular
  have step := (List.isChain_map _).mp r.links
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b p q e
  exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp v.form.links e).pair
    (List.isChain_iff_forall_rel_of_append_cons_cons.mp step e)

theorem exterior {v z : List (Letter h)}
    (l : Valid hh (v ++ [x])) (r : Valid hh (y :: z)) : Pair hh x y := by
  obtain ⟨s,ls⟩ := l.regular
  obtain ⟨t,rt⟩ := r.regular
  have lx := l.form.last x (by simp)
  have fy := r.form.first y rfl
  have last : ((alphabet hh).layout.pos (put hh x)).val = 2^h := by
    rw [location hh s]
    exact ls.last _ (by simp)
  have first : ((alphabet hh).layout.pos (put hh y)).val = 0 := by
    rw [location hh t]
    exact rt.first _ rfl
  have cy : cut hh y := by
    by_cases active : mark hh y = .idle
    · exact ⟨first,by rw [part_idle active]; decide⟩
    · exact (marked_cut hh active).mpr (fy.2 active).2
  exact ⟨⟨Or.inr ⟨congrArg (· + 1) last,first,fun he => (cy.2 he).elim⟩,
    fun _ => lx.1,fun nc => (nc cy).elim⟩,fun _ => lx.2,fun nc => (nc cy).elim⟩

end Valid

theorem plain_form (hh : 16 ≤ h) (z : List (Rest h)) :
    Form hh (Cursor.plain z) := by
  have idle {a : Letter h} (m : a ∈ Cursor.plain z) : mark hh a = .idle ∧ Placed hh a := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
    simp [marked,Placed,label,name]
  constructor
  · exact fun _ hx => ⟨fun h => (h (idle hx).1).elim,(idle hx).2⟩
  · intro a ha
    rw [(idle (List.mem_of_mem_head? ha)).1]
    simp
  · intro a ha
    rw [(idle (List.mem_of_mem_getLast? ha)).1]
    simp [Far]
  · apply (List.isChain_isInfix _).imp_of_mem_imp
    intro a b ha hb _
    simp [Link,(idle ha).1,(idle hb).1,Inside]


private theorem all_good {v : List (Datum h)} (chain : v.IsChain Join)
    (start : ∀ a ∈ v.head?, First a) : ∀ a ∈ v, Good a := by
  intro a ha
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ha
  rcases List.eq_nil_or_concat' p with rfl | ⟨p,b,rfl⟩
  · exact (start a rfl).1
  · rw [List.append_assoc,List.singleton_append] at chain
    exact chain.right_of_append.rel_head.right

private theorem active_form
    (start : ∀ a ∈ (w.map (frozen hh)).head?, First a)
    (chain : (w.map (frozen hh)).IsChain Join)
    (phase : ∀ x ∈ w, Placed hh x)
    (beginning : ∀ x ∈ w.head?, mark hh x ≠ .right)
    (ending : ∀ x ∈ w.getLast?, mark hh x ≠ .left ∧ (Far (mark hh x) → Last (frozen hh x)))
    (shape : (w.map (mark hh)).IsChain Inside) : Form hh w := by
  refine ⟨fun x hx => ⟨fun _ => all_good chain start _ (List.mem_map_of_mem hx),phase x hx⟩,
    ?_,ending,?_⟩
  · intro x hx
    refine ⟨beginning x hx,fun _ => start _ ?_⟩
    change w.head? = some x at hx
    simp [hx]
  · have marked := (List.isChain_map _).mp shape
    have joined := (List.isChain_map _).mp chain
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b p q e
    exact ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mp marked e,
      fun _ _ => List.isChain_iff_forall_rel_of_append_cons_cons.mp joined e⟩

private theorem cons_left {m : Mark} {v : List Mark} (n : ℕ)
    (head : m = .head ∨ m = .cursor) (h : (m :: v).IsChain Inside) :
    (List.replicate n Mark.left ++ m :: v).IsChain Inside := by
  apply (List.isChain_replicate_of_rel n (r := Inside) (a := .left)
    (Or.inl rfl)).append h
  intro a ha b hb
  obtain rfl : m = b := Option.some.inj hb
  have eq := (List.mem_replicate.mp (List.mem_of_mem_getLast? ha)).2
  rw [eq]
  rcases head with rfl | rfl <;> simp [Inside]

theorem cursor_form {p : List (Datum h)} {a : Datum h} {s : Bool} {z : List (Rest h)}
    (start : ∀ b ∈ (p ++ [a]).head?, First b) (chain : (p ++ [a]).IsChain Join) :
    Form hh (Cursor.held p a s z) := by
  let v : List (Letter h) := Cursor.wing p ++ [.cursor a s]
  have data : v.map (frozen hh) = p ++ [a] := by
    simp [v,Cursor.wing,frozen,Parse.freeze,Alphabet.label,Alphabet.back,put,Function.comp_def]
  have shape : v.map (mark hh) = List.replicate p.length Mark.left ++ [.cursor] := by
    simp [v,Cursor.wing,marked,name,Mutable.mark,Function.comp_def]
  have endv : v.getLast? = some (.cursor a s) := by simp [v]
  have form : Form hh v := by
    apply active_form (by rwa [data]) (by rwa [data])
    · intro x hx
      simp only [v,Cursor.wing,List.mem_append,List.mem_map,List.mem_singleton] at hx
      rcases hx with ⟨d,_,rfl⟩ | rfl <;> simp [Placed,label,name]
    · cases p <;> simp [v,Cursor.wing,marked,name,Mutable.mark]
    · simp [endv,Far,marked,name,Mutable.mark]
    · rw [shape]
      exact cons_left _ (Or.inr rfl) (.singleton _)
  have tail : Form hh (Cursor.plain z) := plain_form hh z
  have eq : Cursor.held p a s z = v ++ Cursor.plain z := by simp [v,Cursor.held]
  rw [eq]
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (form.cells x) (tail.cells x)
  · rw [List.head?_append_of_ne_nil _ (show v ≠ [] by simp [v])]
    exact form.first
  · cases z with
    | nil => simpa [Cursor.plain] using form.last
    | cons b z =>
      rw [List.getLast?_append_of_ne_nil _ (by simp [Cursor.plain])]
      exact tail.last
  · apply form.links.append tail.links
    intro x hx y hy
    obtain rfl : Symbol.cursor a s = x := Option.some.inj (endv.symm.trans hx)
    cases z with
    | nil => cases hy
    | cons d z =>
      obtain rfl : Symbol.idle d = y := Option.some.inj hy
      simp [Link,Inside,marked,name,Mutable.mark]


private theorem aligned {w : List (Glyph (Datum h) (Index h))} (hh : 16 ≤ h)
    (shape : Glyph.Aligned w) :
    ∃ i j, (w.map Symbol.lock).map (mark hh) =
      List.replicate i Mark.left ++ .head :: List.replicate j Mark.right := by
  induction w with
  | nil => exact shape.elim
  | cons g w ih =>
    cases g with
    | right => exact shape.elim
    | left =>
      obtain ⟨i,j,e⟩ := ih shape
      exact ⟨i+1,j,by simp [e,List.replicate_succ,marked,name,Mutable.mark]⟩
    | head a s q r =>
      have e : (w.map Symbol.lock).map (mark hh) = List.replicate w.length Mark.right := by
        rw [List.map_map,List.map_eq_replicate_iff]
        intro g hg
        obtain ⟨d,rfl⟩ := shape g hg
        simp [marked,name,Mutable.mark]
      exact ⟨0,w.length,by simp [e,marked,name,Mutable.mark]⟩

private theorem locked_shape {w : List (Glyph (Datum h) (Index h))} (hh : 16 ≤ h)
    (shape : Glyph.Aligned w) :
    (∀ x ∈ (w.map Symbol.lock).head?, mark hh x ≠ .right) ∧
    (∀ x ∈ (w.map Symbol.lock).getLast?, mark hh x ≠ .left) ∧
    ((w.map Symbol.lock).map (mark hh)).IsChain Inside := by
  obtain ⟨i,j,e⟩ := aligned hh shape
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have eq := congrArg List.head? e
    rw [List.head?_map,hx] at eq
    cases i <;> simp [List.replicate_succ] at eq <;> rw [eq] <;> decide
  · intro x hx
    have eq := congrArg List.getLast? e
    rw [List.getLast?_map,hx,List.getLast?_append_of_ne_nil _ (by simp)] at eq
    cases j with
    | zero => simp at eq; rw [eq]; decide
    | succ j =>
      have he : (Mark.head :: List.replicate (j+1) Mark.right).getLast? = some Mark.right := by
        rw [← List.singleton_append,List.getLast?_append_of_ne_nil _ (by simp)]
        simp [List.getLast?_replicate]
      simp [he] at eq
      rw [eq]; decide
  · rw [e]
    apply cons_left _ (Or.inl rfl)
    apply List.IsChain.cons' (List.isChain_replicate_of_rel _ (r := Inside) (a := .right) rfl)
    intro x hx
    exact (List.mem_replicate.mp (List.mem_of_mem_head? hx)).2

theorem locked_form {w : List (Glyph (Datum h) (Index h))}
    {R : (scheme P).K.plan.Region} {s : Bool}
    (j : (R.body ++ [R.last]).IsChain Join)
    (shape : Glyph.Aligned w) (honest : (scheme P).K.Honest R s w) :
    Form hh (w.map Symbol.lock) := by
  have data : (w.map Symbol.lock).map (frozen hh) = R.body ++ [R.last] := by
    refine Eq.trans ?_ honest.clean.1
    rw [List.map_map,List.map_map,List.map_inj_left]
    intro a _
    cases a <;> simp [frozen,Parse.freeze,put,Alphabet.label,Alphabet.back,
      Glyph.erase,Control.Plan.payload]
  have first : ∀ a ∈ ((w.map Symbol.lock).map (frozen hh)).head?, First a := by
    rw [data]
    intro a ha
    obtain rfl : R.first = a := Option.some.inj ha
    exact R.start
  obtain ⟨beginning,ending,chain⟩ := locked_shape hh shape
  apply active_form first (by rwa [data]) _ beginning _ chain
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have hp := honest.placed _ (List.mem_map_of_mem ha)
    cases a with
    | left | right => simp [Placed,label,name]
    | head a t q r =>
      simp only [Placed,label,name,Mutable.head.injEq,frozen,Parse.freeze]
      intro b t' q' r' eq
      obtain ⟨_,_,rfl,_⟩ := eq
      cases q with
      | travel i l => exact Or.inl ⟨i,l,rfl⟩
      | _ => exact Or.inr hp
  · intro x hx
    refine ⟨ending _ hx,fun _ => ?_⟩
    have he := congrArg List.getLast? data
    rw [List.getLast?_map,hx,List.getLast?_append_of_ne_nil _ (by simp)] at he
    have eq : frozen hh x = R.last := Option.some.inj he
    rw [eq]
    exact R.finish


theorem valid (gg : g = 2*h)
    (tile : Cursor.Tile (scheme P) U (Modes.region (spell hh)) w u) : Valid hh w := by
  cases tile with
  | @idle q u h =>
    refine ⟨plain_form hh q, false, ?_⟩
    simpa [Cursor.plain,coord,Function.comp_def] using blocks_regular gg h.1
  | @cursor p a s q u h ok first chain =>
    refine ⟨cursor_form first chain,s,?_⟩
    simpa [Cursor.held,Cursor.view,Cursor.wing,Cursor.plain,coord,Function.comp_def,scheme]
      using blocks_regular gg h.1
  | @head c x u align h =>
    obtain ⟨s,hx,rfl⟩ := h
    refine ⟨locked_form (P := P) c.joined align hx,s,?_⟩
    have eq : (x.map Symbol.lock).map (coord s) =
        (c.region.body ++ [c.region.last]).map ((scheme P).read s) := by
      rw [← hx.clean.1, List.map_map,List.map_map,List.map_map,List.map_inj_left]
      intro a _
      cases a <;> rfl
    rw [eq]
    exact blocks_regular gg (c.read s hx.side.2).1

theorem safe (gg : g = 2*h) :
    Cursor.Safe (scheme P) U (Modes.region (spell hh)) (checks hh) := by
  intro x u tile
  have v := valid gg tile
  constructor
  · intro p a q e h
    exact (h (v.unary (by simp [e]))).elim
  · intro p a b q e h
    have pairs := v.pairs
    rw [e,List.append_assoc,List.cons_append,List.singleton_append] at pairs
    exact (h pairs.right_of_append.rel_head).elim

theorem pair (gg : g = 2*h) {p q : List (Letter h)} {a b : Letter h} {v : List (Cell g)}
    (l : Crossing.Piece (2^h+1) (scheme P) U (Modes.region (spell hh)) (p ++ [a]) u)
    (r : Crossing.Piece (2^h+1) (scheme P) U (Modes.region (spell hh)) (b :: q) v) :
    ¬(checks hh).pair a b :=
  fun bad => bad (Valid.exterior (valid gg l.tile) (valid gg r.tile))

/-- The outstanding input concerns exactly the upper interpretation of
the chosen masks and tests and the existence of accepting guesses.
All grammar and auxiliary-zero conditions have been discharged. -/
theorem localChecks (gg : g = 2*h) (sound : Sound hh P U)
    (complete : Modes.Complete (scheme P) U (spell hh) zero) : Design.Local hh (design hh P) U where
  shape := positional P
  quiet := quiet hh P
  faults := faults hh P
  slots := slots gg sound
  complete := complete
  safe := safe gg
  pair := pair gg

end ShortGroups.Raw.Standard
