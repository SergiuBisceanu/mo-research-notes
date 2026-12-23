import ShortGroups.Query
import ShortGroups.StandardSafe

/-!
A complete frozen region consists of one or two consecutive arrays.
Each array has one final stop. The rank shows that every interior
coordinate occurs exactly once and that the stops have the required
block flags.
-/

noncomputable section

namespace ShortGroups.Raw.Standard

open Block Transfer Label

variable {h g : ℕ}

abbrev Fields (h : ℕ) := Bool → Place h → Datum h

def Present (arity b : Bool) : Prop := b = false ∨ arity = true

def cells (d : Fields h) (arity : Bool) :=
  List.ofFn (d false) ++ (if arity then List.ofFn (d true) else [])

structure Fit (m r b : Bool) (i : Place h) (a : Datum h) : Prop where
  good : Good a
  mode : a.2.mode = m
  arity : a.2.arity = r
  block : a.2.block = b
  pos : a.2.pos = i

def Frame (d : Fields h) (m r : Bool) : Prop :=
  ∀ b, Present r b → ∀ i, Fit m r b i (d b i)

def front (a : Datum h) := Block.view (a.1,fun _ => false) 0

def place (n : ℕ) (hn : n < 2^h) : Place h := ⟨n,by omega⟩

/-- All addressed bits, stated at their positions in the arrays. -/
structure Stores (d : Fields h) (q : Query g) (f : Index h → Bool) : Prop where
  form : Frame d q.mode q.arity
  signs : ∀ b, Present q.arity b → ∀ i : Fin g, ∀ hi : i.val < 2^h,
    front (d b (place _ hi)) = q.signs b i
  slots : ∀ b, Present q.arity b → ∀ s, ∀ i : Fin (100*g), ∀ hi : i.val < 2^h,
    (d b (place _ hi)).2.bits s = q.slots b s i
  guess : ∀ i : Index h, (d false (place _ i.isLt)).2.guess = f i

variable {d : Fields h} {m r b : Bool} {P : Program h}

namespace Frame

private theorem pieces (H : Frame d m r) (b : Bool) (hb : Present r b) :
    (List.ofFn (d b)).IsChain Join := by
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.getElem_ofFn,List.getElem_ofFn]
  have lt : i + 1 < 2^h + 1 := by simpa using hi
  have a := H b hb ⟨i, by omega⟩
  have a' := H b hb ⟨i+1, lt⟩
  exact ⟨a.good,a'.good,a.mode.trans a'.mode.symm,a.arity.trans a'.arity.symm,
    by simp [rank,a.block,a'.block,a.pos,a'.pos,Nat.add_assoc]⟩

theorem joined (H : Frame d m r) : (cells d r).IsChain Join := by
  cases r
  · simpa [cells] using H.pieces false (Or.inl rfl)
  · rw [cells,if_pos rfl]
    apply (H.pieces false (Or.inl rfl)).append (H.pieces true (Or.inr rfl))
    intro a ha b hb
    obtain rfl : d false (Fin.last _) = a := by
      simpa [-List.ofFn_succ,List.ofFn_succ',List.concat_eq_append] using ha
    obtain rfl : d true 0 = b := by simpa [List.ofFn_succ] using hb
    have left := H false (Or.inl rfl) (Fin.last _)
    have right := H true (Or.inr rfl) 0
    exact ⟨left.good,right.good,left.mode.trans right.mode.symm,
      left.arity.trans right.arity.symm,
      by simp [rank,left.block,right.block,left.pos,right.pos]⟩

theorem region (H : Frame d m r) (P : Program h) :
    ∃ R : (plan P).Region, R.body ++ [R.last] = cells d r ∧ R.last.2.mode = m := by
  have start := H false (Or.inl rfl) 0
  have st : First (d false 0) := ⟨start.good,start.block,by simp [start.pos]⟩
  have last := H r (by cases r <;> simp [Present]) (Fin.last _)
  have hl : Last (d r (Fin.last _)) := ⟨last.good, by simp [last.pos], last.block.trans last.arity.symm⟩
  have eq : ∃ w, cells d r = d false 0 :: (w ++ [d r (Fin.last _)]) := by
    have first : (cells d r).head? = some (d false 0) := by
      simp [cells,List.ofFn_succ]
    have finish : (cells d r).getLast? = some (d r (Fin.last _)) := by
      cases r
      · simp [cells,-List.ofFn_succ,List.ofFn_succ',List.concat_eq_append]
      · rw [cells,if_pos rfl,List.getLast?_append_of_ne_nil _ (by simp)]
        simp [-List.ofFn_succ,List.ofFn_succ',List.concat_eq_append]
    have len : 2 ≤ (cells d r).length := by
      have := Nat.two_pow_pos h
      cases r <;> simp [cells] <;> omega
    obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp first
    rw [hw] at finish len ⊢
    rcases List.eq_nil_or_concat' w with rfl | ⟨z,a,rfl⟩
    · simp at len
    · rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)] at finish
      have : a = d r (Fin.last _) := Option.some.inj finish
      exact ⟨z,by rw [this]⟩
  obtain ⟨w,hw⟩ := eq
  exact ⟨⟨d false 0,w,d r (Fin.last _),st,hl⟩,hw.symm,last.mode⟩

end Frame


private theorem rank_at {P : Program h} (R : (plan P).Region)
    (chain : (R.body ++ [R.last]).IsChain Join) (i : ℕ) (hi : i < (R.body ++ [R.last]).length) :
    rank ((R.body ++ [R.last])[i]) = i := by
  induction i with
  | zero =>
    change rank R.first = 0
    have e : First R.first := R.start
    simp [rank,e.2.1,e.2.2]
  | succ i ih =>
    rw [(chain.getElem i hi).rise, ih (by omega)]

def offset (h : ℕ) (b : Bool) := if b then 2^h+1 else 0

/-- Decompose every frozen region, including one containing arbitrary
guesses, into arrays indexed by their actual printed positions. -/
theorem decompose (R : (plan P).Region) (chain : (R.body ++ [R.last]).IsChain Join) :
    ∃ d : Fields h, Frame d R.last.2.mode R.last.2.arity ∧
      R.body ++ [R.last] = cells d R.last.2.arity := by
  let w := R.body ++ [R.last]
  let r := R.last.2.arity
  have pos (i : ℕ) (hi : i < w.length) : rank w[i] = i := rank_at R chain i hi
  have last : Last R.last := R.finish
  have len : w.length = offset h r + (2^h+1) := by
    have e := pos R.body.length (by simp [w])
    simp [w,rank,List.getElem_append_right,last.2.1,last.2.2] at e
    unfold w offset r
    simp only [List.length_append,List.length_singleton]
    omega
  let d : Fields h := fun b i => (w[offset h b + i.val]?).getD R.last
  have entry (b : Bool) (i : Place h) (hi : offset h b + i.val < w.length) :
      d b i = w[offset h b + i.val] := by simp [d,hi]
  refine ⟨d, ?_, ?_⟩
  · intro b hb i
    have hi : offset h b + i.val < w.length := by
      have lim := i.isLt
      rw [len]
      rcases hb with rfl | e
      · simp [offset]
        split <;> omega
      · change r = true at e
        rw [e]
        cases b <;> simp [offset]; omega
    rw [entry b i hi]
    have mem : w[offset h b + i.val] ∈ w := List.getElem_mem _
    obtain ⟨good,hm,ha⟩ := chain_data chain last _ mem
    have hpos := pos _ hi
    generalize w[offset h b + i.val] = a at hpos good hm ha ⊢
    have e : a.2.block = b ∧ a.2.pos.val = i.val := by
      have li := i.isLt
      have la := a.2.pos.isLt
      cases b <;> cases hb : a.2.block <;> simp [rank,offset,hb] at hpos ⊢ <;> omega
    exact ⟨good,hm,ha,e.1,Fin.ext e.2⟩
  · change w = cells d r
    rw [cells]
    cases he : r with
    | false =>
      simp only [he,offset, Bool.false_eq_true, if_false, zero_add] at len
      rw [if_neg (by decide),List.append_nil]
      apply List.ext_getElem (by simpa)
      intro i hi _
      rw [List.getElem_ofFn]
      simpa [offset] using (entry false ⟨i, by omega⟩ (by simp [offset,hi])).symm
    | true =>
      simp only [he,offset, if_true] at len
      rw [if_pos rfl]
      apply List.ext_getElem (by simp only [List.length_append,List.length_ofFn]; exact len)
      intro i hi _
      by_cases small : i < 2^h + 1
      · rw [List.getElem_append_left (as := List.ofFn (d false)) (by simpa using small),List.getElem_ofFn]
        simpa [offset] using (entry false ⟨i, small⟩ (by simp [offset,hi])).symm
      · rw [List.getElem_append_right (as := List.ofFn (d false)) (by simp; omega),List.getElem_ofFn]
        simp only [List.length_ofFn]
        have e := entry true ⟨i - (2^h+1),by omega⟩ (by simp [offset]; omega)
        have eq : offset h true + (i - (2^h+1)) = i := by simp [offset]; omega
        simpa [eq] using e.symm


theorem Frame.unpack (H : Frame d m r) (hh : 16 ≤ h) (gg : g = 2*h) :
    ∃ (q : Query g) (f : Index h → Bool), q.mode = m ∧ q.arity = r ∧ Stores d q f := by
  have cap := Block.space hh
  let q : Query g :=
    ⟨m,r,fun b i => front (d b (place i.val (by omega))),
      fun b s i => (d b (place i.val (by omega))).2.bits s⟩
  exact ⟨q, fun i => (d false (place _ i.isLt)).2.guess,rfl,rfl,
    H,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ => rfl⟩

variable {q : Query g} {f : Index h → Bool} (hh : 16 ≤ h) (gg : g = 2*h)

include gg in
theorem Stores.block (H : Stores d q f) (b : Bool) (hb : Present q.arity b) (s : Bool) :
    spell hh ((List.ofFn (d b)).map (Raw.read s)) (q.cell b s) := by
  have cap := Block.space hh
  refine ⟨fun i => (d b i).1,?_,?_⟩
  · rw [List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    have hi := H.form b hb i
    have eq : (d b i).2.bits s = Block.slot (q.cell b s) i.val := by
      unfold Block.slot
      split
      · next lt => exact H.slots b hb s ⟨i.val,lt⟩ (by simp; omega)
      · next lt => exact hi.good.pad (by rw [hi.pos]; omega) s
    simp [Function.comp_def,putIdle,Raw.read,Block.idle,eq,hi.pos]
  · intro i hi
    refine ⟨by omega,?_⟩
    rw [Block.view,dif_pos hi]
    exact (H.signs b hb ⟨i,hi⟩ (by simp; omega)).symm

include gg in
theorem Stores.word (H : Stores d q f) (s : Bool) :
    Blocks (spell hh) ((cells d q.arity).map (Raw.read s)) (q.word s) := by
  have start := H.block hh gg false (Or.inl rfl) s
  cases e : q.arity
  · simpa [cells,Query.word,e] using Blocks.cons start Blocks.nil
  · have finish := H.block hh gg true (Or.inr e) s
    simpa [cells,Query.word,e] using Blocks.cons start (Blocks.cons finish Blocks.nil)

include gg in
theorem words_unique {w : List (Rest h)} {u v : List (Cell g)}
    (a : Blocks (spell hh) w u) (b : Blocks (spell hh) w v) : u = v := by
  induction a generalizing v with
  | nil =>
    have len := Blocks.length (spell_size hh) b
    simpa using len.symm
  | @cons p x y u hp _ ih =>
    generalize e : p ++ x = z at b
    cases b with
    | nil =>
      have len := spell_size hh hp
      have := congrArg List.length e
      simp only [List.length_append,List.length_nil] at this
      simp [len] at this
    | @cons p' x' y' u' hp' hx' =>
      obtain ⟨rfl,rfl⟩ := List.append_inj e ((spell_size hh hp).trans (spell_size hh hp').symm)
      rw [ih hx',Block.unique _ (alphabet hh).distinct hh gg hp hp']

end ShortGroups.Raw.Standard
