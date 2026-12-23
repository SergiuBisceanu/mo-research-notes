import ShortGroups.Crossing

/-!
One physical table supports both kinds of check. The frozen payload
records the kind. In a zero check both selected sides read the same
data and success is a unary zero on either side. Allowing a switch at
that zero leaves the reading unchanged. In a replacement check only
success can change the reading.
-/

noncomputable section

namespace ShortGroups.Modes

open Readout Readout.Symbol Readout.Glyph Transfer Control Verifier Locality Cursor Acquire

variable {A B D I : Type} {L : ℕ} {Q : Setup A D I} {U : Table B}
    {V : List A → List B → Prop} {zero : D → Prop}

/-- Only the success explicitly marked as checking a zero is killed.
The controller still checks its own register faults. -/
def extra (A I : Type) (zero : D → Prop) : Setup.Extra A D I where
  unary x := ∃ a s, zero a ∧ x = .lock (done a s)
  pair _ _ := False

def data (Q : Setup A D I) (R : Q.K.plan.Region) (s : Bool) :=
  (R.body ++ [R.last]).map (Q.read s)

structure Semantics (Q : Setup A D I) (U : Table B) (V : List A → List B → Prop)
    (zero : D → Prop) : Prop where
  switches : Q.K.replace
  stop : ∀ a, zero a → Q.K.plan.last a
  agree : ∀ (R : Q.K.plan.Region), (R.body ++ [R.last]).IsChain Q.join →
    zero R.last → data Q R false = data Q R true
  total : ∀ (R : Q.K.plan.Region) s u, (R.body ++ [R.last]).IsChain Q.join →
    V (data Q R s) u → ∃ v, V (data Q R (!s)) v
  move : ∀ (R : Q.K.plan.Region) u v, (R.body ++ [R.last]).IsChain Q.join →
    Valid (Q.K.order.map R.clause) → ¬zero R.last →
    V (data Q R false) u → V (data Q R true) v → U.replace u v
  kill : ∀ (R : Q.K.plan.Region) s u, (R.body ++ [R.last]).IsChain Q.join →
    Valid (Q.K.order.map R.clause) → zero R.last → V (data Q R s) u → U.zero u

namespace Semantics

variable (H : Semantics Q U V zero)

include H

/-- The extra side in a zero check is an alias for the original
reading. We do not need an identity replacement in the upper table. -/
theorem close (R : Q.K.plan.Region) (s : Bool) (u : List B)
    (d : R.Distinct) (joined : (R.body ++ [R.last]).IsChain Q.join)
    (read : V (data Q R s) u) :
    ∃ c : Closed Q U V, c.region = R ∧ c.labels.word s = u := by
  by_cases kind : zero R.last
  · have eq := H.agree R joined kind
    let lab : Channel.Labels Q.K R U := {
      word := fun _ => u
      move := fun _ _ => Or.inl rfl
      kill := fun _ bad => (bad H.switches).elim }
    refine ⟨⟨R, lab, d, joined, ?_⟩, rfl, rfl⟩
    intro t _
    change V (data Q R t) u
    cases t <;> cases s <;> simpa only [eq] using read
  · obtain ⟨v, h⟩ := H.total R s u joined read
    let word (t : Bool) := if t = s then u else v
    have readout (t : Bool) : V (data Q R t) (word t) := by
      cases t <;> cases s <;> simp [word] at * <;> assumption
    let lab : Channel.Labels Q.K R U := {
      word := word
      move := fun ok _ => Or.inr (H.move R _ _ joined ok kind (readout false) (readout true))
      kill := fun _ bad => (bad H.switches).elim }
    exact ⟨⟨R, lab, d, joined, fun t _ => readout t⟩, rfl, if_pos rfl⟩

end Semantics

def restrictPlan (P : Plan D I) (zero : D → Prop) : Plan D I :=
  { P with last := fun a => P.last a ∧ zero a }

theorem restrict_order {P : Plan D I} {w : List I} (h : Ordered P w) :
    Ordered (restrictPlan P zero) w := by
  induction h with
  | nil => exact .nil
  | cons he _ ih => exact .cons he ih

theorem restrict_local {P : Plan D I} {x y : List (Control.Cell D I)}
    (h : (restrictPlan P zero).Local x y) : P.Local x y := by
  cases h with
  | move => exact .move _ _ _ _ _
  | read _ _ _ hl => exact .read _ _ _ hl.1
  | readTurn _ _ _ hf => exact .readTurn _ _ _ hf
  | before _ _ _ hl => exact .before _ _ _ hl.1
  | cross _ _ _ hl ok => exact .cross _ _ _ hl.1 ok
  | undo _ _ _ hl => exact .undo _ _ _ hl.1
  | undoTurn _ _ _ hf => exact .undoTurn _ _ _ hf
  | exit _ _ _ hl => exact .exit _ _ _ hl.1
  | advance _ _ hl => exact .advance _ _ hl.1

def zeroProtocol (Q : Setup A D I) (zero : D → Prop) :
    Protocol (Symbol A D I) A D I :=
  { Q.protocol with
    plan := restrictPlan Q.K.plan zero
    ordered := restrict_order Q.K.ordered
    replace := False }

theorem includes (Q : Setup A D I) (zero : D → Prop) :
    (zeroProtocol Q zero).Includes (Q.table (extra A I zero)) := by
  have H := Q.includes (extra A I zero)
  constructor
  · exact H.start
  · exact H.take
  · exact fun a s h => H.enter a s h.1
  · intro x y he join s
    exact H.travel (he.imp restrict_local restrict_local) join s
  · intro a q r hf s
    apply H.fault a q r _ s
    cases q <;> exact hf
  · exact fun h => h.elim
  · intro _ a hl
    exact Or.inr (Or.inl ⟨_, rfl, a, Q.side false, hl.2, rfl⟩)


theorem commit (H : Q.K.replace) (R : Q.K.plan.Region) (s : Bool) :
    Q.protocol.commit s (R.body ++ [R.last]) = plain (data Q R s) := by
  simp [Acquire.Protocol.commit, Setup.protocol, Setup.side, H, plain, data, Function.comp_def]

/-- These two constructors supply the actual elementary certificates used
by the simulation theorem. The same lower table occurs on both sides. -/
theorem witness_move (H : Q.K.replace) (R : Q.K.plan.Region)
    (joined : (R.body ++ [R.last]).IsChain Q.join)
    (valid : Valid (Q.K.order.map R.clause)) :
    Witness (Q.table (extra A I zero)) (plain (data Q R false)) (some (plain (data Q R true))) :=
  ⟨A, D, I, Q.protocol, R, Q.includes _, joined, valid, (commit H R false).symm, H,
    (commit H R true).symm⟩

theorem witness_kill (H : Q.K.replace) (R : Q.K.plan.Region)
    (joined : (R.body ++ [R.last]).IsChain Q.join)
    (valid : Valid (Q.K.order.map R.clause)) (hz : zero R.last) :
    Witness (Q.table (extra A I zero)) (plain (data Q R false)) none := by
  let R' : (zeroProtocol Q zero).plan.Region :=
    ⟨R.first, R.more, R.last, R.start, R.finish, hz⟩
  exact ⟨A, D, I, zeroProtocol Q zero, R', includes Q zero, joined, valid,
    (commit H R false).symm, id⟩

namespace Semantics

variable (H : Semantics Q U V zero)

include H

theorem safe : Safe Q U V (extra A I zero) := by
  intro x u tile
  refine ⟨?_, fun _ _ _ _ _ bad => bad.elim⟩
  rintro p g q eq ⟨a, t, kind, rfl⟩
  have hm : Symbol.lock (done a t) ∈ x := by rw [eq]; simp
  cases tile with
  | idle => simp [plain] at hm
  | cursor => simp [held, wing, plain, done] at hm
  | @head c x u align h =>
    obtain ⟨s, hx, rfl⟩ := h
    obtain ⟨l,r,rfl,hl,rfl⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨m,n,rfl,rfl,hn⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨w,rfl,hw⟩ := List.map_eq_singleton_iff.mp hn
    have := Symbol.lock.inj hw
    subst w
    have e := hx.1.1
    simp only [List.map_append, List.map_cons, done, erase, Plan.payload,
      List.append_assoc, List.singleton_append] at e
    have ha := c.distinct.last _ _ _ e ?_
    · rw [ha, List.append_cancel_left_eq, List.cons.injEq] at e
      rw [e.1] at kind
      have bad := H.kill c.region s _ c.joined hx.success kind (c.read s hx.2.2)
      exact ⟨[], _, [], by simp, bad⟩
    · exact H.stop a kind

end Semantics


/-- One or two arbitrary complete idle blocks. No condition on the
decoding links the choices at different sites. -/
def region (block : List A → B → Prop) (q : List A) (u : List B) :=
  Blocks block q u ∧ (u.length = 1 ∨ u.length = 2)

/-- The rank is position in the claimed region, starting at zero.
It can equal L at the first cell of a second block. -/
structure Geometry (L : ℕ) (Q : Setup A D I) (block : List A → B → Prop) where
  width : 2 ≤ L
  size : ∀ {q b}, block q b → q.length = L
  origin : ∀ {p a s q b}, block (p ++ Q.read s a :: q) b → Q.K.plan.first a → p = []
  rank : D → ℕ
  bound : ∀ a, rank a < 2 * L
  first : ∀ {a}, Q.K.plan.first a → rank a = 0
  last : ∀ {a}, Q.K.plan.last a → rank a + 1 = L ∨ rank a + 1 = 2 * L
  rise : ∀ {a b}, Q.join a b → rank b = rank a + 1
  terminal : ∀ {a b}, Q.join a b → ¬Q.K.plan.last a

namespace Geometry

variable {block : List A → B → Prop} (G : Geometry L Q block)

include G

theorem interior {a b : D} (h : Q.join a b) : ¬Q.K.plan.first b := by
  intro hf
  have := G.first hf
  have := G.rise h
  omega

theorem position {p : List D} {a : D} (start : Starts Q p a)
    (chain : (p ++ [a]).IsChain Q.join) : G.rank a = p.length := by
  induction p using List.reverseRecOn generalizing a with
  | nil => exact G.first (start a rfl)
  | append_singleton p b ih =>
    have first : Starts Q p b := by
      unfold Starts at *
      cases p <;> simpa using start
    have pos := ih first chain.left_of_append
    rw [List.append_assoc, List.singleton_append] at chain
    simpa [pos] using G.rise chain.right_of_append.rel_head

theorem distinct (R : Q.K.plan.Region) (joined : (R.body ++ [R.last]).IsChain Q.join) :
    R.Distinct := by
  constructor
  · intro p a q eq hf
    rcases List.eq_nil_or_concat' p with empty | ⟨p,d,rfl⟩
    · exact empty
    rw [← eq, List.append_assoc, List.singleton_append] at joined
    exact (G.interior joined.right_of_append.rel_head hf).elim
  · intro p a q eq hl
    cases q with
    | nil =>
      apply List.append_inj_left eq
      simpa using congrArg List.length eq
    | cons b q =>
      rw [← eq] at joined
      exact (G.terminal joined.right_of_append.rel_head hl).elim

omit G in
theorem two {x u} (h : region block x u) (len : u.length = 2) :
    ∃ p q b c, x = p ++ q ∧ u = [b,c] ∧ block p b ∧ block q c := by
  obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp len
  cases h.1 with
  | @cons p r _ _ hp hr =>
    cases hr with
    | @cons q t _ _ hq ht =>
      cases ht
      exact ⟨p,q,b,c,by simp,rfl,hp,hq⟩

theorem first_at_block {w a s r u} (h : region block (w ++ Q.read s a :: r) u)
    (hf : Q.K.plan.first a) : w.length = 0 ∨ w.length = L := by
  rcases h.2 with len | len
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp len
    have singleton {x : List A} (he : Blocks block x [b]) : block x b := by
      cases he with
      | cons hp ht =>
        cases ht
        simpa using hp
    exact Or.inl (by rw [G.origin (singleton h.1) hf]; rfl)
  · obtain ⟨p,q,b,c,eq,_,hp,hq⟩ := two h len
    have he : p ++ q = w ++ [Q.read s a] ++ r := by simpa using eq.symm
    rcases Cursor.split he (by simp) with
      ⟨n,rfl,rfl⟩ | ⟨n,rfl,rfl⟩ | ⟨_,_,_,bad,_⟩
    · rw [List.append_assoc, List.singleton_append] at hp
      exact Or.inl (by rw [G.origin hp hf]; rfl)
    · rw [List.append_assoc, List.singleton_append] at hq
      exact Or.inr (by rw [G.origin hq hf, List.append_nil, G.size hp])
    · cases bad


def format (H : Semantics Q U (region block) zero) : Crossing.Format L Q U (region block) where
  pos := lt_of_lt_of_le (by decide : 0 < 2) G.width
  size h := ⟨h.2, Blocks.length G.size h.1⟩
  cut := by
    intro w z u hv hw hz
    have len : u.length = 2 := by
      have eq := Blocks.length G.size hv.1
      rw [List.length_append, hw, hz] at eq
      rcases hv.2 with one | two
      · rw [one, Nat.mul_one] at eq
        have := G.width
        omega
      · exact two
    obtain ⟨p,q,b,c,eq,rfl,hp,hq⟩ := two hv len
    obtain ⟨rfl,rfl⟩ := List.append_inj eq (hw.trans (G.size hp).symm)
    exact ⟨b, c, rfl,
      ⟨by simpa using Blocks.cons hp Blocks.nil, Or.inl rfl⟩,
      ⟨by simpa using Blocks.cons hq Blocks.nil, Or.inl rfl⟩⟩
  append h k one one' := ⟨h.1.join k.1, Or.inr (by simp [one, one'])⟩
  first h hf := G.first_at_block h hf
  inside h := G.interior h
  limit := by
    intro p a s u b h len start chain edge
    have size := Blocks.length G.size h.1
    rw [len, List.length_map, List.length_append, List.length_singleton, Nat.mul_two] at size
    have high := G.rise edge
    have bound := G.bound b
    rw [G.position start chain] at high
    omega
  finish := by
    intro p a s q u hv _ start chain short hl
    have width := G.width
    have pos := G.last hl
    rw [G.position start chain] at pos
    have len := Blocks.length G.size hv.1
    simp only [view, List.length_append, List.length_map, List.length_singleton] at len
    have empty : q = [] := by
      apply List.eq_nil_of_length_eq_zero
      rcases hv.2 with one | two
      · rw [one, Nat.mul_one] at len
        omega
      · rw [two, Nat.mul_two] at len
        omega
    subst q
    refine ⟨rfl, ?_⟩
    cases p with
    | nil => simp at pos; omega
    | cons a₀ p =>
      let R : Q.K.plan.Region := ⟨a₀,p,a,start _ rfl,hl⟩
      have read : region block (data Q R s) u := by
        simpa [data, R, Plan.Region.body, view] using hv
      obtain ⟨c, eq, hu⟩ := H.close R s u (G.distinct R chain) chain read
      exact ⟨c, by rw [eq]; rfl, by rw [eq], hu⟩

/-- Single-letter seeds, arbitrary mixed one- and two-letter operations,
including transitions over block boundaries. -/
def reading (H : Semantics Q U (region block) zero) :
    Reading (Q.table (extra A I zero)) U (single Q (region block)) (fun _ => True)
      (Crossing.Piece L Q U (region block)) :=
  (G.format H).reading H.safe (fun _ _ => id)

theorem block_length {x b} (h : single Q (region block) x b) : x.length = L := by
  obtain ⟨q,rfl,hq⟩ := h
  simpa [plain] using Blocks.length G.size hq.1

def projection (H : Semantics Q U (region block) zero) :
    Projection (Q.table (extra A I zero)) U (Blocks.code (single := single Q (region block)) G.block_length) (fun _ => True) :=
  (G.reading H).projection G.block_length

end Geometry


/-- Certificate existence, stated on ordinary idle data. -/
structure Complete (Q : Setup A D I) (U : Table B) (block : List A → B → Prop)
    (zero : D → Prop) : Prop where
  move : ∀ {w u v}, Blocks block w u → U.replace u v →
    ∃ R : Q.K.plan.Region, (R.body ++ [R.last]).IsChain Q.join ∧
      Valid (Q.K.order.map R.clause) ∧ w = data Q R false ∧ Blocks block (data Q R true) v
  kill : ∀ {w u}, Blocks block w u → U.zero u →
    ∃ R : Q.K.plan.Region, (R.body ++ [R.last]).IsChain Q.join ∧
      Valid (Q.K.order.map R.clause) ∧ w = data Q R false ∧ zero R.last

variable {block : List A → B → Prop} {x : List (Symbol A D I)} {u : List B}

theorem decode (h : Blocks (single Q (region block)) x u) :
    ∃ w, x = plain w ∧ Blocks block w u := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons h _ ih =>
    obtain ⟨z, rfl, hz⟩ := h
    obtain ⟨w, rfl, hw⟩ := ih
    exact ⟨z ++ w, by simp [plain], hz.1.join hw⟩

theorem encode {w} (h : Blocks block w u) :
    Blocks (single Q (region block)) (plain w) u := by
  induction h with
  | nil => exact .nil
  | @cons p q b v hp hq ih =>
    unfold plain
    rw [List.map_append]
    exact .cons ⟨p, rfl, by simpa using Blocks.cons hp Blocks.nil, Or.inl rfl⟩ ih

def Geometry.simulation (G : Geometry L Q block) (H : Semantics Q U (region block) zero)
    (W : Complete Q U block zero) :
    Simulation (Q.table (extra A I zero)) U
      (Blocks.code (single := single Q (region block)) G.block_length) := by
  apply Acquire.simulation
  · intro x u v h e
    obtain ⟨w,rfl,hw⟩ := decode h
    obtain ⟨R,joined,ok,rfl,hv⟩ := W.move hw e
    exact ⟨_, witness_move H.switches R joined ok, encode hv⟩
  · intro x u h e
    obtain ⟨w,rfl,hw⟩ := decode h
    obtain ⟨R,joined,ok,rfl,hz⟩ := W.kill hw e
    exact witness_kill H.switches R joined ok hz

theorem Geometry.survival_iff (G : Geometry L Q block)
    (H : Semantics Q U (region block) zero) (W : Complete Q U block zero)
    {w} (h : Blocks block w u) :
    (Q.table (extra A I zero)).Survives (plain w) ↔ U.Survives u :=
  ⟨(G.simulation H W).read (encode h), (G.projection H).lift (encode h) trivial⟩


/-- Add unary and binary format or window tests to the semantic zeros. -/
def overlay (zero : D → Prop) (E : Setup.Extra A D I) : Setup.Extra A D I where
  unary a := (extra A I zero).unary a ∨ E.unary a
  pair := E.pair

variable {E : Setup.Extra A D I}

/-- The additional zeros cannot disable a witness path. -/
theorem witness_overlay {result} (h : Witness (Q.table (extra A I zero)) x result)
    (E : Setup.Extra A D I) : Witness (Q.table (overlay zero E)) x result := by
  obtain ⟨A',D',I',P,R,H,joined,ok,eq,k⟩ := h
  have monotone {w} (hz : (Q.table (extra A I zero)).zero w) :
      (Q.table (overlay zero E)).zero w := by
    rcases hz with hh | ⟨a,rfl,ha⟩ | ⟨_,_,_,ha⟩
    · exact Or.inl hh
    · exact Or.inr (Or.inl ⟨a, rfl, Or.inl ha⟩)
    · exact ha.elim
  refine ⟨A',D',I',P,R,?_,joined,ok,eq,k⟩
  exact ⟨H.start, H.take, H.enter, H.travel,
    fun a q r hf s => monotone (H.fault a q r hf s), H.change,
    fun kind a hl => monotone (H.kill kind a hl)⟩

theorem Semantics.safe_overlay (H : Semantics Q U V zero) (safe : Safe Q U V E) :
    Safe Q U V (overlay zero E) := by
  intro x u tile
  refine ⟨?_, (safe tile).2⟩
  intro p a q eq bad
  rcases bad with bad | bad
  · exact (H.safe tile).1 p a q eq bad
  · exact (safe tile).1 p a q eq bad

namespace Geometry

variable (G : Geometry L Q block) (H : Semantics Q U (region block) zero)

def simulate_overlay (W : Complete Q U block zero) (E : Setup.Extra A D I) :
    Simulation (Q.table (overlay zero E)) U
      (Blocks.code (single := single Q (region block)) G.block_length) := by
  apply Acquire.simulation
  · intro x u v h e
    obtain ⟨w,rfl,hw⟩ := decode h
    obtain ⟨R,joined,ok,rfl,hv⟩ := W.move hw e
    exact ⟨_, witness_overlay (witness_move H.switches R joined ok) E, encode hv⟩
  · intro x u h e
    obtain ⟨w,rfl,hw⟩ := decode h
    obtain ⟨R,joined,ok,rfl,hz⟩ := W.kill hw e
    exact witness_overlay (witness_kill H.switches R joined ok hz) E

/-- Only the reading argument uses admissibility. Its static block
predicate can therefore be restricted to admissible blocks. This leaves
the underlying encoding and the simulation argument unrestricted. -/
def read_overlay {seedBlock : List (Symbol A D I) → B → Prop}
    {adm : List (Symbol A D I) → Prop}
    (factor : ∀ {p x q}, adm (p ++ x ++ q) → adm x)
    (seed : ∀ {x b}, seedBlock x b → adm x → single Q (region block) x b)
    (safe : Safe Q U (region block) E)
    (pair : ∀ {p a b q u v}, Crossing.Piece L Q U (region block) (p ++ [a]) u →
      Crossing.Piece L Q U (region block) (b :: q) v → ¬E.pair a b) :
    Reading (Q.table (overlay zero E)) U seedBlock adm (Crossing.Piece L Q U (region block)) where
  size t := Cursor.size (G.format H).sizes t.tile
  factor := factor
  seed h valid := by
    obtain ⟨q,rfl,hq⟩ := seed h valid
    exact .idle hq rfl
  update h _ e := (G.format H).update h e
  guard h _ e := (G.format H).guard (H.safe_overlay safe) pair h e

end Geometry

end ShortGroups.Modes
