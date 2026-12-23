import ShortGroups.Transfer

/-!
Odd phases for long words, following Lemma 2.3 and Corollary 2.4 of
OpenAI, *An infinite finitely presented residually finite 2-group*
(5 October 2026). A cut belongs to
the letter immediately after it. The scanner below therefore sees the
same complete tokens in every larger context. The hierarchy supplies
bounded ends, lengths of the decoded tokens and survival of the decoded
word. No uniqueness of representatives modulo replacements is assumed.
-/

namespace ShortGroups.OddPhases
noncomputable section

section Scanner

variable {A : Type} (cut : A → Bool)

/-- Initial part strictly before the first cut. -/
def lead : List A → List A :=
  List.foldr (fun a l => if cut a then [] else a :: l) []

theorem lead_cons (a : A) (w : List A) :
    lead cut (a::w) = if cut a then [] else a :: lead cut w := rfl

/-- All pieces beginning at a cut, including the unfinished last one. -/
def pieces : List A → List (List A) :=
  List.rec (motive := fun _ => List (List A)) []
    (fun a w l => if cut a then (a :: lead cut w) :: l else l)

theorem pieces_cons (a : A) (w : List A) :
    pieces cut (a::w) = if cut a then (a :: lead cut w) :: pieces cut w else pieces cut w := rfl

def tokens (w : List A) := (pieces cut w).dropLast

def suffix (w : List A) := (pieces cut w).getLastD []

private theorem join_pieces (w : List A) :
    lead cut w ++ (pieces cut w).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => by_cases h : cut a <;> simp [pieces_cons,lead_cons,h,ih]

theorem decomposition (w : List A) :
    lead cut w ++ (tokens cut w).flatten ++ suffix cut w = w := by
  have join (p : List (List A)) : p.dropLast.flatten ++ p.getLastD [] = p.flatten := by
    by_cases h : p = []
    · simp [h]
    · have eq : p.getLastD [] = p.getLast h := by
        cases p with
        | nil => exact (h rfl).elim
        | cons a t => rfl
      rw [eq, ← List.flatten_concat, List.dropLast_append_getLast h]
  rw [List.append_assoc, tokens, suffix, join, join_pieces]

/-- Adding a prefix only prepends pieces. The length formula locates the
old first cut in the enlarged word. -/
private theorem before (p w : List A) :
    ∃ l, pieces cut (p ++ w) = l ++ pieces cut w ∧
      (lead cut (p ++ w)).length + l.flatten.length = p.length + (lead cut w).length := by
  induction p with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a p ih =>
    obtain ⟨l,h,e⟩ := ih
    by_cases ha : cut a
    · refine ⟨(a :: lead cut (p ++ w)) :: l, by simp [pieces_cons,ha,h],?_⟩
      simp only [List.cons_append,lead_cons,if_pos ha,List.length_nil,List.flatten_cons,
        List.length_append,List.length_cons]
      omega
    · refine ⟨l,by simp [pieces_cons,ha,h],?_⟩
      simp only [List.cons_append,lead_cons,if_neg ha,List.length_cons]
      omega

/-- Adding a suffix cannot affect the intervals already closed by cuts. -/
private theorem after (w r : List A) (nonempty : pieces cut w ≠ []) :
    pieces cut (w ++ r) ≠ [] ∧ lead cut (w ++ r) = lead cut w ∧
      ∃ s, tokens cut (w ++ r) = tokens cut w ++ s := by
  induction w with
  | nil => exact (nonempty rfl).elim
  | cons a w ih =>
    by_cases ha : cut a
    · refine ⟨by simp [pieces_cons,ha],by simp [lead_cons,ha],?_⟩
      by_cases hw : pieces cut w = []
      · exact ⟨tokens cut ((a::w) ++ r),by simp [tokens,pieces_cons,ha,hw]⟩
      obtain ⟨hw',e,s,hs⟩ := ih hw
      refine ⟨s,?_⟩
      unfold tokens at hs ⊢
      simp only [List.cons_append,pieces_cons,if_pos ha,e,List.dropLast_cons_of_ne_nil hw',
        List.dropLast_cons_of_ne_nil hw,hs]
    · have hw : pieces cut w ≠ [] := by simpa [pieces_cons,ha] using nonempty
      obtain ⟨hw',e,s,hs⟩ := ih hw
      exact ⟨by simpa [pieces_cons,ha] using hw', by simp [lead_cons,ha,e],
        s,by simpa [tokens,pieces_cons,ha] using hs⟩

/-- Restricting to a contiguous subword preserves all its complete tokens
as a consecutive list and measures their offset in the larger word. -/
theorem token_interval (p w r : List A) (nonempty : pieces cut w ≠ []) :
    ∃ l s, tokens cut (p ++ w ++ r) = l ++ tokens cut w ++ s ∧
      (lead cut (p ++ w ++ r)).length + l.flatten.length =
        p.length + (lead cut w).length := by
  obtain ⟨hw,e,s,hs⟩ := after cut w r nonempty
  obtain ⟨l,hl,el⟩ := before cut p (w ++ r)
  rw [List.append_assoc]
  refine ⟨l,s,?_,by rw [el,e]⟩
  rw [List.append_assoc, ← hs, tokens, hl, List.dropLast_append_of_ne_nil hw]
  rfl

end Scanner

/-- The subword property of nonzero words. -/
structure Level where
  A : Type
  live : List A → Prop
  factor : ∀ (p w r : List A), live (p ++ w ++ r) → live w

/-- A fixed choice of decoding for each literal token. The last condition
is precisely the implication furnished by the expansion homomorphism. -/
structure Layer (D U : Level) where
  width : ℕ
  odd : Odd width
  large : 1 < width
  threshold : ℕ
  bound : ℕ
  cut : D.A → Bool
  decode : List D.A → List U.A
  ends : ∀ w, D.live w → threshold ≤ w.length →
    (lead cut w).length ≤ bound ∧ (suffix cut w).length ≤ bound
  size : ∀ w, D.live w → threshold ≤ w.length →
    ∀ t ∈ tokens cut w, t.length = width * (decode t).length
  survives : ∀ w, D.live w → threshold ≤ w.length →
    U.live ((tokens cut w).flatMap decode)

theorem width_conditions (h : ℕ) : Odd (2 * 2^h + 1) ∧ 1 < 2 * 2^h + 1 :=
  ⟨⟨2^h, rfl⟩, Nat.lt_add_of_pos_left (by positivity)⟩

namespace Layer

variable {D U : Level} (f : Layer D U)

def read (w : List D.A) := (tokens f.cut w).flatMap f.decode

def need (n : ℕ) := max f.threshold (2*f.bound + f.width*n)

private theorem list_length (xs : List (List D.A))
    (h : ∀ t ∈ xs, t.length = f.width * (f.decode t).length) :
    xs.flatten.length = f.width * (xs.flatMap f.decode).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatten_cons,List.length_append,List.flatMap_cons,List.length_append,Nat.mul_add,
      h a (by simp),ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem need_pos {n : ℕ} (hn : 0 < n) : 0 < f.need n := by
  exact lt_of_lt_of_le ((Nat.mul_pos f.odd.pos hn).trans_le (Nat.le_add_left _ _))
    (le_max_right _ _)

theorem read_length {w : List D.A} (h : D.live w) (long : f.threshold ≤ w.length) :
    w.length = (lead f.cut w).length + f.width * (f.read w).length +
      (suffix f.cut w).length := by
  have e := congrArg List.length (decomposition f.cut w).symm
  rw [List.length_append,List.length_append,f.list_length _ (f.size w h long)] at e
  exact e

theorem read_long {w : List D.A} {n : ℕ} (h : D.live w) (long : f.need n ≤ w.length) :
    n ≤ (f.read w).length := by
  obtain ⟨hw,hb⟩ := max_le_iff.mp long
  obtain ⟨hp,hs⟩ := f.ends w h hw
  have e := f.read_length h hw
  by_contra! h'
  have := Nat.mul_lt_mul_of_pos_left h' f.odd.pos
  omega

theorem read_interval (p w r : List D.A) {n : ℕ} (hn : 0 < n)
    (h : D.live (p ++ w ++ r)) (long : f.need n ≤ w.length) :
    ∃ a b, f.read (p ++ w ++ r) = a ++ f.read w ++ b ∧
      (lead f.cut (p ++ w ++ r)).length + f.width*a.length =
        p.length + (lead f.cut w).length := by
  have ht := (max_le_iff.mp long).1
  have ht' : f.threshold ≤ (p ++ w ++ r).length := by simp only [List.length_append]; omega
  have pieces_ne : pieces f.cut w ≠ [] := by
    intro e
    have le := f.read_long (D.factor p w r h) long
    simp [read,tokens,e] at le
    omega
  obtain ⟨l,s,e,pos⟩ := token_interval f.cut p w r pieces_ne
  have ls := f.list_length l (fun t ht => f.size _ h ht' t (by rw [e]; simp [ht]))
  refine ⟨l.flatMap f.decode,s.flatMap f.decode,?_,?_⟩
  · rw [read,e,List.flatMap_append,List.flatMap_append]
    rfl
  · rw [← ls,pos]

end Layer

section Arithmetic

variable {m : ℕ}

/-- Multiplication by d carries an additive phase modulo m to one modulo d*m. -/
def scale (d : ℕ) (x : ZMod m) : ZMod (d*m) := ↑(d*x.val)

theorem scale_add [NeZero m] (d : ℕ) (x : ZMod m) (a : ℕ) :
    scale d (x + (a : ZMod m)) = scale d x + ((d*a : ℕ) : ZMod (d*m)) := by
  have e : (x + (a : ZMod m)).val ≡ x.val + a [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ m).mp (by rw [Nat.cast_add]; simp)
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.mul_left' d)
  rw [Nat.mul_add, Nat.cast_add] at he
  exact he

private theorem offset [NeZero m] {d a p q b : ℕ} (x : ZMod m) (h : p+d*a=b+q) :
    scale d (x+(a : ZMod m)) - (q : ZMod (d*m)) =
      scale d x - (p : ZMod (d*m)) + (b : ZMod (d*m)) := by
  have e := congrArg (fun i : ℕ => (i : ZMod (d*m))) h
  simp only [Nat.cast_add] at e
  have e' : (↑(d*a) : ZMod (d*m)) = ↑b + ↑q - ↑p :=
    eq_sub_of_add_eq (by rw [add_comm]; exact e)
  rw [scale_add,e']
  abel

end Arithmetic

/-- A start phase on literal words. Values on short or zero words are unused. -/
structure Literal (D : Level) (m : ℕ) where
  n : ℕ
  positive : 0 < n
  start : List D.A → ZMod m
  inside : ∀ (p w r : List D.A), D.live (p ++ w ++ r) → n ≤ w.length →
    start w = start (p ++ w ++ r) + ↑p.length

namespace Literal

variable {D U : Level} {m : ℕ}

def trivial (D : Level) : Literal D 1 where
  n := 1
  positive := by decide
  start _ := 0
  inside _ _ _ _ _ := Subsingleton.elim _ _

/-- Lift a phase one level down and subtract the length before the first cut. -/
def descend [NeZero m] (f : Layer D U) (t : Literal U m) : Literal D (f.width*m) where
  n := f.need t.n
  positive := f.need_pos t.positive
  start w := scale f.width (t.start (f.read w)) - ↑(lead f.cut w).length
  inside p w r live long := by
    obtain ⟨a,b,e,pos⟩ := f.read_interval p w r t.positive live long
    have low := f.read_long (D.factor p w r live) long
    have ht := (max_le_iff.mp long).1
    have high : U.live (f.read (p ++ w ++ r)) :=
      f.survives _ live (by simp only [List.length_append]; omega)
    rw [e] at high
    rw [e,t.inside a _ b high low]
    exact offset _ pos

def finish (t : Literal D m) (w : List D.A) : ZMod m := t.start w + ↑w.length

/-- Both outside phases survive and the middle two must coincide. -/
theorem product (t : Literal D m) {u v : List D.A} (hu : t.n ≤ u.length)
    (hv : t.n ≤ v.length) (h : D.live (u ++ v)) :
    t.start (u ++ v) = t.start u ∧ t.finish u = t.start v ∧ t.finish (u ++ v) = t.finish v := by
  have e : t.start u = t.start (u ++ v) := by
    simpa using t.inside [] u v (by simpa) hu
  have e' : t.start v = t.start (u ++ v) + ↑u.length := by
    simpa using t.inside u v [] (by simpa) hv
  refine ⟨e.symm, by rw [finish,e,e'], ?_⟩
  rw [finish,finish,e',List.length_append,Nat.cast_add,add_assoc]

theorem mismatch (t : Literal D m) {u v : List D.A} (hu : t.n ≤ u.length)
    (hv : t.n ≤ v.length) (bad : t.finish u ≠ t.start v) : ¬ D.live (u ++ v) :=
  fun h => bad (t.product hu hv h).2.1

/-- If shifted endpoints meet only after different translations, their
unshifted words cannot have nonzero product (the test in Proposition 6.2). -/
theorem different_offsets (t : Literal D m) {u v : List D.A} (hu : t.n ≤ u.length)
    (hv : t.n ≤ v.length) {a b : ZMod m} (ab : a ≠ b)
    (meet : t.finish u + a = t.start v + b) : ¬ D.live (u ++ v) :=
  t.mismatch hu hv fun e => ab (add_left_cancel (e ▸ meet : t.start v + a = t.start v + b))

end Literal

/-- Both orientations of a length-preserving replacement table. -/
structure Rules (D : Level) where
  k : ℕ
  replace : List D.A → List D.A → Prop
  reverse : ∀ {a b}, replace a b → replace b a
  size : ∀ {a b}, replace a b → a.length = b.length ∧ a.length ≤ k
  keep : ∀ (p r : List D.A) {a b}, replace a b →
    D.live (p ++ a ++ r) → D.live (p ++ b ++ r)

namespace Rules

variable {D : Level} (R : Rules D) {u v : List D.A}

def Step (u v : List D.A) : Prop :=
  ∃ p a b r, u = p ++ a ++ r ∧ v = p ++ b ++ r ∧ R.replace a b

abbrev Reach := Relation.ReflTransGen R.Step

variable {R}

theorem Step.reverse (e : R.Step u v) : R.Step v u := by
  obtain ⟨p,a,b,r,rfl,rfl,h⟩ := e
  exact ⟨p,b,a,r,rfl,rfl,R.reverse h⟩

theorem Step.transport (e : R.Step u v) (live : D.live u) :
    D.live v ∧ u.length = v.length := by
  obtain ⟨p,a,b,r,rfl,rfl,h⟩ := e
  exact ⟨R.keep p r h live,by simp [(R.size h).1]⟩

theorem back (h : R.Reach u v) : R.Reach v u := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact (Relation.ReflTransGen.single e.reverse).trans ih

end Rules

section Invariance

variable {D : Level} {m : ℕ} (R : Rules D) (t : Literal D m)

/-- A replacement of at most k letters leaves a sufficiently long
unchanged prefix or an unchanged suffix at the same offset. -/
theorem one_replacement {u v : List D.A} (e : R.Step u v) (live : D.live u)
    (long : 2*t.n + R.k ≤ u.length) : t.start u = t.start v := by
  obtain ⟨p,a,b,r,rfl,rfl,h⟩ := e
  have next := R.keep p r h live
  obtain ⟨same,small⟩ := R.size h
  simp only [List.length_append] at long
  by_cases hp : t.n ≤ p.length
  · have left : t.start p = t.start (p ++ a ++ r) := by
      simpa using t.inside [] p (a ++ r) (by simpa using live) hp
    have right : t.start p = t.start (p ++ b ++ r) := by
      simpa using t.inside [] p (b ++ r) (by simpa using next) hp
    exact left.symm.trans right
  · have hr : t.n ≤ r.length := by omega
    have left := t.inside (p ++ a) r [] (by simpa using live) hr
    have right := t.inside (p ++ b) r [] (by simpa using next) hr
    simp only [List.append_nil,List.length_append,same] at left right
    exact add_right_cancel (left.symm.trans right)

/-- Simultaneously follow survival and length along the replacement path,
so the one-step argument is applicable at every intermediate word. -/
theorem replacements {u v : List D.A} (e : R.Reach u v) (live : D.live u)
    (long : 2*t.n + R.k ≤ u.length) :
    D.live v ∧ u.length = v.length ∧ t.start u = t.start v := by
  induction e with
  | refl => exact ⟨live,rfl,rfl⟩
  | tail _ e ih =>
    obtain ⟨hw,len,eq⟩ := ih
    obtain ⟨hv,le⟩ := e.transport hw
    exact ⟨hv,len.trans le,eq.trans (one_replacement R t e hw (len ▸ long))⟩

/-- After raising the threshold the two phases are well-defined on classes. -/
structure Phases (R : Rules D) (m : ℕ) extends Literal D m where
  invariant : ∀ {u v}, R.Reach u v → D.live u → n ≤ u.length →
    start u = start v ∧ toLiteral.finish u = toLiteral.finish v

def stabilize : Phases R m where
  n := 2*t.n + R.k
  positive := by have := t.positive; omega
  start := t.start
  inside p w r live long := t.inside p w r live (by omega)
  invariant e live long := by
    obtain ⟨_,len,eq⟩ := replacements R t e live long
    exact ⟨eq,congrArg₂ (· + ·) eq (congrArg Nat.cast len)⟩

variable {R}

def Phases.wordClass (s : Phases R m) :
    Setoid {w : List D.A // D.live w ∧ s.n ≤ w.length} where
  r x y := R.Reach x.val y.val
  iseqv := ⟨fun _ => .refl, fun h => Rules.back h, fun a b => a.trans b⟩

/-- Both coordinates descend through the actual quotient of long live words. -/
def Phases.endpoints (s : Phases R m) : Quotient s.wordClass → ZMod m × ZMod m :=
  Quotient.lift (fun u => (s.start u.val,s.toLiteral.finish u.val)) (by
    intro u v e
    obtain ⟨a,b⟩ := s.invariant e u.property.1 u.property.2
    exact Prod.ext a b)

theorem Phases.endpoints_mk (s : Phases R m) (w : List D.A) (h : D.live w)
    (n : s.n ≤ w.length) :
    s.endpoints (Quotient.mk s.wordClass ⟨w,h,n⟩) = (s.start w,s.start w + ↑w.length) := rfl

end Invariance

/-- The hierarchy is an input. In particular it need not have the same
alphabet, bounds or block size at consecutive levels. -/
structure Hierarchy where
  level : ℕ → Level
  step : ∀ j, Layer (level j) (level (j+1))

namespace Hierarchy

variable (H : Hierarchy)

/-- Product of the d widths starting at level j. -/
def modulus (j d : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev i => (H.step i).width * prev (i+1)) d j

theorem modulus_succ (j d : ℕ) :
    H.modulus j (d+1) = (H.step j).width * H.modulus (j+1) d := rfl

theorem modulus_eq_prod (j d : ℕ) :
    H.modulus j d = ∏ i ∈ Finset.range d, (H.step (j+i)).width := by
  induction d generalizing j with
  | zero => rw [Finset.prod_range_zero]; rfl
  | succ d ih =>
    rw [modulus_succ, ih, Finset.prod_range_succ', mul_comm]
    apply congrArg (· * (H.step j).width)
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun n => (H.step n).width) (show j+1+i = j+(i+1) by omega)

theorem odd (j d : ℕ) : Odd (H.modulus j d) := by
  induction d generalizing j with
  | zero => exact odd_one
  | succ d ih => exact (H.step j).odd.mul (ih (j+1))

theorem lower (j d : ℕ) : 2^d ≤ H.modulus j d := by
  induction d generalizing j with
  | zero => exact le_rfl
  | succ d ih =>
    rw [pow_succ',modulus_succ]
    exact Nat.mul_le_mul (H.step j).large (ih (j+1))

def literal (j d : ℕ) : Literal (H.level j) (H.modulus j d) :=
  Nat.rec (motive := fun b => ∀ i, Literal (H.level i) (H.modulus i b))
    (fun _ => Literal.trivial _)
    (fun b prev i => by
      letI : NeZero (H.modulus (i+1) b) := ⟨(H.odd _ _).pos.ne'⟩
      exact Literal.descend (m := H.modulus (i+1) b) (H.step i) (prev (i+1))) d j

/-- Lemma 2.3. Depth d+1 means the product of widths 0 through d. -/
def phases (R : Rules (H.level 0)) (d : ℕ) : Phases R (H.modulus 0 (d+1)) :=
  stabilize R (H.literal 0 (d+1))

theorem arbitrarily_large (R : Rules (H.level 0)) (bound : ℕ) :
    ∃ m, bound < m ∧ Odd m ∧ Nonempty (Phases R m) :=
  ⟨H.modulus 0 (bound+1), (Nat.lt_succ_self bound).trans
    (Nat.lt_two_pow_self.trans_le (H.lower 0 (bound+1))), H.odd _ _, ⟨H.phases R bound⟩⟩

end Hierarchy

section Expansion

variable {D U : Level} {R S : Type} [MonoidWithZero R] [MonoidWithZero S]

/-- It suffices to check the expansion equation on individual tokens:
a zero upstairs would force a zero downstairs, even with both ends present. -/
theorem decode_survives (cut : D.A → Bool) (decode : List D.A → List U.A)
    (lo : D.A → R) (hi : U.A → S) (expand : S →*₀ R)
    (down : ∀ w, D.live w → (w.map lo).prod ≠ 0)
    (up : ∀ u, (u.map hi).prod ≠ 0 → U.live u)
    (w : List D.A) (live : D.live w)
    (eq : ∀ t ∈ tokens cut w, (t.map lo).prod = expand ((decode t).map hi).prod) :
    U.live ((tokens cut w).flatMap decode) := by
  have join (ts : List (List D.A)) (e : ∀ t ∈ ts,
      (t.map lo).prod = expand ((decode t).map hi).prod) :
      (ts.flatten.map lo).prod = expand ((ts.flatMap decode).map hi).prod := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatten_cons,List.map_append,List.prod_append,List.flatMap_cons,
        List.map_append,List.prod_append,map_mul,e t (by simp),
        ih (fun x hx => e _ (List.mem_cons_of_mem _ hx))]
  apply up
  intro zero
  apply down w live
  conv_lhs => rw [← decomposition cut w]
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append,join _ eq,
    zero,map_zero,mul_zero,zero_mul]

end Expansion

section TransferTable

/-- The project tables use length at most two. The abstract rulebook above
allows any common bound k. -/
def fromTable {A : Type} (T : Transfer.Table A) : Level where
  A := A
  live := T.Survives
  factor p _ r h := h.factor p r

def rulebook {A : Type} (T : Transfer.Table A) : Rules (fromTable T) where
  k := 2
  replace := T.replace
  reverse := T.reverse
  size h := ⟨(T.size h).2.2,(T.size h).2.1⟩
  keep p r a b h live :=
    Transfer.Table.Survives.follow live (.single ⟨p,a,b,r,rfl,rfl,h⟩)

theorem table_invariant {A : Type} {T : Transfer.Table A} {m : ℕ}
    (s : Phases (rulebook T) m) {u v : List A} (h : T.Reach u v)
    (hu : T.Survives u) (len : s.n ≤ u.length) :
    s.start u = s.start v ∧ s.toLiteral.finish u = s.toLiteral.finish v :=
  s.invariant h hu len

end TransferTable

/-- Compatible phases for any requested lower bound on the odd modulus.
All length hypotheses refer to the same threshold N. -/
theorem long_words (H : Hierarchy) (R : Rules (H.level 0)) (bound : ℕ) :
    ∃ m N : ℕ, bound < m ∧ Odd m ∧ 0 < N ∧
      ∃ σ τ : List (H.level 0).A → ZMod m,
        (∀ w, τ w = σ w + ↑w.length) ∧
        (∀ u v, R.Reach u v → (H.level 0).live u → N ≤ u.length →
          σ u = σ v ∧ τ u = τ v) ∧
        (∀ p w r, (H.level 0).live (p ++ w ++ r) → N ≤ w.length →
          σ w = σ (p ++ w ++ r) + ↑p.length) ∧
        (∀ u v, N ≤ u.length → N ≤ v.length → (H.level 0).live (u ++ v) →
          σ (u ++ v) = σ u ∧ τ u = σ v ∧ τ (u ++ v) = τ v) ∧
        (∀ u v, N ≤ u.length → N ≤ v.length → τ u ≠ σ v → ¬ (H.level 0).live (u ++ v)) ∧
        (∀ u v, N ≤ u.length → N ≤ v.length → ∀ a b : ZMod m, a ≠ b →
          τ u + a = σ v + b → ¬ (H.level 0).live (u ++ v)) := by
  obtain ⟨m,hm,ho,⟨s⟩⟩ := H.arbitrarily_large R bound
  exact ⟨m,s.n,hm,ho,s.positive,s.start,s.toLiteral.finish,fun _ => rfl,
    fun _ _ => s.invariant,s.inside,fun _ _ => s.toLiteral.product,
    fun _ _ => s.toLiteral.mismatch,
    fun _ _ hu hv _ _ => s.toLiteral.different_offsets hu hv⟩

end
end ShortGroups.OddPhases
