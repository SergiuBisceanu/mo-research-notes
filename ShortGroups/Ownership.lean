import ShortGroups.Transfer

/-!
Between two cuts the nearest-neighbour grammar forces one of three shapes.
Counting positions with the second-block flag shows that the interval
contains one or two entire blocks. No legality of a simulated run is assumed.
-/

namespace ShortGroups.Ownership

open Transfer

inductive Mark
  | idle
  | left
  | cursor
  | head
  | right
  deriving DecidableEq

def Shape (w : List Mark) : Prop :=
  (∃ n, w = List.replicate n .idle) ∨
  (∃ i j, w = List.replicate i .left ++ (.cursor :: List.replicate j .idle)) ∨
  (∃ i j, w = List.replicate i .left ++ (.head :: List.replicate j .right))

def Inside : Mark → Mark → Prop
  | .idle, b | .cursor, b => b = .idle
  | .left, b => b = .left ∨ b = .cursor ∨ b = .head
  | .head, b | .right, b => b = .right


private def Active (w : List Mark) : Prop :=
  (∃ i j, w = List.replicate i .left ++ (.cursor :: List.replicate j .idle)) ∨
  (∃ i j, w = List.replicate i .left ++ (.head :: List.replicate j .right))

private def Follows (a : Mark) (p : List Mark) : Prop :=
  match a with
  | .idle | .cursor => ∃ j, p = List.replicate j .idle
  | .head | .right => ∃ j, p = List.replicate j .right
  | .left => Active p

private theorem next {a b : Mark} {p : List Mark} (ab : Inside a b)
    (tail : Follows b p) : Follows a (b :: p) := by
  cases a with
  | idle | cursor =>
    change b = .idle at ab
    subst b
    obtain ⟨j,rfl⟩ := tail
    exact ⟨j+1,by rw [List.replicate_succ]⟩
  | head | right =>
    change b = .right at ab
    subst b
    obtain ⟨j,rfl⟩ := tail
    exact ⟨j+1,by rw [List.replicate_succ]⟩
  | left =>
    change b = .left ∨ b = .cursor ∨ b = .head at ab
    rcases ab with rfl | rfl | rfl
    · rcases tail with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
      · exact Or.inl ⟨i+1,j,by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨i+1,j,by simp [List.replicate_succ]⟩
    · obtain ⟨j,rfl⟩ := tail
      exact Or.inl ⟨0,j,rfl⟩
    · obtain ⟨j,rfl⟩ := tail
      exact Or.inr ⟨0,j,rfl⟩

private theorem classify {a : Mark} {p : List Mark} (h : Follows a p) (start : a ≠ .right) :
    Shape (a :: p) := by
  cases a with
  | right => exact (start rfl).elim
  | idle =>
    obtain ⟨j,rfl⟩ := h
    exact Or.inl ⟨j+1,by rw [List.replicate_succ]⟩
  | left =>
    rcases h with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
    · exact Or.inr (Or.inl ⟨i+1,j,by simp [List.replicate_succ]⟩)
    · exact Or.inr (Or.inr ⟨i+1,j,by simp [List.replicate_succ]⟩)
  | cursor =>
    obtain ⟨j,rfl⟩ := h
    exact Or.inr (Or.inl ⟨0,j,rfl⟩)
  | head =>
    obtain ⟨j,rfl⟩ := h
    exact Or.inr (Or.inr ⟨0,j,rfl⟩)

variable {A B : Type} {L : ℕ} {T : Table A} {f : Layout A L} {m : A → Mark}

/-- Only one-cell and two-cell syntax checks. -/
structure Grammar (T : Table A) (f : Layout A L) (m : A → Mark) : Prop where
  position : ∀ a b, ¬ f.Fits a b → T.zero [a,b]
  first : ∀ a, f.cut a → m a = .right → T.zero [a]
  last : ∀ a b, f.cut b → m a = .left → T.zero [a,b]
  joined : ∀ a b, ¬ f.cut b → ¬ Inside (m a) (m b) → T.zero [a,b]

namespace Grammar

variable (G : Grammar T f m) {a b : A} {p : List A}
include G

private theorem link {a b : A} (h : T.Survives [a,b]) :
    f.Fits a b ∧ (f.pos b).val = ((f.pos a).val + 1) % L := by
  have ab : f.Fits a b := by
    by_contra hb
    exact h.unexposed ⟨[],[a,b],[],rfl,G.position _ _ hb⟩
  refine ⟨ab,?_⟩
  rcases ab with ⟨e,_⟩ | ⟨u,v,_⟩
  · rw [← e,Nat.mod_eq_of_lt (f.pos b).isLt]
  · rw [u,v,Nat.mod_self]

private theorem interval (hb : f.cut b) (mid : Uncut f.cut p)
    (h : T.Survives (a :: (p ++ [b]))) :
    Follows (m a) (p.map m) ∧ f.rank a + p.length < 2*L ∧
      (f.pos b).val = ((f.pos a).val + (a :: p).length) % L := by
  induction p generalizing a with
  | nil =>
    have hn : m a ≠ .left := fun hl =>
      h.unexposed ⟨[],[a,b],[],rfl,G.last _ _ hb hl⟩
    refine ⟨?_,f.bounded a,(G.link h).2⟩
    cases e : m a <;> first | exact ⟨0,rfl⟩ | exact (hn e).elim
  | cons c p ih =>
    have ac : T.Survives [a,c] := Table.Survives.prefix (y := p ++ [b]) h
    have nc := mid c List.mem_cons_self
    have inside : Inside (m a) (m c) := by
      by_contra no
      exact ac.unexposed ⟨[],[a,c],[],rfl,G.joined _ _ nc no⟩
    have rise := f.increases (G.link ac).1 nc
    obtain ⟨tail,lt,eq⟩ := ih (a := c) (fun d hd => mid d (List.mem_cons_of_mem _ hd))
      (Table.Survives.suffix (x := [a]) h)
    refine ⟨next inside tail,by rw [List.length_cons]; omega,?_⟩
    rw [eq,(G.link ac).2,Nat.mod_add_mod]
    simp only [List.length_cons]
    congr 1
    omega

/-- All end losses are external to this interval. -/
theorem between (ha : f.cut a) (hb : f.cut b) (mid : Uncut f.cut p)
    (h : T.Survives (a :: (p ++ [b]))) :
    Shape ((a :: p).map m) ∧ ((a :: p).length = L ∨ (a :: p).length = 2*L) := by
  obtain ⟨tail,lt,eq⟩ := G.interval hb mid h
  have st : m a ≠ .right := fun e => h.unexposed ⟨[],[a],p ++ [b],rfl,G.first _ ha e⟩
  refine ⟨classify tail st,?_⟩
  rw [ha.1,hb.1,zero_add] at eq
  have ub : (a :: p).length ≤ 2*L := by rw [List.length_cons]; omega
  have pos : 0 < (a :: p).length := List.length_pos_of_ne_nil (by simp)
  by_cases small : (a :: p).length < L
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  by_cases big : (a :: p).length = 2*L
  · exact Or.inr big
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

def cuts {C : Code A B L}
    (restore : ∀ {a p b}, f.cut a → Uncut f.cut p → f.cut b →
      T.Survives (a :: (p ++ [b])) → Shape ((a :: p).map m) →
      ((a :: p).length = L ∨ (a :: p).length = 2*L) →
      ∃ y u, T.Reach (a :: p) y ∧ C.enc y u) : Cuts T C :=
  f.cuts G.position fun ha hm hb h =>
    (G.between ha hb hm h).elim (restore ha hm hb h)

end Grammar
end ShortGroups.Ownership
