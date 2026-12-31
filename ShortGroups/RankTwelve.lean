import ShortGroups.Monomials
import ShortGroups.Tietze
import ShortGroups.Data
import Mathlib.Data.List.Sublists

/-!
Printing a Steinberg presentation in rank twelve. A polynomial over the
two-element field is a list of words, with addition given by concatenation.
In addition to the monomials of degree at most two, give names to the
suffixes of the input words. A suffix of positive length is a single
commutator of the first letter with the next suffix.
-/

namespace ShortGroups.RankTwelve
noncomputable section
open Steinberg Paper

abbrev Polynomial := List (List ℕ)
abbrev Equations := List Polynomial
abbrev Pair := Root 12
abbrev Name := Pair × List ℕ
abbrev Row := Paper.Word Name
abbrev Table := List Row

def Well (d : ℕ) (s : Equations) : Prop := ∀ w ∈ s.flatten, ∀ i ∈ w, i < d

def points : List Pair := Finset.univ.toList

theorem mem_points (p : Pair) : p ∈ points := by simp [points]
theorem point_count : points.length = 132 := by simp [points,root_count]

def short (d : ℕ) := Search.Raw.lists (List.range d) 2
def suffixes (s : Equations) := s.flatten.flatMap List.tails
def support (d : ℕ) (s : Equations) := short d ++ suffixes s
def names (d : ℕ) (s : Equations) := points.flatMap fun p => (support d s).map (p,·)

def square (p : Pair) (w : List ℕ) : Row := [((p,w),true),((p,w),true)]
def comm (a b : Name) : Row := [(a,true),(b,true),(a,false),(b,false)]
def product (a b c : Name) : Row := [(a,true),(b,true),(a,false),(b,false),(c,false)]

def comparePair (p q : Pair) (u v : List ℕ) : Row :=
  if p.col ≠ q.row ∧ p.row ≠ q.col then comm (p,u) (q,v)
  else if h : p.col = q.row ∧ p.row ≠ q.col ∧ u.length + v.length ≤ 2 then
    product (p,u) (q,v) (⟨p.row,q.col,h.2.1⟩,u ++ v)
  else []

def via (p : Pair) := (Family.spare (by decide : 3 ≤ 12) p.row p.col).choose
def first (p : Pair) : Pair :=
  ⟨p.row,via p,(Family.spare (by decide : 3 ≤ 12) p.row p.col).choose_spec.1⟩
def rest (p : Pair) : Pair :=
  ⟨via p,p.col,(Family.spare (by decide : 3 ≤ 12) p.row p.col).choose_spec.2⟩

def link (p : Pair) : List ℕ → Row
  | [] => []
  | a :: w => product (first p,[a]) (rest p,w) (p,a::w)

def impose (p : Pair) (r : Polynomial) : Row := r.map fun w => ((p,w),true)

def pairs (d : ℕ) (p q : Pair) : Table :=
  (short d).flatMap fun u => (short d).map (comparePair p q u)

def block (d : ℕ) (s : Equations) (p : Pair) : Table :=
  (short d).map (square p) ++ points.flatMap (pairs d p) ++
    (suffixes s).map (link p) ++ s.map (impose p)

def rows (d : ℕ) (s : Equations) : Table := points.flatMap (block d s)

variable {d : ℕ} {s : Equations} {w : List ℕ}

theorem mem_short : w ∈ short d ↔ w.length ≤ 2 ∧ ∀ i ∈ w, i < d := by
  simp [short,Search.Raw.mem_lists]

theorem short_typed (w : ShortWord (Fin d)) : w.val.map Fin.val ∈ short d :=
  mem_short.mpr ⟨by simpa using w.property.trans (by decide : 1 ≤ 2),by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt⟩

theorem mem_suffixes : w ∈ suffixes s ↔ ∃ z ∈ s.flatten, w <:+ z := by
  simp [suffixes,List.mem_tails]

theorem suffix_valid (hs : Well d s) (hw : w ∈ suffixes s) : ∀ i ∈ w, i < d := by
  obtain ⟨z,hz,h⟩ := mem_suffixes.mp hw
  exact fun i hi => hs z hz i (h.subset hi)

theorem tail_mem {a : ℕ} (h : a::w ∈ suffixes s) : w ∈ suffixes s := by
  obtain ⟨z,hz,hs⟩ := mem_suffixes.mp h
  exact mem_suffixes.mpr ⟨z,hz,(List.suffix_cons a w).trans hs⟩

theorem mem_names {p : Pair} : (p,w) ∈ names d s ↔ w ∈ support d s := by
  simp [names,mem_points]

theorem short_named {p : Pair} (h : w ∈ short d) : (p,w) ∈ names d s :=
  mem_names.mpr (List.mem_append_left _ h)

theorem suffix_named {p : Pair} (h : w ∈ suffixes s) : (p,w) ∈ names d s :=
  mem_names.mpr (List.mem_append_right _ h)

theorem each_row {P : Row → Prop} :
    (∀ r ∈ rows d s, P r) ↔
    ∀ p, (∀ u ∈ short d, P (square p u)) ∧
      (∀ q, ∀ u ∈ short d, ∀ v ∈ short d, P (comparePair p q u v)) ∧
      (∀ w ∈ suffixes s, P (link p w)) ∧
      (∀ r ∈ s, P (impose p r)) := by
  simp only [rows,List.forall_mem_flatMap,mem_points,true_implies,block,List.forall_mem_append,
    List.forall_mem_map,pairs,and_assoc]

theorem named_rows (hs : Well d s) :
    ∀ r ∈ rows d s, ∀ z ∈ r, z.1 ∈ names d s := by
  rw [each_row]
  intro p
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    simp [square,short_named hu]
  · intro q u hu v hv
    rw [comparePair]
    split
    · simp [comm,short_named hu,short_named hv]
    split
    next h =>
      have huv : u ++ v ∈ short d := by
        apply mem_short.mpr
        exact ⟨by rw [List.length_append]; exact h.2.2,fun i hi =>
          (List.mem_append.mp hi).elim ((mem_short.mp hu).2 i) ((mem_short.mp hv).2 i)⟩
      simp [product,short_named hu,short_named hv,short_named huv]
    · simp
  · rintro (_|⟨a,w⟩) hw
    · simp [link]
    have ha : [a] ∈ short d :=
      mem_short.mpr ⟨by simp,by simpa using suffix_valid hs hw a List.mem_cons_self⟩
    simp [link,product,short_named ha,suffix_named hw,suffix_named (tail_mem hw)]
  · intro r hr z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact suffix_named (mem_suffixes.mpr
      ⟨_,List.mem_flatten.mpr ⟨_,hr,hv⟩,List.suffix_refl _⟩)

variable {G : Type} [Group G]

theorem comm_ok (g : Name → G) (a b : Name) :
    value g (comm a b) = 1 ↔ g a * g b = g b * g a := by
  rw [← mul_inv_eq_one (a := g a * g b)]
  simp [value,comm,mul_assoc]

theorem product_ok (g : Name → G) (a b c : Name) :
    value g (product a b c) = 1 ↔ g a * g b = g c * (g b * g a) := by
  rw [← mul_inv_eq_one (a := g a * g b)]
  simp [value,product,mul_assoc]

abbrev Base (d : ℕ) := FreeAlgebra (ZMod 2) (Fin d)

def letter (d i : ℕ) : Base d :=
  if h : i < d then FreeAlgebra.ι (ZMod 2) ⟨i,h⟩ else 0

def term (d : ℕ) (u : List ℕ) : Base d := (u.map (letter d)).prod
def poly (d : ℕ) (v : Polynomial) : Base d := (v.map (term d)).sum
def equations (d : ℕ) (s : Equations) : Set (Base d) := poly d '' {r | r ∈ s}
abbrev RingOf (d : ℕ) (s : Equations) := (TwoSidedIdeal.span (equations d s)).ringCon.Quotient
abbrev GroupOf (d : ℕ) (s : Equations) := St 12 (RingOf d s)
def proj (d : ℕ) (s : Equations) : Base d →+* RingOf d s :=
  (TwoSidedIdeal.span (equations d s)).ringCon.mk'

theorem proj_zero {x : Base d} (hx : x ∈ equations d s) : proj d s x = 0 :=
  (TwoSidedIdeal.span (equations d s)).ringCon.eq.mpr (TwoSidedIdeal.subset_span hx)

theorem term_word (w : ShortWord (Fin d)) : term d (w.val.map Fin.val) = monomial w := by
  simp [term,List.map_map,Function.comp_def,letter,monomial]

theorem term_append (u v : List ℕ) : term d (u ++ v) = term d u * term d v := by
  simp [term]

def interpret (f : Family 12 (Base d) G) (a : Name) := f.x a.1 (term d a.2)

theorem impose_value (f : Family 12 (Base d) G) (p : Pair) (r : Polynomial) :
    value (interpret f) (impose p r) = f.x p (poly d r) := by
  induction r with
  | nil => simp [value,impose,poly,Family.at_zero]
  | cons w r ih =>
    change f.x p (term d w) * value (interpret f) (impose p r) = _
    rw [ih,← Family.add]
    rfl

theorem satisfies (f : Family 12 (Base d) G)
    (kill : ∀ x ∈ equations d s, ∀ p, f.x p x = 1) :
    ∀ r ∈ rows d s, value (interpret f) r = 1 := by
  rw [each_row]
  intro p
  refine ⟨?_,?_,?_,?_⟩
  · intro u _
    have e : (1 : Base d) + 1 = 0 := by
      simpa using congrArg (algebraMap (ZMod 2) (Base d))
        (show (1 : ZMod 2) + 1 = 0 by decide)
    have h : term d u + term d u = 0 := by
      rw [← one_mul (term d u),← add_mul,e,zero_mul]
    simp [square,value,interpret,← Family.add,h,Family.at_zero]
  · rintro ⟨j,k,jk⟩ u _ v _
    rw [comparePair]
    split
    next h => exact (comm_ok _ _ _).mpr (f.commute _ _ h.1 h.2 _ _)
    split
    next h =>
      have e : p.col = j := h.1
      subst j
      rw [product_ok]
      simp only [interpret,term_append]
      exact f.prod _ _ _ p.ne jk h.2.1 _ _
    · rfl
  · rintro (_|⟨a,w⟩) _
    · rfl
    rw [link,product_ok]
    change f.x (first p) _ * f.x (rest p) _ =
      f.x p (term d ([a] ++ w)) * _
    rw [term_append]
    exact f.prod _ _ _ (first p).ne (rest p).ne p.ne _ _
  · intro r hr
    rw [impose_value]
    exact kill _ ⟨r,hr,rfl⟩ p

variable (g : Name → G) (h : ∀ r ∈ rows d s, value g r = 1)

def read (g : Name → G) (h : ∀ r ∈ rows d s, value g r = 1) : ShortFamily (Fin d) G 7 where
  x p w := g (p,w.val.map Fin.val)
  square p u := by
    simpa [square,value] using ((each_row.mp h) p).1 _ (short_typed u)
  commute p q h₁ h₂ u v := by
    have e := ((each_row.mp h) p).2.1 q _ (short_typed u) _ (short_typed v)
    rwa [comparePair,if_pos ⟨h₁,h₂⟩,comm_ok] at e
  prod i j k ij jk ik u v huv := by
    have e := ((each_row.mp h) ⟨i,j,ij⟩).2.1 ⟨j,k,jk⟩ _ (short_typed u) _ (short_typed v)
    rw [comparePair,if_neg (by simp),dif_pos ⟨rfl,ik,by simpa using huv.trans (by decide : 1 ≤ 2)⟩,product_ok] at e
    simpa only [List.map_append] using e

include h in
private theorem agree_typed (p : Pair) (w : ShortWord (Fin d)) :
    interpret (read g h).extend (p,w.val.map Fin.val) = g (p,w.val.map Fin.val) := by
  rw [interpret,term_word,(read g h).extend_x]
  rfl

include h in
/-- Both the degree-two table and the suffix rows give this same product. -/
private theorem agree_cons (p : Pair) {a : ℕ} (ha : a < d)
    (tail : interpret (read g h).extend (rest p,w) = g (rest p,w))
    (e : value g (link p (a::w)) = 1) :
    interpret (read g h).extend (p,a::w) = g (p,a::w) := by
  have head : interpret (read g h).extend (first p,[a]) = g (first p,[a]) :=
    agree_typed g h (first p) ⟨[⟨a,ha⟩],by simp⟩
  rw [link,product_ok,← head,← tail] at e
  apply mul_right_cancel (b := _)
  exact (e.symm.trans (by
    simp only [interpret]
    rw [show a::w = [a] ++ w by rfl,term_append]
    exact (read g h).extend.prod _ _ _ (first p).ne (rest p).ne p.ne _ _)).symm

include h in
theorem agree_short {u : List ℕ} (hu : u ∈ short d) (p : Pair) :
    interpret (read g h).extend (p,u) = g (p,u) := by
  induction u generalizing p with
  | nil => exact agree_typed g h p ⟨[],by simp⟩
  | cons a w ih =>
    obtain ⟨l,b⟩ := mem_short.mp hu
    have ha := b a List.mem_cons_self
    have hw : w ∈ short d := mem_short.mpr
      ⟨(Nat.le_succ w.length).trans l,fun i hi => b i (List.mem_cons_of_mem _ hi)⟩
    apply agree_cons g h p ha (ih hw (rest p))
    have h₁ : [a] ∈ short d := mem_short.mpr ⟨by simp,by simpa using ha⟩
    have e := ((each_row.mp h) (first p)).2.1 (rest p) _ h₁ _ hw
    rw [comparePair,if_neg (by simp [first,rest]),
      dif_pos ⟨rfl,p.ne,by simpa [Nat.add_comm] using l⟩] at e
    exact e

include h in
theorem agree_suffix (hs : Well d s) {u : List ℕ} (hu : u ∈ suffixes s) (p : Pair) :
    interpret (read g h).extend (p,u) = g (p,u) := by
  induction u generalizing p with
  | nil => exact agree_typed g h p ⟨[],by simp⟩
  | cons a w ih =>
    exact agree_cons g h p (suffix_valid hs hu a List.mem_cons_self)
      (ih (tail_mem hu) (rest p)) (((each_row.mp h) p).2.2.1 _ hu)

include h in
theorem agree (hs : Well d s) {a : Name} (ha : a ∈ names d s) :
    interpret (read g h).extend a = g a := by
  obtain ⟨p,u⟩ := a
  exact (List.mem_append.mp (mem_names.mp ha)).elim
    (fun hu => agree_short g h hu p) (fun hu => agree_suffix g h hs hu p)

def symbols (d : ℕ) (s : Equations) (a : Name) : GroupOf d s :=
  (roots 12 (RingOf d s)).x a.1 (proj d s (term d a.2))

theorem valid (d : ℕ) (s : Equations) : ∀ r ∈ rows d s, value (symbols d s) r = 1 := by
  apply satisfies ((roots 12 (RingOf d s)).pull (proj d s))
  intro x hx p
  change (roots 12 (RingOf d s)).x p (proj d s x) = 1
  rw [proj_zero hx,Family.at_zero]

include h in
theorem lift (hs : Well d s) :
    ∃ φ : GroupOf d s →* G, ∀ a ∈ names d s, φ (symbols d s a) = g a := by
  have kill : ∀ x ∈ equations d s, ∀ p, (read g h).extend.x p x = 1 := by
    rintro _ ⟨r,hr,rfl⟩ p
    have e : value (interpret (read g h).extend) (impose p r) = value g (impose p r) := by
      unfold value
      apply congrArg List.prod
      apply List.map_congr_left
      intro a ha
      have hm : impose p r ∈ rows d s :=
        (each_row.mp (fun t (ht : t ∈ rows d s) => ht) p).2.2.2 r hr
      rw [agree g h hs (named_rows hs _ hm _ ha)]
    rw [← impose_value,e,h]
    exact ((each_row.mp (fun t (ht : t ∈ rows d s) => ht)) p).2.2.2 r hr
  refine ⟨((read g h).extend.descend (by decide) kill).lift,?_⟩
  intro a ha
  rw [symbols,Family.lift_x]
  exact agree g h hs ha

theorem unique (φ ψ : GroupOf d s →* G)
    (e : ∀ a ∈ names d s, φ (symbols d s a) = ψ (symbols d s a)) : φ = ψ := by
  have E : φ.comp (reduce 12 (equations d s)) = ψ.comp (reduce 12 (equations d s)) := by
    apply short_hom_ext (extra := 7)
    intro p w
    have h := e (p,w.val.map Fin.val) (short_named (short_typed w))
    rw [symbols,term_word] at h
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,reduce_x]
    exact h
  exact MonoidHom.ext fun x => by
    obtain ⟨y,rfl⟩ := reduce_surjective 12 (equations d s) x
    exact DFunLike.congr_fun E y

end
end ShortGroups.RankTwelve
