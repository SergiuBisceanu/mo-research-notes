import ShortGroups.WrongRows

/-!
Projecting long entries to matrices. A product of elementary matrices
has the form I+D. The entries of D are finite sums of nonempty products
of the original entries, so we only have to project long words.
-/

namespace ShortGroups.Steinberg.Congruence.Offsets

open OAI.SourceBurnside OAI.SourceBurnside.Steinberg

noncomputable section

variable {R S : Type} [Ring R] [Ring S] {A : Type} {T : Transfer.Table A} {N n : ℕ}
    {a : A → R} {b : List A → S}

/-- A multiplicative assignment on the long words, compatible with the
word equations. No value at the empty word is required. -/
structure Projection (T : Transfer.Table A) (N : ℕ) (b : List A → S) : Prop where
  mul : ∀ u v : List A, N ≤ u.length → N ≤ v.length → b (u ++ v) = b u * b v
  dead : ∀ w : List A, N ≤ w.length → ¬T.Survives w → b w = 0
  path : ∀ u v : List A, N ≤ u.length → T.Survives u → T.Reach u v → b u = b v

namespace Projection

variable (p : Projection T N b)

def Related (N : ℕ) (a : A → R) (b : List A → S) (r : R) (s : S) : Prop :=
  ∃ w : List (List A), (∀ u ∈ w, N ≤ u.length) ∧ (w.map (value a)).sum = r ∧ (w.map b).sum = s

theorem zero : Related N a b 0 0 := ⟨[],by simp,rfl,rfl⟩

theorem add {r x : R} {s y : S} (h : Related N a b r s) (k : Related N a b x y) :
    Related N a b (r+x) (s+y) := by
  obtain ⟨u,hu,rfl,rfl⟩ := h
  obtain ⟨v,hv,rfl,rfl⟩ := k
  exact ⟨u ++ v,fun i hi => (List.mem_append.mp hi).elim (hu i) (hv i),by simp,by simp⟩

theorem one_word {w : List A} (hw : N ≤ w.length) : Related N a b (value a w) (b w) :=
  ⟨[w],by simpa using hw,by simp,by simp⟩

theorem sum {I : Type} {f : I → R} {g : I → S} (u : Finset I)
    (h : ∀ i, Related N a b (f i) (g i)) : Related N a b (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (zero (N:=N) (a:=a) (b:=b))
  | insert i u hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact add (h i) ih

include p

theorem multiply_left {u : List A} (hu : N ≤ u.length) {x : R} {y : S}
    (h : Related N a b x y) : Related N a b (value a u * x) (b u * y) := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  induction w with
  | nil => simpa using (zero (N:=N) (a:=a) (b:=b))
  | cons v w ih =>
    have hv := hw v (List.mem_cons_self ..)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,mul_add,
      ← value_append,← p.mul u v hu hv]
    exact add (one_word (by rw [List.length_append]; omega))
      (ih fun i hi => hw i (List.mem_cons_of_mem _ hi))

theorem multiply {r x : R} {s y : S} (h : Related N a b r s) (k : Related N a b x y) :
    Related N a b (r*x) (s*y) := by
  obtain ⟨w,hw,rfl,rfl⟩ := h
  induction w with
  | nil => simpa using (zero (N:=N) (a:=a) (b:=b))
  | cons v w ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul,add_mul]
    exact add (p.multiply_left (hw v (List.mem_cons_self ..)) k)
      (ih fun i hi => hw i (List.mem_cons_of_mem _ hi))

theorem detects [CharP R 2] [CharP S 2] (ha : Span.Rules T a) (ht : Cut.Tests T a)
    {s : S} (h : Related N a b 0 s) : s = 0 := by
  obtain ⟨w,hw,h₀,rfl⟩ := h
  suffices ∀ D, ∀ w : List (List A), w.length ≤ D → (∀ u ∈ w, N ≤ u.length) →
      (w.map (value a)).sum = 0 → (w.map b).sum = 0 from this _ w le_rfl hw h₀
  intro D
  induction D with
  | zero =>
    intro w h
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e]
  | succ D ih =>
    rintro (_|⟨u,w⟩) len bound he
    · rfl
    have hu := bound u (List.mem_cons_self ..)
    have hw' (v) (hv : v ∈ w) := bound v (List.mem_cons_of_mem _ hv)
    rw [List.map_cons,List.sum_cons] at he ⊢
    by_cases h : T.Survives u
    · obtain ⟨f,hf,hs⟩ := ht u h
      have ex : ∃ v ∈ w, T.Reach u v := by
        by_contra! contra
        have hz : (w.map (f ∘ value a)).sum = 0 := by
          apply List.sum_eq_zero
          intro r hr
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
          exact hs _ (contra _ hv)
        have eq := congrArg f he
        rw [map_add,map_zero,hf,map_list_sum,List.map_map,hz,add_zero] at eq
        exact one_ne_zero eq
      obtain ⟨v,hv,e⟩ := ex
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
      have cancel {G : Type} [Ring G] [CharP G 2] (d : List A → G)
          (eq : d u = d v) :
          d u + ((l ++ v::r).map d).sum = ((l ++ r).map d).sum := by
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,← eq]
        rw [add_left_comm,← add_assoc (d u),CharTwo.add_self_eq_zero,zero_add]
      rw [cancel b (p.path u v hu h e)]
      rw [cancel (value a) (Cut.value_reach ha e)] at he
      apply ih (l ++ r) _ _ he
      · simp only [List.length_append,List.length_cons] at len ⊢; omega
      intro q hq
      exact hw' q (by simp only [List.mem_append,List.mem_cons] at hq ⊢; tauto)
    rw [p.dead u hu h,zero_add]
    have z : value a u = 0 := by by_contra ne; exact h (ha.survives ne)
    rw [z,zero_add] at he
    exact ih w (by simpa using len) hw' he

def liftWord (b : List A → S) (w : List (Root n × List A)) : St n S :=
  (w.map fun d => x d.1 (b d.2)).prod

theorem deviations (a : A → R) (w : List (Root n × List A)) (hw : ∀ d ∈ w, N ≤ d.2.length) :
    ∃ U : Mat n R, ∃ V : Mat n S, matrix n R (word a w) = 1 + U ∧
      matrix n S (liftWord b w) = 1 + V ∧ ∀ i j, Related N a b (U i j) (V i j) := by
  induction w with
  | nil => exact ⟨0,0,by simp [word],by simp [liftWord],fun _ _ => zero⟩
  | cons d w ih =>
    obtain ⟨U,V,hu,hv,hr⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    let X := Matrix.single d.1.row d.1.col (value a d.2)
    let Y := Matrix.single d.1.row d.1.col (b d.2)
    have hxy (i j : Fin n) : Related N a b (X i j) (Y i j) := by
      unfold X Y
      rw [OAI.SourceBurnside.single_apply,OAI.SourceBurnside.single_apply]
      split
      · exact one_word (hw d (List.mem_cons_self ..))
      exact zero
    refine ⟨U + (X + X*U),V + (Y + Y*V),?_,?_,?_⟩
    · change matrix n R ((roots n R).x d.1 (value a d.2) * word a w) = _
      rw [map_mul,matrix_x,hu,add_mul,one_mul,mul_add,mul_one,add_assoc]
    · change matrix n S ((roots n S).x d.1 (b d.2) * liftWord b w) = _
      rw [map_mul,matrix_x,hv,add_mul,one_mul,mul_add,mul_one,add_assoc]
    intro i j
    simp only [Matrix.add_apply,Matrix.mul_apply]
    exact add (hr i j) (add (hxy i j) (sum _ (fun k => p.multiply (hxy i k) (hr k j))))

theorem kernel [CharP R 2] [CharP S 2] (ha : Span.Rules T a) (ht : Cut.Tests T a)
    (w : List (Root n × List A)) (hw : ∀ d ∈ w, N ≤ d.2.length)
    (h : Elementary.representation (word a w) = 1) :
    Elementary.representation (liftWord b w) = 1 := by
  obtain ⟨U,V,hu,hv,hr⟩ := p.deviations a w hw
  rw [← Elementary.to_matrix,h,Units.val_one,eq_comm,add_eq_left] at hu
  subst U
  have he : V = 0 := Matrix.ext (fun i j => p.detects ha ht (hr i j))
  apply Units.ext
  rw [Elementary.to_matrix,hv,he,add_zero,Units.val_one]

end Projection
open OddPhases

variable {L : ℕ} [NeZero L] (t : OddPhases.Phases (rulebook T) L)

def marked (a : A → R) (u : List A) : Mat L R :=
  Matrix.single (idx (t.start u)) (idx (t.finish u)) (value a u)

def column (j : Fin L) (c : R) : Mat L R := fun _ k => if j = k then c else 0

def repeated (a : A → R) (u : List A) : Mat L R := column (idx (t.finish u)) (value a u)

omit [NeZero L] in
theorem column_zero (j : Fin L) : column j (0 : R) = 0 := by
  ext i k; simp [column]

omit [NeZero L] in
theorem column_mul (j k : Fin L) (c d : R) : column j c * column k d = column k (c*d) := by
  ext r s
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · by_cases h : k = s <;> simp [column,h]
  · intro i _ ne
    simp [column,Ne.symm ne]
  simp

theorem marked_projection (ha : Span.Rules T a) : Projection T t.n (marked t a) where
  mul := by
    intro u v hu hv
    unfold marked
    by_cases h : T.Survives (u ++ v)
    · obtain ⟨hl,hm,hr⟩ := t.toLiteral.product hu hv h
      rw [hl,hr,hm,value_append,Matrix.single_mul_single_same]
    have he : value a (u ++ v) = 0 := by by_contra he; exact h (ha.survives he)
    rw [he,Matrix.single_zero]
    by_cases e : t.finish u = t.start v
    · rw [e,Matrix.single_mul_single_same,← value_append,he,Matrix.single_zero]
    exact (Matrix.single_mul_single_of_ne _ _ _ _ (idx_injective.ne e) _).symm
  dead := by
    intro w _ hw
    have he : value a w = 0 := by by_contra he; exact hw (ha.survives he)
    rw [marked,he,Matrix.single_zero]
  path := by
    intro u v hu h e
    obtain ⟨hl,hr⟩ := table_invariant t e h hu
    rw [marked,marked,hl,hr,Cut.value_reach ha e]

theorem repeated_projection (ha : Span.Rules T a) : Projection T t.n (repeated t a) where
  mul := by
    intro u v hu hv
    rw [repeated,repeated,repeated,column_mul,← value_append]
    by_cases h : T.Survives (u ++ v)
    · rw [(t.toLiteral.product hu hv h).2.2]
    have he : value a (u ++ v) = 0 := by by_contra he; exact h (ha.survives he)
    rw [he,column_zero,column_zero]
  dead := by
    intro w _ hw
    have he : value a w = 0 := by by_contra he; exact hw (ha.survives he)
    rw [repeated,he,column_zero]
  path := by
    intro u v hu h e
    rw [repeated,repeated,(table_invariant t e h hu).2,Cut.value_reach ha e]

def allRows (a : A → R) (w : List (Root n × List A)) : St (n*L) R :=
  Kernel.blockMap (Projection.liftWord (repeated t a) w)

theorem marked_word (a : A → R) (w : List (Root n × List A)) :
    Kernel.blockMap (Projection.liftWord (marked t a) w) = relocated t.toLiteral a 0 w := by
  simp only [Projection.liftWord,map_list_prod,List.map_map,Function.comp_def,Kernel.blockMap_x,
    marked,Kernel.blockRoot_single,relocated]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  simp [term,site]

end
end ShortGroups.Steinberg.Congruence.Offsets
