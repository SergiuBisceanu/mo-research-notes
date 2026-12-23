import ShortGroups.CutMovement

/-!
Entries starting in the wrong row form a square-zero family of matrices.
Their lifts commute in the Steinberg group and the matrix representation
is faithful on the generated subgroup.
-/

namespace ShortGroups.Steinberg.Congruence.Cut

open OAI.SourceBurnside OAI.SourceBurnside.Steinberg
open Offsets OddPhases

noncomputable section

variable {R : Type} [Ring R] {A : Type} {T : Transfer.Table A} {L n : ℕ}

structure Wrong (t : OddPhases.Phases (rulebook T) L) (P : Fin n → ZMod L) where
  i : Fin n
  j : Fin n
  u : List A
  v : List A
  hu : t.n ≤ u.length
  hv : t.n ≤ v.length
  long : 2*t.n + 2 ≤ u.length + v.length
  start : t.start u ≠ P i
  finish : t.finish v = P j

variable {t : OddPhases.Phases (rulebook T) L} {P : Fin n → ZMod L}

namespace Wrong

variable (a : A → R)

def gen (d : Wrong t P) := pair false d.i d.j (value a d.u) (value a d.v)

def mat (d : Wrong t P) : Mat (n+2) R :=
  Matrix.single (inside d.i) (inside d.j) (value a (d.u ++ d.v))

variable {a} (ha : Span.Rules T a)

include ha

theorem eq_entry (d : Wrong t P) : gen a d = entry t a P d.i d.j (d.u ++ d.v) := by
  rw [entry_eq t P _ _ ha d.hu d.hv d.long,weight,if_pos ⟨d.start,d.finish⟩]
  rfl

theorem void (d e : Wrong t P) (h : d.i = e.j) : value a e.v * value a d.u = 0 :=
  mismatch t.toLiteral ha e.hv d.hu fun eq => d.start
    (eq.symm.trans (e.finish.trans (congrArg P h.symm)))

theorem commute_gen (d e : Wrong t P) : Commute (gen a d) (gen a e) :=
  commute (void ha d e) (void ha e d) (void ha e e)

theorem matrix_gen (d : Wrong t P) : matrix (n+2) R (gen a d) = 1 + mat a d := by
  rw [gen,matrix_pair (void ha d d),mat,value_append]

theorem square_zero (d e : Wrong t P) : mat a d * mat a e = 0 := by
  unfold mat
  by_cases h : d.j = e.i
  · rw [value_append,value_append,h,Matrix.single_mul_single_same,mul_assoc,
      ← mul_assoc (value a d.v),void ha e d h.symm,zero_mul,mul_zero,Matrix.single_zero]
  exact Matrix.single_mul_single_of_ne _ _ _ _ (inj.ne h) _

theorem matrix_prod (w : List (Wrong t P)) :
    matrix (n+2) R (w.map (gen a)).prod = 1 + (w.map (mat a)).sum := by
  induction w with
  | nil => simp
  | cons d w ih =>
    have zero : mat a d * (w.map (mat a)).sum = 0 := by
      clear ih
      induction w with
      | nil => simp
      | cons e w ih => rw [List.map_cons,List.sum_cons,mul_add,square_zero ha,ih,zero_add]
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,map_mul,ih,matrix_gen ha,
      add_mul,one_mul,mul_add,mul_one,zero,add_zero,add_assoc,add_comm _ (mat a d)]

theorem live (d : Wrong t P) (h : gen a d ≠ 1) : T.Survives (d.u ++ d.v) := by
  by_contra dead
  exact h ((eq_entry ha d).trans (entry_dead t P _ _ ha dead))

variable [CharP R 2]

theorem square_one (d : Wrong t P) : gen a d * gen a d = 1 :=
  involution (void ha d d)

theorem inv_gen (d : Wrong t P) : (gen a d)⁻¹ = gen a d :=
  inv_eq_of_mul_eq_one_right (square_one ha d)

end Wrong

/-- A coefficient test for each live word class. The action on tests
from Span.Words supplies these simultaneously. -/
def Tests (T : Transfer.Table A) (a : A → R) : Prop :=
  ∀ u, T.Survives u → ∃ f : R →+ ZMod 2, f (value a u) = 1 ∧
    ∀ v, ¬ T.Reach u v → f (value a v) = 0

theorem tests_of_action (a : A → R) (F : R →+* Span.Words.B T)
    (letters : ∀ i, F (a i) = Span.Words.value T i) : Tests T a := by
  classical
  intro u hu
  let test : Span.Words.tests T := ⟨fun v => if T.Reach u v then 1 else 0, by
    constructor
    · intro v w e
      have h : T.Reach u v ↔ T.Reach u w :=
        ⟨fun f => f.trans e, fun f => f.trans (Transfer.Table.reverse_path e)⟩
      simp only [h]
    · intro v hv
      exact if_neg (fun e => hu v e hv)⟩
  let f : R →+ ZMod 2 := {
    toFun := fun b => (F b test).val []
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intro x y; rw [map_add]; rfl }
  have he (v : List A) : f (value a v) = if T.Reach u v then 1 else 0 := by
    change (F (v.map a).prod test).val [] = _
    rw [map_list_prod,List.map_map]
    simp only [Function.comp_def,letters,Span.Words.apply_word,List.nil_append]
    rfl
  exact ⟨f,(he u).trans (if_pos .refl),fun v h => (he v).trans (if_neg h)⟩

namespace Wrong

variable {a : A → R} (ha : Span.Rules T a) (ht : Tests T a)
include ha ht

theorem separate (d : Wrong t P) (h : gen a d ≠ 1) :
    ∃ f : Mat (n+2) R →+ ZMod 2, f (mat a d) = 1 ∧
      ∀ e : Wrong t P, f (mat a e) ≠ 0 → gen a d = gen a e := by
  obtain ⟨f,hf,hs⟩ := ht _ (live ha d h)
  let g : Mat (n+2) R →+ ZMod 2 := {
    toFun := fun M => f (M (inside d.i) (inside d.j))
    map_zero' := map_zero f
    map_add' := fun _ _ => map_add f _ _ }
  refine ⟨g,?_,?_⟩
  · change f (Matrix.single _ _ _ (inside d.i) (inside d.j)) = 1
    rw [OAI.SourceBurnside.single_apply,if_pos ⟨rfl,rfl⟩,hf]
  intro e he
  change f (Matrix.single _ _ _ (inside d.i) (inside d.j)) ≠ 0 at he
  rw [OAI.SourceBurnside.single_apply] at he
  split at he
  · rename_i h
    obtain ⟨hi,hj⟩ := h
    have eq : T.Reach (d.u ++ d.v) (e.u ++ e.v) := by
      by_contra hn
      exact he (hs _ hn)
    rw [eq_entry ha,eq_entry ha,inj hi,inj hj,entry_reach _ _ _ _ ha eq]
  exact (he (map_zero _)).elim

theorem cancel_partner (d : Wrong t P) (h : gen a d ≠ 1) (w : List (Wrong t P))
    (hw : matrix (n+2) R ((d::w).map (gen a)).prod = 1) :
    ∃ e ∈ w, gen a d = gen a e := by
  obtain ⟨f,hf,hs⟩ := separate ha ht d h
  rw [matrix_prod ha,add_eq_left,List.map_cons,List.sum_cons] at hw
  have he := congrArg f hw
  rw [map_add,hf,map_zero,map_list_sum,List.map_map] at he
  by_contra! hne
  have zero : (w.map (f ∘ mat a)).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    by_contra h₀
    exact hne _ he (hs e h₀)
  exact one_ne_zero ((add_zero _).symm.trans ((congrArg (1 + ·) zero.symm).trans he))

variable [CharP R 2]

theorem faithful_list {w : List (Wrong t P)}
    (hw : matrix (n+2) R (w.map (gen a)).prod = 1) : (w.map (gen a)).prod = 1 := by
  suffices ∀ D, ∀ w : List (Wrong t P), w.length ≤ D →
      matrix (n+2) R (w.map (gen a)).prod = 1 → (w.map (gen a)).prod = 1 from this _ w le_rfl hw
  intro D
  induction D with
  | zero =>
    intro w h
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e]
  | succ D ih =>
    rintro (_|⟨d,w⟩) h hm
    · rfl
    by_cases hd : gen a d = 1
    · simp only [List.map_cons,List.prod_cons,hd,one_mul] at hm ⊢
      exact ih w (by simpa using h) hm
    obtain ⟨e,he,eq⟩ := cancel_partner ha ht d hd w hm
    obtain ⟨u,v,rfl⟩ := List.append_of_mem he
    have hc : Commute (gen a d) (u.map (gen a)).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      exact commute_gen ha d c
    have hh : ((d::(u ++ e::v)).map (gen a)).prod = ((u ++ v).map (gen a)).prod := by
      simp only [List.map_cons,List.map_append,List.prod_cons,List.prod_append,← eq]
      rw [← mul_assoc,hc.eq,mul_assoc,← mul_assoc (gen a d),square_one ha,one_mul]
    rw [hh] at hm ⊢
    exact ih _ (by simp only [List.length_cons,List.length_append] at h ⊢; omega) hm

end Wrong

variable (t : OddPhases.Phases (rulebook T) L) (P : Fin n → ZMod L) (a : A → R)

def wrongRows : Subgroup (St (n+2) R) :=
  Subgroup.closure (Set.range (Wrong.gen (t:=t) (P:=P) a))

variable {a t P}

theorem mem_wrong (d : Wrong t P) : Wrong.gen a d ∈ wrongRows t P a :=
  Subgroup.subset_closure ⟨d,rfl⟩

theorem faithful [CharP R 2] (ha : Span.Rules T a) (ht : Tests T a)
    {g : St (n+2) R} (hg : g ∈ wrongRows t P a) (hm : matrix (n+2) R g = 1) : g = 1 := by
  have hw : ∃ w : List (Wrong t P), (w.map (Wrong.gen a)).prod = g := by
    clear hm
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨d,rfl⟩ := h
      exact ⟨[d],by simp⟩
    | one => exact ⟨[],rfl⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u ++ v,by simp⟩
    | inv _ _ hx =>
      obtain ⟨u,rfl⟩ := hx
      exact ⟨u.reverse, by simp only [List.prod_inv_reverse,List.map_reverse,List.map_map,
        Function.comp_def,Wrong.inv_gen ha]⟩
  obtain ⟨w,rfl⟩ := hw
  exact Wrong.faithful_list ha ht hm

theorem off_mem (ha : Span.Rules T a) {p : Root n} {w : List A}
    (hw : 2*t.n + 2 ≤ w.length) (row : t.start w ≠ P p.row) (col : t.finish w = P p.col) :
    enlarge (show n ≤ n+2 by omega) (x p (value a w)) ∈ wrongRows t P a := by
  by_cases he : value a w = 0
  · rw [he,x_zero,map_one]; exact Subgroup.one_mem _
  let u := w.take t.n
  let v := w.drop t.n
  have E : u ++ v = w := List.take_append_drop _ _
  have hu : t.n ≤ u.length := by simp [u]; omega
  have hv : t.n ≤ v.length := by simp [v]; omega
  have alive : T.Survives (u ++ v) := E.symm ▸ ha.survives he
  obtain ⟨hs,_,hf⟩ := t.toLiteral.product hu hv alive
  rw [E] at hs hf
  let d : Wrong t P := ⟨p.row,p.col,u,v,hu,hv,by rw [← List.length_append,E]; exact hw,
    hs ▸ row,hf ▸ col⟩
  have h : pair false p.row p.col (value a u) (value a v) ∈ wrongRows t P a := mem_wrong d
  rwa [off_diagonal p.ne,← value_append,E] at h

theorem conjugate_member [CharP R 2] (ha : Span.Rules T a) {p : Root n} {w : List A}
    (hw : t.n ≤ w.length) (col : t.finish w = P p.col)
    (d : Wrong t P) :
    let g := enlarge (show n ≤ n+2 by omega) (x p (value a w))
    g * Wrong.gen a d * g⁻¹ ∈ wrongRows t P a := by
  have h : d.i = p.col → value a w * value a d.u = 0 := by
    intro hi
    exact mismatch t.toLiteral ha hw d.hu
      (fun he => d.start (he.symm.trans (col.trans (congrArg P hi.symm))))
  have e := conjugate p.ne h (Wrong.void ha d d)
  dsimp only at e ⊢
  unfold Wrong.gen
  rw [e]
  apply Subgroup.mul_mem _ (mem_wrong d)
  split
  · rw [← value_append]
    by_cases zero : value a (d.v ++ w) = 0
    · simp [pair,right,zero,bracket]
    have hf := (t.toLiteral.product d.hv hw (ha.survives zero)).2.2
    exact mem_wrong (a:=a) ⟨d.i,p.col,d.u,d.v ++ w,d.hu,
      by rw [List.length_append]; have := d.hv; omega,
      by rw [List.length_append]; have := d.long; omega,d.start,hf.trans col⟩
  exact Subgroup.one_mem _

theorem normalizes [CharP R 2] (ha : Span.Rules T a) {p : Root n} {w : List A}
    (hw : t.n ≤ w.length) (col : t.finish w = P p.col)
    {y : St (n+2) R} (hy : y ∈ wrongRows t P a) :
    let g := enlarge (show n ≤ n+2 by omega) (x p (value a w))
    g * y * g⁻¹ ∈ wrongRows t P a := by
  let g := enlarge (show n ≤ n+2 by omega) (x p (value a w))
  have H : wrongRows t P a ≤ (wrongRows t P a).comap (MulAut.conj g).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨d,rfl⟩
    exact conjugate_member ha hw col d
  exact H hy

end
end ShortGroups.Steinberg.Congruence.Cut
