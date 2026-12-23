import ShortGroups.ShortFamily
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
Extending the short Steinberg relations to arbitrary monomials. The induction
keeps commutations up to a bound on each word, and products up to the same
bound on the sum of the lengths. Moving a cut changes the intermediate index.
A fifth coordinate lets us compare two choices for a fixed cut.
-/

noncomputable section

namespace ShortGroups.Steinberg.ShortFamily

variable {A G : Type} [Group G]

theorem left_mul {a b c : G} (h : Commute a ⁅b,c⁆) :
    ⁅a*b,c⁆ = ⁅b,c⁆ * ⁅a,c⁆ := by
  calc
    _ = a * ⁅b,c⁆ * a⁻¹ * ⁅a,c⁆ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [h.eq, mul_inv_cancel_right]

theorem right_mul {a b c : G} (h : Commute b ⁅a,c⁆) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  calc
    _ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) := by simp only [commutatorElement_def]; group
    _ = _ := by rw [h.eq, mul_inv_cancel_right]

private theorem commute_bracket {a b c : G} (h : Commute a b) (h' : Commute a c) :
    Commute a ⁅b,c⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul_right h').mul_right h.inv_right).mul_right h'.inv_right

private theorem associate {a b c : G} (ac : Commute a c)
    (de : Commute ⁅a,b⁆ ⁅b,c⁆) (ce : Commute c ⁅b,c⁆) :
    ⁅a,⁅b,c⁆⁆ = ⁅⁅a,b⁆,c⁆ := by
  have eq : a * b * a⁻¹ = ⁅a,b⁆ * b := by rw [commutatorElement_def, inv_mul_cancel_right]
  rw [commutatorElement_def a, conjugate_commutatorElement, eq, ac.eq, mul_inv_cancel_right,
    left_mul de, (commute_bracket de.symm ce.symm).eq, mul_inv_cancel_right]

variable {extra : ℕ}

private theorem fifth (i j k l : Fin (extra + 5)) : ∃ t, t ≠ i ∧ t ≠ j ∧ t ≠ k ∧ t ≠ l := by
  have h : ({i,j,k,l} : Finset _).card ≤ 4 := by
    exact (Finset.card_insert_le i _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le j _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le k _).trans (by simp)))))
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j,k,l} : Finset _).card < (Finset.univ : Finset (Fin (extra + 5))).card by
      rw [Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨t,by simpa using ht⟩

private def hub (p : Root (extra + 5)) : Fin (extra + 5) := (Family.spare (by omega : 3 ≤ extra + 5) p.row p.col).choose

private theorem hub_left (p : Root (extra + 5)) : p.row ≠ hub p :=
  (Family.spare (by omega : 3 ≤ extra + 5) p.row p.col).choose_spec.1

private theorem hub_right (p : Root (extra + 5)) : hub p ≠ p.col :=
  (Family.spare (by omega : 3 ≤ extra + 5) p.row p.col).choose_spec.2

variable (f : ShortFamily A G extra)

/-- A provisional definition by the first cut, through one chosen index. -/
noncomputable def word (p : Root (extra + 5)) : List A → G
  | [] => f.x p ⟨[], by simp⟩
  | a :: w =>
    if h : (a :: w).length ≤ 2 then f.x p ⟨a :: w, h⟩
    else ⁅f.x ⟨p.row,hub p,hub_left p⟩ ⟨[a],by simp⟩, word ⟨hub p,p.col,hub_right p⟩ w⁆

theorem word_short (p : Root (extra + 5)) (w : List A) (h : w.length ≤ 2) :
    f.word p w = f.x p ⟨w,h⟩ := by
  cases w with
  | nil => rw [word]
  | cons a w => rw [word, dif_pos h]

private def Comms (m : ℕ) : Prop :=
  ∀ p q : Root (extra + 5), p.col ≠ q.row → p.row ≠ q.col →
    ∀ u v : List A, u.length ≤ m → v.length ≤ m → Commute (f.word p u) (f.word q v)

private def Products (m : ℕ) : Prop :=
  ∀ i j k (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (u v : List A),
    0 < u.length → 0 < v.length → u.length + v.length ≤ m →
      ⁅f.word ⟨i,j,ij⟩ u, f.word ⟨j,k,jk⟩ v⁆ = f.word ⟨i,k,ik⟩ (u ++ v)

private theorem comms_two : f.Comms 2 := by
  intro p q hp hq u v hu hv
  rw [f.word_short _ u hu, f.word_short _ v hv]
  exact f.commute p q hp hq _ _

private theorem prod_two (i j k : Fin (extra + 5)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (u v : List A) (h : u.length + v.length ≤ 2) :
    ⁅f.word ⟨i,j,ij⟩ u, f.word ⟨j,k,jk⟩ v⁆ = f.word ⟨i,k,ik⟩ (u ++ v) := by
  rw [f.word_short _ u (by omega), f.word_short _ v (by omega),
    f.word_short _ (u ++ v) (by simpa using h), commutatorElement_def,
    f.prod i j k ij jk ik _ _ h, mul_assoc _ (_ * _) _, mul_inv_cancel_right, mul_inv_cancel_right]

variable {m : ℕ}

/-- The two cuts of three blocks agree if the intermediate indices are distinct. -/
private theorem move (hc : f.Comms m) (hp : f.Products m)
    (i j k l : Fin (extra + 5)) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (u v w : List A) (hu : 0 < u.length)
    (hv : 0 < v.length) (hw : 0 < w.length) (ht : u.length + v.length + w.length ≤ m+1) :
    ⁅f.word ⟨i,j,ij⟩ u, f.word ⟨j,l,jl⟩ (v ++ w)⁆ =
      ⁅f.word ⟨i,k,ik⟩ (u ++ v), f.word ⟨k,l,kl⟩ w⁆ := by
  have d := hp i j k ij jk ik u v hu hv (by omega)
  have e := hp j k l jk kl jl v w hv hw (by omega)
  rw [← d, ← e]
  apply associate
  · exact hc _ _ jk il u w (by omega) (by omega)
  · rw [d,e]
    exact hc _ _ jk.symm il _ _ (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)
  · rw [e]
    exact hc _ _ jl.symm kl _ _ (by omega) (by rw [List.length_append]; omega)

/-- For the first cut, compare any two intermediate indices by moving to
the second cut through an index distinct from both. -/
private theorem first (hc : f.Comms m) (hp : f.Products m) (i j k : Fin (extra + 5))
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a : A) (v : List A) (hv : 2 ≤ v.length)
    (ht : v.length ≤ m) :
    ⁅f.word ⟨i,j,ij⟩ [a], f.word ⟨j,k,jk⟩ v⁆ = f.word ⟨i,k,ik⟩ (a :: v) := by
  let p : Root (extra + 5) := ⟨i,k,ik⟩
  have hh : f.word p (a :: v) = ⁅f.word ⟨i,hub p,hub_left p⟩ [a],
      f.word ⟨hub p,k,hub_right p⟩ v⁆ := by
    rw [word, dif_neg (by rw [List.length_cons]; omega), f.word_short _ [a] (by simp)]
  rw [hh]
  cases v with
  | nil => simp at hv
  | cons b w =>
    rw [List.length_cons] at hv ht
    obtain ⟨l,li,lj,lk,lh⟩ := fifth i j k (hub p)
    have h (t : Fin (extra + 5)) (it : i ≠ t) (tk : t ≠ k) (tl : t ≠ l) :=
      f.move hc hp i t l k it li.symm ik tl tk lk [a] [b] w
        (by simp) (by simp) (by omega) (by simp only [List.length_singleton]; omega)
    exact (h j ij jk lj.symm).trans (h (hub p) (hub_left p) (hub_right p) lh.symm).symm

private theorem next_products (hm : 2 ≤ m) (hc : f.Comms m) (hp : f.Products m) :
    f.Products (m+1) := by
  intro i j k ij jk ik u v hu hv ht
  by_cases e : u.length + v.length ≤ m
  · exact hp i j k ij jk ik u v hu hv e
  cases u with
  | nil => simp at hu
  | cons a t =>
    rw [List.length_cons] at ht e
    by_cases h : 0 < t.length
    · obtain ⟨l,li,lj,lk,_⟩ := fifth i j k i
      have move' := f.move hc hp i l j k li.symm ij ik lj lk jk [a] t v
        (by simp) h hv (by rw [List.length_singleton]; omega)
      exact move'.symm.trans (f.first hc hp i l k li.symm lk ik a (t ++ v)
        (by rw [List.length_append]; omega) (by rw [List.length_append]; omega))
    · have he : t.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero he ▸ f.first hc hp i j k ij jk ik a v
        (by omega) (by omega)

private theorem next_left (hm : 2 ≤ m) (hp : f.Products (m+1))
    (p q : Root (extra + 5)) (pq : p.col ≠ q.row) (qp : p.row ≠ q.col) (u : List A)
    (hu : u.length ≤ m+1) (g : G) (old : ∀ r : Root (extra + 5), r.col ≠ q.row → r.row ≠ q.col →
      ∀ v : List A, v.length ≤ m → Commute (f.word r v) g) : Commute (f.word p u) g := by
  by_cases h : u.length ≤ m
  · exact old p pq qp _ h
  cases u with
  | nil => simp at h
  | cons a v =>
    rw [List.length_cons] at h hu
    obtain ⟨t,ti,tj,tk,tl⟩ := fifth p.row p.col q.row q.col
    have e := hp p.row t p.col ti.symm tj p.ne [a] v
      (by simp) (by omega) (by rw [List.length_singleton]; omega)
    change _ = f.word p (a :: v) at e
    rw [← e]
    exact (commute_bracket (old ⟨p.row,t,ti.symm⟩ tk qp [a] (by rw [List.length_singleton]; omega)).symm
      (old ⟨t,p.col,tj⟩ pq tl v (by omega)).symm).symm

private theorem next_comms (hm : 2 ≤ m) (hc : f.Comms m) (hp : f.Products (m+1)) :
    f.Comms (m+1) := by
  intro p q pq qp u v hu hv
  apply Commute.symm
  apply f.next_left hm hp q p qp.symm pq.symm v hv
  intro r rp pr w hw
  apply Commute.symm
  apply f.next_left hm hp p r pr.symm rp.symm u hu
  exact fun s sr rs a ha => hc s r sr rs a w ha hw

private theorem bounds (m : ℕ) (hm : 2 ≤ m) : f.Comms m ∧ f.Products m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨f.comms_two,fun i j k ij jk ik u v _ _ => f.prod_two i j k ij jk ik u v⟩
  | succ m hm ih =>
    have hp := f.next_products hm ih.1 ih.2
    exact ⟨f.next_comms hm ih.1 hp,hp⟩

theorem word_commute (p q : Root (extra + 5)) (pq : p.col ≠ q.row) (qp : p.row ≠ q.col)
    (u v : List A) : Commute (f.word p u) (f.word q v) :=
  (f.bounds (u.length + v.length + 2) (by omega)).1 p q pq qp u v (by omega) (by omega)

private theorem positive (i j k : Fin (extra + 5)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (u v : List A) (hu : 0 < u.length) (hv : 0 < v.length) :
    ⁅f.word ⟨i,j,ij⟩ u, f.word ⟨j,k,jk⟩ v⁆ = f.word ⟨i,k,ik⟩ (u ++ v) :=
  (f.bounds (u.length + v.length) (by omega)).2 i j k ij jk ik u v hu hv le_rfl

theorem word_square (p : Root (extra + 5)) (u : List A) : f.word p u * f.word p u = 1 := by
  by_cases h : u.length ≤ 2
  · rw [f.word_short _ _ h, f.square]
  cases u with
  | nil => simp at h
  | cons a t =>
    rw [List.length_cons] at h
    obtain ⟨l,il,lj⟩ := Family.spare (by omega : 3 ≤ extra + 5) p.row p.col
    have e := f.positive p.row l p.col il lj p.ne [a] t (by simp) (by omega)
    change _ = f.word p (a :: t) at e
    have h' := f.word_commute ⟨p.row,l,il⟩ p il.symm p.ne [a] (a :: t)
    rw [← e] at h' ⊢
    rw [← left_mul h', f.word_short _ [a] (by simp), f.square, commutatorElement_one_left]

/-- At the ends of a word move the cut across one letter, using the original
degree-one relation with the empty word. -/
theorem word_product (i j k : Fin (extra + 5)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (u v : List A) :
    ⁅f.word ⟨i,j,ij⟩ u, f.word ⟨j,k,jk⟩ v⁆ = f.word ⟨i,k,ik⟩ (u ++ v) := by
  by_cases h : u.length + v.length ≤ 2
  · exact f.prod_two i j k ij jk ik u v h
  obtain ⟨l,li,lj,lk,_⟩ := fifth i j k i
  by_cases hu : 0 < u.length
  · by_cases hv : 0 < v.length
    · exact f.positive i j k ij jk ik u v hu hv
    have he : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst v
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton t a =>
      simp only [List.length_nil, List.length_append, List.length_singleton] at h
      have d := f.positive i l j li.symm lj ij t [a] (by omega) (by simp)
      have e := f.prod_two l j k lj jk lk [a] [] (by simp)
      rw [List.append_nil] at e ⊢
      rw [← d, ← associate, e, f.positive i l k li.symm lk ik t [a] (by omega) (by simp)]
      · exact f.word_commute _ _ lj ik _ _
      · rw [d,e]; exact f.word_commute _ _ lj.symm ik _ _
      · rw [e]; exact f.word_commute _ _ lk.symm jk _ _
  · have he : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst u
    cases v with
    | nil => simp at h
    | cons a t =>
      simp only [List.length_nil, List.length_cons] at h
      have d := f.prod_two i j l ij lj.symm li.symm [] [a] (by simp)
      have e := f.positive j l k lj.symm lk jk [a] t (by simp) (by omega)
      change _ = f.word ⟨j,k,jk⟩ (a :: t) at e
      rw [List.nil_append] at d ⊢
      rw [← e, associate, d]
      · exact f.positive i l k li.symm lk ik [a] t (by simp) (by omega)
      · exact f.word_commute _ _ lj.symm ik _ _
      · rw [d,e]; exact f.word_commute _ _ lj ik _ _
      · rw [e]; exact f.word_commute _ _ jk.symm lk _ _

end ShortGroups.Steinberg.ShortFamily
