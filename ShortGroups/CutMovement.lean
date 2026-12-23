import ShortGroups.CutRoots

/-!
Movement of the cut defining a wrong-row entry. We set the value to one
when an endpoint is unsuitable. This convention handles zero entries and
replacement paths without a separate propagation argument.
-/

namespace ShortGroups.Steinberg.Congruence.Cut

open OAI.SourceBurnside OAI.SourceBurnside.Steinberg
open Offsets OddPhases

noncomputable section

variable {R : Type} [Ring R] {A : Type} {T : Transfer.Table A} {L n : ℕ}
    (t : OddPhases.Phases (rulebook T) L) (a : A → R) (P : Fin n → ZMod L)
    (i j : Fin n)

def weight (u v : List A) : St (n+2) R :=
  if t.start u ≠ P i ∧ t.finish v = P j then pair false i j (value a u) (value a v) else 1

def entry (w : List A) : St (n+2) R :=
  if 2*t.n + 2 ≤ w.length then weight t a P i j (w.take t.n) (w.drop t.n) else 1

theorem weight_left {u v : List A} (h : value a u = 0) : weight t a P i j u v = 1 := by
  simp [weight,pair,left,h,bracket]

theorem weight_right {u v : List A} (h : value a v = 0) : weight t a P i j u v = 1 := by
  simp [weight,pair,right,h,bracket]

variable {a} (ha : Span.Rules T a)

include ha

theorem slide_word {u v : List A} (hu : t.n ≤ u.length) (hv : t.n ≤ v.length) (b : List A) :
    weight t a P i j (u ++ b) v = weight t a P i j u (b ++ v) := by
  have E : weight t a P i j (u ++ b) v =
      if t.start u ≠ P i ∧ t.finish v = P j then
        pair false i j (value a (u ++ b)) (value a v) else 1 := by
    by_cases h : value a (u ++ b) = 0
    · simp [weight,pair,left,h,bracket]
    have he : t.start u = t.start (u ++ b) := by
      simpa using t.inside [] u b (by simpa using ha.survives h) hu
    rw [weight,he]
  have F : weight t a P i j u (b ++ v) =
      if t.start u ≠ P i ∧ t.finish v = P j then
        pair false i j (value a u) (value a (b ++ v)) else 1 := by
    by_cases h : value a (b ++ v) = 0
    · simp [weight,pair,right,h,bracket]
    have he : t.start v = t.start (b ++ v) + ↑b.length := by
      simpa using t.inside b v [] (by simpa using ha.survives h) hv
    have hf : t.finish v = t.finish (b ++ v) := by
      rw [Literal.finish, Literal.finish, he, List.length_append, Nat.cast_add, add_assoc]
    rw [weight,hf]
  rw [E,F,value_append,value_append]
  split
  · rename_i h
    apply move
    intro e
    exact mismatch t.toLiteral ha hv hu (fun eq => h.1 (eq.symm.trans (h.2.trans (congrArg P e.symm))))
  rfl

theorem same_word {u v p q : List A} (hu : t.n ≤ u.length) (hv : t.n ≤ v.length)
    (hp : t.n ≤ p.length) (hq : t.n ≤ q.length) (e : u ++ v = p ++ q) :
    weight t a P i j u v = weight t a P i j p q := by
  rcases List.append_eq_append_iff.mp e with ⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩
  · exact (slide_word t P i j ha hu hq b).symm
  · exact slide_word t P i j ha hp hv b

theorem entry_eq {u v : List A} (hu : t.n ≤ u.length) (hv : t.n ≤ v.length)
    (hl : 2*t.n + 2 ≤ u.length + v.length) :
    entry t a P i j (u ++ v) = weight t a P i j u v := by
  rw [entry,if_pos (by simpa using hl)]
  exact same_word t P i j ha (by simp; omega) (by simp; omega) hu hv (List.take_append_drop ..)

theorem value_reach {u v : List A} (h : T.Reach u v) : value a u = value a v := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨p,b,c,q,rfl,rfl,hbc⟩ := step
    exact ih.trans (by simp only [value,List.map_append,List.prod_append,ha.replace hbc])

theorem weight_reach {u v p q : List A} (hu : t.n ≤ u.length) (hv : t.n ≤ v.length)
    (e : T.Reach u p) (f : T.Reach v q) : weight t a P i j u v = weight t a P i j p q := by
  have he := value_reach ha e
  have hf := value_reach ha f
  by_cases h : value a u = 0
  · rw [weight_left _ _ _ _ _ h,weight_left _ _ _ _ _ (he.symm.trans h)]
  by_cases g : value a v = 0
  · rw [weight_right _ _ _ _ _ g,weight_right _ _ _ _ _ (hf.symm.trans g)]
  rw [weight,weight,he,hf,(table_invariant t e (ha.survives h) hu).1,
    (table_invariant t f (ha.survives g) hv).2]

theorem entry_step {u v : List A} (e : T.Step u v) : entry t a P i j u = entry t a P i j v := by
  by_cases h : 2*t.n + 2 ≤ u.length
  · obtain ⟨p,b,c,q,rfl,rfl,hbc⟩ := e
    obtain ⟨_,small,same⟩ := T.size hbc
    have hbc' : T.Reach b c := .single ⟨[],b,c,[],by simp,by simp,hbc⟩
    simp only [List.length_append] at h
    by_cases hp : t.n ≤ p.length
    · obtain ⟨r,s,e,hr⟩ : ∃ r s, p = r ++ s ∧ r.length = t.n :=
        ⟨_,_,(List.take_append_drop t.n p).symm, by simp [Nat.min_eq_left hp]⟩
      subst p
      simp only [List.length_append] at h
      rw [List.append_assoc r s b,List.append_assoc r _ q,List.append_assoc r s c,
        List.append_assoc r _ q,entry_eq t P i j ha hr.ge (by simp;omega)
          (by simp;omega),entry_eq t P i j ha hr.ge (by simp;omega) (by simp;omega)]
      exact weight_reach t P i j ha hr.ge (by simp;omega) .refl
        (Transfer.Table.path_context s q hbc')
    obtain ⟨r,s,e,hs⟩ : ∃ r s, q = r ++ s ∧ s.length = t.n :=
      ⟨_,_,(List.take_append_drop (q.length-t.n) q).symm,by rw [List.length_drop]; omega⟩
    subst q
    simp only [List.length_append] at h
    rw [← List.append_assoc _ r s,← List.append_assoc (p ++ c) r s,
      entry_eq t P i j ha (by simp;omega) hs.ge (by simp;omega),
      entry_eq t P i j ha (by simp;omega) hs.ge (by simp;omega)]
    exact weight_reach t P i j ha (by simp;omega) hs.ge
      (Transfer.Table.path_context p r hbc') .refl
  rw [entry,entry,if_neg h,if_neg (by rwa [← e.length])]

theorem entry_reach {u v : List A} (e : T.Reach u v) :
    entry t a P i j u = entry t a P i j v := by
  induction e with
  | refl => rfl
  | tail _ step ih => exact ih.trans (entry_step t P i j ha step)

theorem entry_exposed {w : List A} (e : T.Exposed w) : entry t a P i j w = 1 := by
  by_cases h : 2*t.n + 2 ≤ w.length
  · obtain ⟨p,b,q,rfl,hb⟩ := e
    have small := (T.zero_size hb).2
    have h₀ : value a b = 0 := ha.zero hb
    simp only [List.length_append] at h
    by_cases hp : t.n ≤ p.length
    · obtain ⟨r,s,e,hr⟩ : ∃ r s, p = r ++ s ∧ r.length = t.n :=
        ⟨_,_,(List.take_append_drop t.n p).symm, by simp [Nat.min_eq_left hp]⟩
      subst p
      simp only [List.length_append] at h
      rw [List.append_assoc r s b,List.append_assoc r _ q,entry_eq t P i j ha hr.ge
        (by simp;omega) (by simp;omega)]
      exact weight_right _ _ _ _ _ (by rw [value_append,value_append,h₀,mul_zero,zero_mul])
    obtain ⟨r,s,e,hs⟩ : ∃ r s, q = r ++ s ∧ s.length = t.n :=
      ⟨_,_,(List.take_append_drop (q.length-t.n) q).symm,by rw [List.length_drop]; omega⟩
    subst q
    simp only [List.length_append] at h
    rw [← List.append_assoc _ r s,entry_eq t P i j ha (by simp;omega) hs.ge (by simp;omega)]
    exact weight_left _ _ _ _ _ (by rw [value_append,value_append,h₀,mul_zero,zero_mul])
  rw [entry,if_neg h]

theorem entry_dead {w : List A} (dead : ¬T.Survives w) : entry t a P i j w = 1 := by
  unfold Transfer.Table.Survives at dead
  push Not at dead
  obtain ⟨v,hv,he⟩ := dead
  rw [entry_reach t P i j ha hv,entry_exposed t P i j ha he]

end
end ShortGroups.Steinberg.Congruence.Cut
