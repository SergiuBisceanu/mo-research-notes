import ShortGroups.LongEntries

/-!
For all positions (including diagonal ones) use [xᵢₕ(u),xₕⱼ(v)].
The two spare coordinates let us compare two such brackets using
ordinary chain relations. Each spare may be chosen independently.
-/

namespace ShortGroups.Steinberg.Congruence.Cut

open OAI.SourceBurnside OAI.SourceBurnside.Steinberg
open OAI.SourceBurnside.CommutatorCalculus

noncomputable section

variable {R : Type} [Ring R] {n : ℕ}

def inside (i : Fin n) : Fin (n+2) := Fin.castLE (by omega) i

def spare (n : ℕ) (s : Bool) : Fin (n+2) :=
  if s then ⟨n+1,by omega⟩ else ⟨n,by omega⟩

theorem away (i : Fin n) (s : Bool) : inside i ≠ spare n s := by
  intro h
  have he := congrArg Fin.val h
  cases s <;> simp [inside,spare] at he <;> omega

theorem different (n : ℕ) : spare n false ≠ spare n true := by
  simp [spare]

theorem inj : Function.Injective (inside (n:=n)) := Fin.castLE_injective (show n ≤ n+2 by omega)

def left (s : Bool) (i : Fin n) (a : R) : St (n+2) R := x ⟨inside i,spare n s,away i s⟩ a

def right (s : Bool) (j : Fin n) (b : R) : St (n+2) R := x ⟨spare n s,inside j,(away j s).symm⟩ b

def pair (s : Bool) (i j : Fin n) (a b : R) : St (n+2) R :=
  bracket (left s i a) (right s j b)

theorem cross {i j : Fin n} {a b : R} (h : i = j → b*a = 0) :
    Commute (left false i a) (right true j b) := by
  by_cases he : i = j
  · subst j
    exact (chain_commute (away i true).symm (away i false) (different n).symm (h rfl)).symm
  exact x_commute _ _ (different n) (inj.ne he) _ _

theorem cross' {i j : Fin n} {a b : R} (h : i = j → b*a = 0) :
    Commute (left true i a) (right false j b) := by
  by_cases he : i = j
  · subst j
    exact (chain_commute (away i false).symm (away i true) (different n) (h rfl)).symm
  exact x_commute _ _ (different n).symm (inj.ne he) _ _

theorem left_commute (s t : Bool) (i j : Fin n) (a b : R) :
    Commute (left s i a) (left t j b) :=
  x_commute _ _ (away j s).symm (away i t) _ _

theorem right_commute (s t : Bool) (i j : Fin n) (a b : R) :
    Commute (right s i a) (right t j b) :=
  x_commute _ _ (away i t) (away j s).symm _ _

/-- Move a cut past an arbitrary middle factor and switch spare coordinates. -/
theorem slide {i j : Fin n} {a c : R} (h : i = j → c * a = 0) (b : R) :
    pair false i j (a*b) c = pair true i j a (b*c) := by
  let y := x ⟨spare n true,spare n false,(different n).symm⟩ b
  have h₁ : bracket (left true i a) y = left false i (a*b) :=
    x_mul _ _ _ (away i true) (different n).symm (away i false) _ _
  have h₂ : bracket y (right false j c) = right true j (b*c) :=
    x_mul _ _ _ (different n).symm (away j false).symm (away j true).symm _ _
  have he := three_factor (left true i a) y (right false j c)
    (by rw [h₁]; exact left_commute ..)
    (by rw [h₁]; exact x_commute _ _ (different n) (away i false) _ _)
    (by rw [h₂]; exact x_commute _ _ (away j true) (different n).symm _ _)
    (by rw [h₂]; exact right_commute ..)
    (by
      rw [h₁,h₂]
      apply cross
      intro e
      rw [mul_assoc, ← mul_assoc c, h e,zero_mul,mul_zero])
    (cross' h)
  simpa only [pair,h₁,h₂] using he.1

theorem swap {i j : Fin n} {a b : R} (h : i = j → b * a = 0) :
    pair false i j a b = pair true i j a b := by
  simpa using slide h (1 : R)

theorem move {i j : Fin n} {a c : R} (h : i = j → c * a = 0) (b : R) :
    pair false i j (a*b) c = pair false i j a (b*c) := by
  rw [slide h, ← swap]
  intro e
  rw [mul_assoc,h e,mul_zero]

theorem off_diagonal {i j : Fin n} (ij : i ≠ j) (a b : R) :
    pair false i j a b = enlarge (show n ≤ n+2 by omega) (x ⟨i,j,ij⟩ (a*b)) :=
  x_mul _ _ _ (away i false) (away j false).symm (inj.ne ij) _ _

theorem commute {i j k l : Fin n} {a b c d : R}
    (hi : i = l → d*a = 0) (hj : k = j → b*c = 0) (hk : k = l → d*c = 0) :
    Commute (pair false i j a b) (pair false k l c d) := by
  rw [swap hk]
  exact commute_bracket_left
    (commute_bracket_right (left_commute ..) (cross hi))
    (commute_bracket_right (cross' hj).symm (right_commute ..))

theorem commute_right {i j k : Fin n} {a b c : R}
    (hi : i = k → c*a = 0) (hj : i = j → b*a = 0) :
    Commute (right false k c) (pair false i j a b) := by
  rw [swap hj]
  exact commute_bracket_right (cross' hi).symm (right_commute ..)

theorem commute_left {i j k : Fin n} {a b c : R}
    (hi : k = j → b*c = 0) (hj : i = j → b*a = 0) :
    Commute (left false k c) (pair false i j a b) := by
  rw [swap hj]
  exact commute_bracket_right (left_commute ..) (cross hi)

theorem matrix_pair {i j : Fin n} {a b : R} (h : i = j → b * a = 0) :
    matrix (n+2) R (pair false i j a b) = 1 + Matrix.single (inside i) (inside j) (a*b) := by
  rw [← Elementary.to_matrix,pair,map_bracket,left,right,Elementary.representation_x,
    Elementary.representation_x]
  by_cases ij : i = j
  · subst j
    simp only [bracket,Elementary.e_inv,Units.val_mul,Elementary.coe_e,add_mul,mul_add,
      one_mul,mul_one]
    simp [away, Ne.symm (away i false),Elementary.single_neg, mul_assoc,h rfl]
    abel
  rw [Elementary.e_mul _ _ _ (away i false) (away j false).symm (inj.ne ij)]
  rfl

variable [CharP R 2]

theorem involution {i j : Fin n} {a b : R} (h : i = j → b * a = 0) :
    pair false i j a b * pair false i j a b = 1 := by
  have hl : left false i a * left false i a = 1 := by
    rw [left,← x_add,CharTwo.add_self_eq_zero,x_zero]
  have hc : Commute (left false i a) (pair false i j a b) := commute_left h h
  have he := mul_left (left false i a) (left false i a) (right false j b)
  rw [hl] at he
  change bracket 1 _ = _ * pair false i j a b * _ * pair false i j a b at he
  rw [conj_of_commute hc] at he
  exact he.symm.trans (by simp [bracket])

/-- A consistent root acts only on the second half of a wrong-row entry. -/
theorem conjugate {i j e f : Fin n} (ef : e ≠ f) {a b c : R}
    (hi : i = f → c*a = 0) (hj : i = j → b*a = 0) :
    let g := enlarge (show n ≤ n+2 by omega) (x ⟨e,f,ef⟩ c)
    g * pair false i j a b * g⁻¹ = pair false i j a b *
      if e = j then pair false i f a (b*c) else 1 := by
  let g := x ⟨inside e,inside f,inj.ne ef⟩ c
  have hc : Commute g (left false i a) := by
    by_cases h : i = f
    · subst i
      exact chain_commute (inj.ne ef) (away f false) (away e false) (hi rfl)
    exact x_commute _ _ (inj.ne (Ne.symm h)) (away e false) _ _
  change (MulAut.conj g).toMonoidHom (bracket (left false i a) (right false j b)) = _
  rw [map_bracket]
  change bracket (g * left false i a * g⁻¹) (g * right false j b * g⁻¹) = _
  rw [conj_of_commute hc]
  by_cases e' : e = j
  · subst e
    have hr : g * right false j b * g⁻¹ = right false j b * right false f (b*c) := by
      unfold g right
      rw [conjugate_reverse _ _ _ (away j false).symm (inj.ne ef) (away f false).symm,
        CharTwo.neg_eq]
      exact (right_commute ..).eq
    have he := commute_right (c:=b) hj (show i = f → b*c*a = 0 by
      intro h; rw [mul_assoc,hi h,mul_zero])
    rw [hr,if_pos rfl,mul_right,mul_assoc, mul_assoc]
    exact congrArg (pair false i j a b * ·) (conj_of_commute he)
  · have hg : Commute g (right false j b) :=
      x_commute _ _ (away f false) (inj.ne e') _ _
    rw [if_neg e',conj_of_commute hg,mul_one]
    rfl

end
end ShortGroups.Steinberg.Congruence.Cut
