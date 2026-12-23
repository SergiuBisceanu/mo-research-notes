import ShortGroups.LongIdeal

/-! The halting case of the word algebra. Each extra matrix factor
in the augmentation ideal increases the minimum word length by one.
The first t nonempty prefixes give 2^t elements of that ideal. -/
namespace ShortGroups.WordGrading
noncomputable section
open Transfer PowerWitness Steinberg.Congruence Steinberg.Congruence.Offsets
open Polynomial
variable {A : Type} {T : Table A}

theorem aug_word (w : List A) (h : 0 < w.length) : aug T (value (letter T) w) = 0 := by
  cases w with
  | nil => simp at h
  | cons i w => simp [value,aug,extend_letter]

theorem high_one {b : Base T} (h : aug T b = 0) : High T 1 b := by
  let f := (algebraMap (ZMod 2) (Base T)).comp (aug T)
  have e : b = b - f b := by simp [f,h]
  rw [e]
  obtain ⟨s,rfl⟩ := span T b
  rw [map_sum,←Finset.sum_sub_distrib]
  apply high_sum
  rintro ⟨p,w⟩
  change High T 1 (value (letter T) w - f (value (letter T) w))
  cases w with
  | nil => simpa [value] using (high_zero (d:=1) (T:=T))
  | cons i w =>
    rw [show f (value (letter T) (i::w)) = 0 by
      rw [show f = _ from rfl, RingHom.comp_apply,aug_word _ (by simp),map_zero],sub_zero]
    exact ⟨[i::w],by simp, by simp⟩

theorem High.times {d e : ℕ} {a b : Base T} (h : High T d a) (k : High T e b) :
    High T (d+e) (a*b) := by
  obtain ⟨u,hu,rfl⟩ := h
  induction u with
  | nil => rw [List.map_nil,List.sum_nil,zero_mul]; exact high_zero
  | cons w u ih =>
    rw [List.map_cons,List.sum_cons,add_mul]
    refine High.add ?_ (ih fun v hv => hu _ (List.mem_cons_of_mem _ hv))
    obtain ⟨v,hv,rfl⟩ := k
    refine ⟨v.map (w ++ ·),?_,?_⟩
    · intro r hr
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
      rw [List.length_append]
      exact Nat.add_le_add (hu w (by simp)) (hv l hl)
    · rw [←List.sum_map_mul_left]
      simp only [List.map_map,Function.comp_def,value,List.map_append,List.prod_append]

theorem matrix_high {n : ℕ} (X : Mat n (Base T)) (h : ∀ i j, aug T (X i j) = 0)
    (d : ℕ) (i j : Fin n) : High T d ((X^d) i j) := by
  induction d generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split
    · exact ⟨[[]],by simp,by simp [value]⟩
    · exact high_zero
  | succ d ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact high_sum fun k => (ih i k).times (high_one (h k j))

def Bounded (T : Table A) := ∃ d : ℕ, ∀ w : List A, T.Survives w → w.length < d

theorem vanishes {d : ℕ} (small : ∀ w : List A, T.Survives w → w.length < d)
    {b : Base T} (high : High T d b) : b = 0 := by
  obtain ⟨u,hu,rfl⟩ := high
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact by_contradiction fun e => (hu w hw).not_gt (small w ((letter_product T w).mp e))

theorem matrix_nil (h : Bounded T) (n : ℕ) : MatrixNil n (aug T) := by
  obtain ⟨d,hd⟩ := h
  intro X hx
  exact ⟨d, Matrix.ext fun i j => vanishes hd (matrix_high X hx d i j)⟩

theorem prefix_sums {t : ℕ} {w : List A} (hw : T.Survives w) (ht : t ≤ w.length) :
    Nonempty ((Fin t → Bool) ↪ {b : Base T // aug T b = 0}) := by
  let v (i : Fin t) := w.take (i.val+1)
  have size (i : Fin t) : (v i).length = i.val+1 := List.length_take_of_le (i.isLt.trans_le ht)
  let a (i : Fin t) := value (letter T) (v i)
  have nz (i : Fin t) : a i ≠ 0 := by
    apply (letter_product T _).mpr
    apply Table.Survives.prefix (y := w.drop (i.val+1))
    simpa [v] using hw
  let sum (f : Fin t → Bool) := ∑ i, if f i then a i else 0
  have coeff (f : Fin t → Bool) (i : Fin t) :
      (degreeMap T (sum f)).coeff (i.val+1) = if f i then a i else 0 := by
    unfold sum
    rw [map_sum,finset_sum_coeff,Finset.sum_eq_single i]
    · split
      · rw [show a i = _ from rfl,degree_word,coeff_C_mul_X_pow,size,if_pos rfl]
      · rw [map_zero,coeff_zero]
    · intro j _ hj
      split
      · rw [show a j = _ from rfl,degree_word,coeff_C_mul_X_pow,size,if_neg]
        exact fun e => hj (Fin.ext (Nat.succ.inj e.symm))
      · rw [map_zero,coeff_zero]
    · simp
  have ideal (f : Fin t → Bool) : aug T (sum f) = 0 := by
    unfold sum
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    split
    · exact aug_word _ (by rw [size]; omega)
    · exact map_zero _
  refine ⟨⟨fun f => ⟨sum f,ideal f⟩,?_⟩⟩
  intro f g h
  have e : sum f = sum g := congrArg Subtype.val h
  funext i
  have eq := (coeff f i).symm.trans ((congrArg (fun x => (degreeMap T x).coeff (i.val+1)) e).trans
    (coeff g i))
  cases h₁ : f i <;> cases h₂ : g i <;> first | rfl | simp [h₁,h₂] at eq; first | exact (nz i eq).elim | exact (nz i eq.symm).elim

theorem finite_iff [Finite A] : Finite (Base T) ↔ Bounded T := by
  constructor
  · intro h
    refine ⟨Nat.card (Base T),fun w hw => ?_⟩
    obtain ⟨e⟩ := prefix_sums hw le_rfl
    have le := Nat.card_le_card_of_injective (fun f => (e f).val)
      (Subtype.val_injective.comp e.injective)
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card, Fintype.card_bool] at le
    exact Nat.lt_two_pow_self.trans_le le
  · rintro ⟨d,hd⟩
    apply Finite.of_injective (cut T d)
    exact (injective_iff_map_eq_zero _).mpr fun b hb => vanishes hd ((cut_zero T d b).mp hb)

end
end ShortGroups.WordGrading
