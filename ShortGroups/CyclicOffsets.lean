import ShortGroups.CyclicTransfer
import ShortGroups.OddPhases
import ShortGroups.Span

/-!
For a word with long entries, the cyclic evaluation splits into factors
indexed by offsets. Matches between different offsets are impossible.
Even for opposite roots this takes only one auxiliary coordinate.
-/

namespace ShortGroups.Steinberg.Congruence

open OAI.SourceBurnside OAI.SourceBurnside.Kernel
open OAI.SourceBurnside.Steinberg

noncomputable section

variable {R : Type} [Ring R] {n : ℕ}

theorem chain_commute {i j k : Fin n} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    {a b : R} (h : a * b = 0) : Commute (x ⟨i,j,ij⟩ a) (x ⟨j,k,jk⟩ b) :=
  (bracket_eq_one_iff _ _).mp (by rw [x_mul i j k ij jk ik,h,x_zero])

/-- Split the first entry at a cut where the second entry kills it on
both sides. The auxiliary coordinate removes the opposite-root issue. -/
theorem opposite_commute (hn : 3 ≤ n) {i j : Fin n} (ij : i ≠ j)
    {u v b : R} (hv : v * b = 0) (hu : b * u = 0) :
    Commute (x ⟨i,j,ij⟩ (u*v)) (x ⟨j,i,ij.symm⟩ b) := by
  obtain ⟨k,hki,hkj⟩ := outside hn ⟨i,j,ij⟩
  rw [← x_mul i k j (Ne.symm hki) hkj ij]
  exact CommutatorCalculus.commute_bracket_left
    (chain_commute ij.symm (Ne.symm hki) (Ne.symm hkj) hu).symm
    (chain_commute hkj ij.symm hki hv)

namespace Offsets

open OddPhases

variable {A : Type} {T : Transfer.Table A} {L : ℕ}
    (t : Literal (fromTable T) L) (a : A → R)

def value (w : List A) : R := (w.map a).prod

theorem value_append (u v : List A) : value a (u ++ v) = value a u * value a v := by
  simp [value]

variable {a}

theorem mismatch (ha : Span.Rules T a) {u v : List A}
    (hu : t.n ≤ u.length) (hv : t.n ≤ v.length)
    (ne : t.finish u ≠ t.start v) : value a u * value a v = 0 := by
  rw [← value_append]
  by_contra h
  exact t.mismatch hu hv ne (ha.survives h)

theorem opposite (hn : 3 ≤ n) {i j : Fin n} (ij : i ≠ j) (ha : Span.Rules T a)
    {w z : List A} (hw : 2 * t.n ≤ w.length) (hz : t.n ≤ z.length)
    (h : t.finish w ≠ t.start z) (g : t.finish z ≠ t.start w) :
    Commute (x ⟨i,j,ij⟩ (value a w)) (x ⟨j,i,ij.symm⟩ (value a z)) := by
  by_cases he : value a w = 0
  · rw [he,x_zero]
    exact Commute.one_left _
  let u := w.take t.n
  let v := w.drop t.n
  have E : u ++ v = w := List.take_append_drop _ _
  have hu : t.n ≤ u.length := by simp [u]; omega
  have hv : t.n ≤ v.length := by simp [v]; omega
  have alive : T.Survives (u ++ v) := E.symm ▸ ha.survives he
  obtain ⟨hs,_,hf⟩ := t.product hu hv alive
  rw [← E] at h g ⊢
  rw [value_append]
  exact opposite_commute hn ij (mismatch t ha hv hz (hf ▸ h)) (mismatch t ha hz hu (hs ▸ g))

theorem positioned (hn : 3 ≤ n) (p q : Root n) (ha : Span.Rules T a)
    {w z : List A} (hw : 2 * t.n ≤ w.length) (hz : t.n ≤ z.length)
    (h : p.col = q.row → t.finish w ≠ t.start z)
    (g : q.col = p.row → t.finish z ≠ t.start w) :
    Commute (x p (value a w)) (x q (value a z)) := by
  rcases p with ⟨i,j,hij⟩
  rcases q with ⟨k,l,hkl⟩
  change (j = k → _) at h
  change (l = i → _) at g
  by_cases hj : j = k
  · subst k
    by_cases hi : l = i
    · subst l
      exact opposite t hn hij ha hw hz (h rfl) (g rfl)
    exact chain_commute hij hkl (Ne.symm hi) (mismatch t ha (by omega) hz (h rfl))
  by_cases hi : l = i
  · subst l
    exact (chain_commute hkl hij (Ne.symm hj) (mismatch t ha hz (by omega) (g rfl))).symm
  exact x_commute _ _ hj (Ne.symm hi) _ _

variable [NeZero L]

def idx (s : ZMod L) : Fin L := ⟨s.val,s.val_lt⟩

theorem idx_injective : Function.Injective (idx (L:=L)) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)

def site (s : ZMod L) (p : Root n × List A) : Root (n*L) :=
  blockPosition p.1 (idx (t.start p.2 + s),idx (t.finish p.2 + s))

variable (a)

def term (s : ZMod L) (p : Root n × List A) : St (n*L) R :=
  x (site t s p) (value a p.2)

variable {a}

theorem distinct (hn : 3 ≤ n) (ha : Span.Rules T a) {s r : ZMod L} (hne : s ≠ r)
    {p q : Root n × List A} (hp : 2 * t.n ≤ p.2.length) (hq : 2 * t.n ≤ q.2.length) :
    Commute (term t a s p) (term t a r q) := by
  apply positioned t (hn.trans (Nat.le_mul_of_pos_right _ (NeZero.pos L)))
    (site t s p) (site t r q) ha hp (by omega)
  · intro hm eq
    have e : t.finish p.2 + s = t.start q.2 + r :=
      idx_injective (congrArg Prod.snd (finProdFinEquiv.injective hm))
    rw [eq] at e
    exact hne (add_left_cancel e)
  · intro hm eq
    have e : t.finish q.2 + r = t.start p.2 + s :=
      idx_injective (congrArg Prod.snd (finProdFinEquiv.injective hm))
    rw [eq] at e
    exact hne.symm (add_left_cancel e)

/-- Change from the order of the input word to the order of the offsets.
Within each fixed offset the order of all factors is unchanged. -/
theorem collect {α β G : Type} [Group G] (f : α → β → G)
    (u : List α) (w : List β) (hu : u.Nodup)
    (hc : ∀ i j, i ≠ j → ∀ p ∈ w, ∀ q ∈ w, Commute (f i p) (f j q)) :
    (w.map fun p => (u.map fun i => f i p).prod).prod =
      (u.map fun i => (w.map (f i)).prod).prod := by
  induction u with
  | nil => simp
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp hu
    simp only [List.map_cons,List.prod_cons]
    rw [← ih hu]
    clear ih hu
    induction w with
    | nil => simp
    | cons p w ih =>
      have h := ih (fun i j ne b hb d hd => hc i j ne b (List.mem_cons_of_mem _ hb)
        d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.prod_cons,h]
      have cp : Commute (u.map fun j => f j p).prod (w.map (f i)).prod := by
        apply Commute.list_prod_left
        intro b hb
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
        apply Commute.list_prod_right
        intro d hd
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
        exact hc j i (fun e => hi (e ▸ hj)) p (List.mem_cons_self ..)
          q (List.mem_cons_of_mem _ hq)
      rw [mul_assoc, ← mul_assoc _ (w.map (f i)).prod,cp.eq,mul_assoc,mul_assoc]

omit [NeZero L] in
/-- Matrix addition in a block is root multiplication in any order. -/
theorem block_sum {I : Type} (p : Root n) (u : List I) (f : I → Matrix (Fin L) (Fin L) R) :
    blockRoot p (u.map f).sum = (u.map fun i => blockRoot p (f i)).prod := by
  induction u with
  | nil => simp [blockRoot_zero]
  | cons i u ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,blockRoot_add,ih]

theorem entry_sum (d : ℕ) (s : ZMod L) (r : R) :
    Matrix.scalar (Fin L) r * (cyclicShift L R ^ d) =
      (Finset.univ.toList.map fun b : ZMod L =>
        Matrix.single (idx (s + b)) (idx (s + (d : ZMod L) + b)) r).sum := by
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  apply Matrix.ext
  intro i j
  rw [Matrix.scalar_apply, Matrix.diagonal_mul, cyclicShift_pow (NeZero.pos L),
    Matrix.sum_apply,Finset.sum_eq_single ((i.val : ZMod L) - s)]
  · have eq : idx (i.val : ZMod L) = i := by
      exact Fin.ext ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt))
    rw [OAI.SourceBurnside.single_apply,add_sub_cancel,eq]
    have he : idx (s + (d : ZMod L) + ((i.val : ZMod L) - s)) = j ↔ (i.val + d) % L = j.val := by
      rw [add_right_comm,add_sub_cancel, ← Nat.cast_add, Fin.ext_iff]
      exact Iff.of_eq (congrArg (· = j.val) (ZMod.val_natCast _ _))
    simp [he, mul_ite]
  · intro b _ hne
    rw [OAI.SourceBurnside.single_apply, if_neg]
    intro h
    have e : s + b = (i.val : ZMod L) := by
      apply ZMod.val_injective L
      exact (congrArg Fin.val h.1).trans
        ((ZMod.val_natCast L i.val).trans (Nat.mod_eq_of_lt i.isLt)).symm
    exact hne (by rw [← e, add_sub_cancel_left])
  · simp

variable [Algebra (ZMod 2) R]

omit [NeZero L] in
theorem eval_entry (r : R) (d : ℕ) :
    matrixEval (cyclicShift L (ZMod 2)) (Polynomial.C r * Polynomial.X ^ d) =
      Matrix.scalar (Fin L) r * (cyclicShift L R ^ d) := by
  have he : numericMatrix (R:=R) (cyclicShift L (ZMod 2)) = cyclicShift L R := by
    ext i j
    by_cases h : (i.val+1)%L = j.val <;> simp [numericMatrix,cyclicShift,h]
  rw [map_mul,map_pow,matrixEval,Polynomial.eval₂RingHom'_apply,
    Polynomial.eval₂RingHom'_apply,Polynomial.eval₂_C,Polynomial.eval₂_X,he]

theorem expand (p : Root n × List A) :
    matrixSteinbergEval (cyclicShift L (ZMod 2))
      (x p.1 (Polynomial.C (value a p.2) * Polynomial.X ^ p.2.length)) =
      (Finset.univ.toList.map fun s : ZMod L => term t a s p).prod := by
  rw [matrixSteinbergEval_x,eval_entry,entry_sum _ (t.start p.2), block_sum]
  simp only [blockRoot_single]
  rfl

variable (a)

def word (w : List (Root n × List A)) : St n R :=
  (w.map fun p => x p.1 (value a p.2)).prod

def relocated (s : ZMod L) (w : List (Root n × List A)) : St (n*L) R :=
  (w.map (term t a s)).prod

variable {a}

/-- Add a fixed offset to every inner coordinate. -/
def translate (s : ZMod L) : Equiv.Perm (Fin (n*L)) :=
  let e : Fin L ≃ ZMod L :=
    ⟨fun i => (i.val : ZMod L), idx, fun i => Fin.ext
      ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt)), ZMod.natCast_zmod_val⟩
  let d := e.trans ((Equiv.addRight s).trans e.symm)
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) d).trans finProdFinEquiv)

omit [Algebra (ZMod 2) R] in
theorem translate_apply (s r : ZMod L) (i : Fin n) :
    translate s (blockIndex i (idx r)) = blockIndex i (idx (r+s)) := by
  simp [translate,blockIndex,idx]

omit [Algebra (ZMod 2) R] in
theorem translate_word (s : ZMod L) (w : List (Root n × List A)) :
    coordinateMap (translate s) (translate s).injective (relocated t a 0 w) =
      relocated t a s w := by
  rw [relocated,relocated,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,term,coordinateMap_x,site,add_zero]
  have e : (blockPosition p.1 (idx (t.start p.2),idx (t.finish p.2))).map
      (translate s) (translate s).injective =
        blockPosition p.1 (idx (t.start p.2 + s),idx (t.finish p.2 + s)) := by
    simp [OAI.SourceBurnside.Root.map,blockPosition,translate_apply]
  rw [e]

theorem same_offset (hn : 3 ≤ n) (w : List (Root n × List A))
    (h₀ : Elementary.representation (relocated t a 0 w) = 1) (s : ZMod L) :
    stable (relocated t a s w) = stable (relocated t a 0 w) := by
  rw [← translate_word, ← stable_pad, stable_permutation_fixed
    (hn.trans (Nat.le_mul_of_pos_right _ (NeZero.pos L))) _ _ h₀, stable_pad]

/-- Every offset contributes the same stable element, once. -/
theorem power (hn : 3 ≤ n) (ha : Span.Rules T a)
    (grade : R →+* Polynomial R)
    (hg : ∀ w, grade (value a w) = Polynomial.C (value a w) * Polynomial.X ^ w.length)
    (w : List (Root n × List A)) (hw : ∀ p ∈ w, 2 * t.n ≤ p.2.length)
    (h₀ : Elementary.representation (relocated t a 0 w) = 1) :
    cyclic grade (word a w) L = stable (relocated t a 0 w) ^ L := by
  have E : matrixSteinbergEval (cyclicShift L (ZMod 2))
      (OAI.SourceBurnside.Steinberg.map grade (word a w)) =
        (w.map fun p => (Finset.univ.toList.map fun s : ZMod L => term t a s p).prod).prod := by
    simp only [word,map_list_prod,List.map_map,Function.comp_def,map_x,hg,expand t]
  have H := collect (term (n:=n) t a) (Finset.univ : Finset (ZMod L)).toList w
    (Finset.nodup_toList _) (fun _ _ hne _ hp _ hq => distinct t hn ha hne (hw _ hp) (hw _ hq))
  unfold cyclic
  change stable (matrixSteinbergEval _ (OAI.SourceBurnside.Steinberg.map grade (word a w))) = _
  rw [E,H]
  change stable (Finset.univ.toList.map fun s : ZMod L => relocated t a s w).prod = _
  rw [map_list_prod,List.map_map]
  simp only [Function.comp_def,same_offset t hn w h₀]
  simp [ZMod.card]

omit [Algebra (ZMod 2) R] [NeZero L] in
theorem enlarge_block {m : ℕ} (h : n ≤ m) (p : Root n) (B : Matrix (Fin L) (Fin L) R) :
    enlarge (Nat.mul_le_mul_right L h) (blockRoot p B) =
      blockRoot (OAI.SourceBurnside.Root.map (Fin.castLE h) (Fin.castLE_injective h) p) B := by
  induction B using Matrix.induction_on' with
  | h_zero => rw [blockRoot_zero,blockRoot_zero,map_one]
  | h_add C D hc hd => rw [blockRoot_add,blockRoot_add,map_mul,hc,hd]
  | h_std_basis i j b => rw [blockRoot_single,blockRoot_single]; rfl

omit [NeZero L] in
theorem cyclic_enlarge {m : ℕ} (h : n ≤ m) (grade : R →+* Polynomial R)
    (z : St n R) (L : ℕ) :
    cyclic grade (enlarge h z) L = cyclic grade z L := by
  let f (n : ℕ) := (matrixSteinbergEval (cyclicShift L (ZMod 2))).comp
    (OAI.SourceBurnside.Steinberg.map (n:=n) grade)
  have he : (f m).comp (enlarge h) = (enlarge (Nat.mul_le_mul_right L h)).comp (f n) := by
    apply OAI.SourceBurnside.Steinberg.hom_ext
    intro p b
    change f m (x (OAI.SourceBurnside.Root.map (Fin.castLE h) (Fin.castLE_injective h) p) b) = enlarge _ (f n (x p b))
    simp only [f,MonoidHom.comp_apply,map_x,matrixSteinbergEval_x]
    exact (enlarge_block h p _).symm
  exact (congrArg stable (DFunLike.congr_fun he z)).trans (stable_enlarge _ _)

end Offsets
end
end ShortGroups.Steinberg.Congruence
