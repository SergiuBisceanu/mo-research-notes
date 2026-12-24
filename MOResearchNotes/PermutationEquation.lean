import Mathlib

/-! # A linear lower bound for a permutation equation
On each triple, two transpositions give an obstruction to an approximate cube. -/
namespace MOResearchNotes.PermutationEquation
open Equiv
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

def dist (p q : Perm α) : ℕ := hammingDist p q

lemma dist_left (s p q : Perm α) : dist (s*p) (s*q) = dist p q :=
  hammingDist_comp (fun _ => s) fun _ => s.injective

lemma dist_right (p q s : Perm α) : dist (p*s) (q*s) = dist p q := by
  classical
  simp only [dist, hammingDist, Equiv.Perm.mul_apply]
  let e := s.subtypeEquiv (p := fun i => p (s i) ≠ q (s i)) (q := fun i => p i ≠ q i)
    (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

lemma dist_inv (p q : Perm α) : dist p⁻¹ q⁻¹ = dist p q := by
  calc dist p⁻¹ q⁻¹ = dist (p*p⁻¹*q) (p*q⁻¹*q) := by rw [dist_right,dist_left]
       _ = dist q p := by simp [mul_assoc]
       _ = dist p q := hammingDist_comm _ _

lemma dist_conj (x u w : Perm α) :
    dist (x*w*x⁻¹) (u*w*u⁻¹) ≤ 2*dist x u := by
  calc dist (x*w*x⁻¹) (u*w*u⁻¹)
        ≤ dist (x*w*x⁻¹) (u*w*x⁻¹) + dist (u*w*x⁻¹) (u*w*u⁻¹) := hammingDist_triangle _ _ _
      _ = 2*dist x u := by rw [dist_right, dist_right, dist_left, dist_inv]; omega

omit [Fintype α] [DecidableEq α] in
/-- Two points fixed by a reversing involution cannot both occur among a
length-nine orbit at distinct steps. -/
lemma unique_reflection_fixed {u s : Perm α} (rev : SemiconjBy s u u⁻¹)
    {a b : α} (ha : s a = a) (hb : s b = b)
    (per : MulAction.period u a = 9) {e : ℤ} (he : u ^ e • a = b) :
    (9 : ℤ) ∣ e := by
  have invEq : u ^ (-e) • a = b := by
    have hu := congrArg (fun w : Perm α => w • a) (rev.zpow_right e).eq
    simpa [mul_smul, he, ha, hb, inv_zpow, zpow_neg] using hu.symm
  have fix : u ^ (e+e) • a = a := by
    calc u ^ (e+e) • a = u^e • (u^e • a) := by rw [zpow_add, mul_smul]
         _ = u^e • (u^(-e) • a) := by rw [he,invEq]
         _ = a := by rw [← mul_smul, ← zpow_add]; simp
  have hd := MulAction.zpow_smul_eq_iff_period_dvd.mp fix
  rw [per] at hd
  norm_num at hd
  omega

abbrev Point (k : ℕ) := Fin k × Fin 3

def sigma (k : ℕ) : Perm (Point k) := (Equiv.refl _).prodCongr (Equiv.swap 1 2)
def tau (k : ℕ) : Perm (Point k) := (Equiv.refl _).prodCongr (Equiv.swap 0 1)

lemma sigma_sq (k : ℕ) : sigma k * sigma k = 1 := by
  ext ⟨i,j⟩ <;> fin_cases j <;> rfl
lemma tau_sq (k : ℕ) : tau k * tau k = 1 := by
  ext ⟨i,j⟩ <;> fin_cases j <;> rfl

private def Good {k} (u : Perm (Point k)) (i : Fin k) : Prop :=
  ∀ j, (u^3) (i,j) = (tau k * sigma k) (i,j)

private lemma good_period {k} {u : Perm (Point k)} {i} (h : Good u i) :
    MulAction.period u (i,(0:Fin 3)) = 9 := by
  have h0 : (u^3) (i,0) = (i,1) := h 0
  have h1 : (u^3) (i,1) = (i,2) := h 1
  have h2 : (u^3) (i,2) = (i,0) := h 2
  have h9 : (u^9) • (i,(0 : Fin 3)) = (i,0) := by
    change (u^9) (i,0) = _
    rw [show (9:ℕ)=3+3+3 by decide, pow_add, pow_add]
    change (u^3) ((u^3) ((u^3) (i,0))) = _
    rw [h0,h1,h2]
  have dvd9 := MulAction.pow_smul_eq_iff_period_dvd.mp h9
  have ndvd3 : ¬MulAction.period u (i,(0:Fin 3)) ∣ 3 := by
    intro hd
    have bad : u^3 • (i,(0:Fin 3)) = (i,0) := MulAction.pow_smul_eq_iff_period_dvd.mpr hd
    change (u^3) (i,0) = (i,0) at bad
    rw [h0] at bad
    simp at bad
  have hpos : 0 < MulAction.period u (i,(0:Fin 3)) := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    rw [this] at dvd9
    norm_num at dvd9
  have hle := Nat.le_of_dvd (by decide : 0 < 9) dvd9
  generalize MulAction.period u (i,(0:Fin 3)) = t at *
  interval_cases t <;> norm_num at *

/-- We mark a target letter when its preimages under x and u differ. -/
private def Mark {k} (x u : Perm (Point k)) (i : Fin k) (j : Fin 3) : Prop :=
  x⁻¹ (i,j) ≠ u⁻¹ (i,j)

private def Empty {k} (x u : Perm (Point k)) (i : Fin k) : Prop :=
  ∀ j, ¬Mark x u i j

private def Double {k} (x u : Perm (Point k)) (i : Fin k) : Prop :=
  (Mark x u i 0 ∨ Mark x u i 1) ∧ Mark x u i 2

/-- On a τ-orbit missing all marks, replacing the conjugator x by u has no effect. -/
private lemma unmarked {k} {x u : Perm (Point k)}
    (hw : u * sigma k = x⁻¹ * tau k * x) (hc : u * (u * sigma k) * u⁻¹ = u^3 * sigma k)
    {i : Fin k} {j l : Fin 3} (hp : tau k (i,j) = (i,l))
    (hj : ¬Mark x u i j) (hl : ¬Mark x u i l) :
    (u^3 * sigma k) (i,j) = (i,l) := by
  unfold Mark at hj hl
  rw [← hc, hw]
  simp only [Perm.mul_apply, ← not_ne_iff.mp hj, Perm.apply_inv_self, hp, not_ne_iff.mp hl]

private lemma empty_good {k} {x u : Perm (Point k)}
    (hw : u * sigma k = x⁻¹ * tau k * x) (hc : u * (u * sigma k) * u⁻¹ = u^3 * sigma k)
    {i : Fin k} (h : Empty x u i) : Good u i := by
  intro j
  fin_cases j
  · exact unmarked hw hc (l := 1) rfl (h 0) (h 1)
  · exact unmarked hw hc (l := 2) rfl (h 2) (h 2)
  · exact unmarked hw hc (l := 0) rfl (h 1) (h 0)

/-- Positions +1 and -1 are the swapped letters of one other triple. The
new involution sends them to positions 2 and 4, missing both old τ-orbits. -/
private lemma partner {k} {x u : Perm (Point k)}
    (rev : SemiconjBy (sigma k) u u⁻¹)
    (hw : u * sigma k = x⁻¹ * tau k * x) (hc : u * (u * sigma k) * u⁻¹ = u^3 * sigma k)
    {i : Fin k} (h : Empty x u i) :
    Double x u (u (i,0)).1 ∧ (u (i,0)).2 ≠ 0 := by
  let z (m : ℤ) := u^m • (i,(0:Fin 3))
  have refl (m : ℤ) : sigma k (z m) = z (-m) := by
    have H := congrArg (fun w : Perm (Point k) => w • (i,(0:Fin 3))) (rev.zpow_right m).eq
    simpa [mul_smul, inv_zpow, zpow_neg, show sigma k (i,0) = (i,0) from rfl, z] using H
  have act (m : ℤ) : (u^3 * sigma k) (z m) = z (3-m) := by
    rw [Perm.mul_apply,refl]
    dsimp only [z]
    rw [sub_eq_add_neg, zpow_add, mul_smul]
    rw [show (3:ℤ) = ↑(3:ℕ) from rfl, zpow_natCast]
    rfl
  have distinct (a b : ℤ) (hab : ¬(9:ℤ) ∣ a-b) : z a ≠ z b := by
    intro eq
    have fix : u ^ (a-b) • (i,(0:Fin 3)) = (i,0) := by
      rw [show a-b = -b+a by omega, zpow_add, mul_smul, show u^a • (i,(0:Fin 3)) = _ from eq,
          ← mul_smul, ← zpow_add]; simp
    have dvd := MulAction.zpow_smul_eq_iff_period_dvd.mp fix
    rw [good_period (empty_good hw hc h)] at dvd
    exact hab dvd
  have pair : z 1 = u (i,0) := by simp [z]
  have off : z 1 ≠ z (-1) := distinct _ _ (by decide)
  have miss (m : ℤ) (hm : m = 1 ∨ m = -1) :
      sigma k ((u^3*sigma k) (z m)) ≠ (u^3*sigma k) (z m) ∧ (u^3*sigma k) (z m) ≠ z m := by
    rw [act, refl]
    rcases hm with rfl|rfl <;> exact ⟨distinct _ _ (by decide), distinct _ _ (by decide)⟩
  generalize hu : u (i,0) = b at pair ⊢
  obtain ⟨j,l⟩ := b
  have other : z (-1) = sigma k (j,l) := (refl 1).symm.trans (congrArg _ pair)
  have both : (z 1 = (j,1) ∧ z (-1) = (j,2)) ∨ (z 1 = (j,2) ∧ z (-1) = (j,1)) := by
    fin_cases l
    · exact (off (pair.trans other.symm)).elim
    · exact Or.inl ⟨pair, other⟩
    · exact Or.inr ⟨pair, other⟩
  have H := miss 1 (Or.inl rfl)
  have K := miss (-1) (Or.inr rfl)
  have hl : l ≠ 0 := by
    rintro rfl
    exact off (pair.trans other.symm)
  refine ⟨⟨?_,?_⟩,hl⟩
  · by_contra! h
    have e := unmarked hw hc (l := 0) rfl h.2 h.1
    rcases both with ⟨h1,_⟩|⟨_,h1⟩
    · rw [h1,e] at H; exact H.1 rfl
    · rw [h1,e] at K; exact K.1 rfl
  · by_contra h
    have e := unmarked hw hc (l := 2) rfl h h
    rcases both with ⟨_,h2⟩|⟨h2,_⟩
    · rw [h2] at K; exact K.2 e
    · rw [h2] at H; exact H.2 e

private lemma count_marks {k} {x u : Perm (Point k)}
    (rev : SemiconjBy (sigma k) u u⁻¹)
    (hw : u * sigma k = x⁻¹ * tau k * x) (hc : u * (u * sigma k) * u⁻¹ = u^3 * sigma k) :
    k ≤ dist x u := by
  let f : {i // Empty x u i} → {i // Double x u i} :=
    fun i => ⟨(u (i.val,0)).1,(partner rev hw hc i.property).1⟩
  have inj : Function.Injective f := by
    intro i j h
    have he : (u (i.val,0)).1 = (u (j.val,0)).1 := congrArg Subtype.val h
    have test : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a = b ∨ a = Equiv.swap 1 2 b := by decide
    rcases test _ _ (partner rev hw hc i.property).2 (partner rev hw hc j.property).2 with e|e
    · exact Subtype.ext (congrArg Prod.fst (u.injective (Prod.ext he e)))
    · have h₁ : u (i.val,0) = sigma k (u (j.val,0)) := Prod.ext he e
      have h₂ : u ^ (2:ℤ) • (i.val,(0:Fin 3)) = (j.val,0) := by
        have h₃ : sigma k (u (j.val,0)) = u⁻¹ (j.val,0) :=
          congrArg (fun p : Perm (Point k) => p (j.val,0)) rev.eq
        rw [show (2:ℤ) = ↑(2:ℕ) from rfl, zpow_natCast,pow_two]
        change u (u (i.val,0)) = _
        rw [h₁,h₃,Perm.apply_inv_self]
      have hd := unique_reflection_fixed rev (a := (i.val,0)) (b := (j.val,0)) rfl rfl
        (good_period (empty_good hw hc i.property)) h₂
      exact (by norm_num at hd)
  have comp := Fintype.card_le_of_injective f inj
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter] at comp
  rw [← dist_inv,dist,hammingDist,Finset.card_filter,Fintype.sum_prod_type]
  have estimate : (∑ _ : Fin k, 1) + (∑ i, if Double x u i then 1 else 0) ≤
      (∑ i, ∑ j : Fin 3, if x⁻¹ (i,j) ≠ u⁻¹ (i,j) then 1 else 0) +
      (∑ i, if Empty x u i then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Double, Empty, Mark, Fin.sum_univ_succ, Fin.forall_fin_succ]
    norm_num
    split_ifs <;> first | omega | tauto
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at estimate
  omega

/-- Two explicit permutations on disjoint triples are conjugate involutions. -/
theorem conjugate (k : ℕ) : ∃ c : Perm (Point k), c * sigma k * c⁻¹ = tau k := by
  refine ⟨(Equiv.refl _).prodCongr (Equiv.swap 0 2), ?_⟩
  ext ⟨i,j⟩ <;> fin_cases j <;> rfl

/-- On 3k letters, every solution candidate to the permutation equation has at
least k disagreements. The integer form also covers an empty domain. -/
theorem sharp_hamming_obstruction (k : ℕ) (x : Perm (Point k)) :
    k ≤ dist (x^2 * sigma k) (tau k * x) := by
  let s := sigma k
  let t := tau k
  let u := x⁻¹ * t * x * s
  let w := u * s
  have hs : s*s = 1 := sigma_sq k
  have ht : t*t = 1 := tau_sq k
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
  have rev : SemiconjBy s u u⁻¹ := by
    change s * u = u⁻¹ * s
    simp [u, mul_inv_rev, hsi, hti, mul_assoc]
  have hdu : dist (x^2*s) (t*x) = dist x u := by
    calc dist (x^2*s) (t*x) = dist (x⁻¹*(x^2*s)*s) (x⁻¹*(t*x)*s) := by
           rw [dist_right,dist_left]
         _ = dist x u := by simp [u, pow_two, mul_assoc, hs]
  have hw : w = x⁻¹*t*x := by simp [w,u,mul_assoc,hs]
  have hcube : u*w*u⁻¹*s = u^3 := by
    have h : s*u⁻¹ = u*s := by
      have hh := congrArg (fun z => u*z*u⁻¹) rev.eq
      simpa [mul_assoc] using hh.symm
    calc u*w*u⁻¹*s = u*u*(s*u⁻¹)*s := by dsimp [w]; group
         _ = u^3 := by rw [h]; simp [pow_succ, mul_assoc, hs]
  have hc : u * (u * s) * u⁻¹ = u^3 * s := by
    have h := congrArg (fun p : Perm (Point k) => p * s) hcube
    change u * w * u⁻¹ * s * s = u^3 * s at h
    rw [mul_assoc,hs,mul_one] at h
    exact h
  rw [hdu]
  exact count_marks rev hw hc

theorem hamming_obstruction (k : ℕ) (x : Perm (Point k)) :
    3*k ≤ 9 * dist (x^2 * sigma k) (tau k * x) := by
  have := sharp_hamming_obstruction k x
  omega

private lemma relabel_dist {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (p q : Perm α) :
    dist (e.permCongrHom p) (e.permCongrHom q) = dist p q := by
  classical
  let h := e.subtypeEquiv (p := fun i => p i ≠ q i)
    (q := fun j => e.permCongr p j ≠ e.permCongr q j) (fun i => by simp)
  simpa only [dist,hammingDist,Equiv.permCongrHom_coe,Fintype.card_subtype] using
    (Fintype.card_congr h).symm

/-- A sharp witness can be made from two or three triples at a time. -/
def Attains (k : ℕ) : Prop :=
  ∃ x : Perm (Point k), dist (x^2 * sigma k) (tau k * x) = k

private def two : Perm (Point 2) where
  toFun i := ![![(0,1),(1,2),(1,0)],![(0,0),(0,2),(1,1)]] i.1 i.2
  invFun i := ![![(1,0),(0,0),(1,1)],![(0,2),(1,2),(0,1)]] i.1 i.2
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def three : Perm (Point 3) where
  toFun i := ![![(0,1),(0,2),(1,2)],![(2,1),(2,2),(1,1)],![(0,0),(2,0),(1,0)]] i.1 i.2
  invFun i := ![![(2,0),(0,0),(0,1)],![(2,2),(1,2),(0,2)],![(2,1),(1,0),(1,1)]] i.1 i.2
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private theorem two_ok : Attains 2 := ⟨two,by decide⟩
private theorem three_ok : Attains 3 := ⟨three,by decide⟩

private lemma join {a b : ℕ} (ha : Attains a) (hb : Attains b) : Attains (a+b) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  let e : (Point a ⊕ Point b) ≃ Point (a+b) :=
    (Equiv.sumProdDistrib (Fin a) (Fin b) (Fin 3)).symm.trans
      (finSumFinEquiv.prodCongr (Equiv.refl _))
  have hs : e.permCongrHom ((sigma a).sumCongr (sigma b)) = sigma (a+b) := by
    ext z : 1
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [Equiv.permCongrHom_coe,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    cases x <;> rfl
  have ht : e.permCongrHom ((tau a).sumCongr (tau b)) = tau (a+b) := by
    ext z : 1
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [Equiv.permCongrHom_coe,Equiv.permCongr_apply,Equiv.symm_apply_apply]
    cases x <;> rfl
  refine ⟨e.permCongrHom (p.sumCongr q), ?_⟩
  rw [← hs,← ht,← map_pow,← map_mul,← map_mul,relabel_dist,pow_two,Perm.sumCongr_mul,
    Perm.sumCongr_mul,Perm.sumCongr_mul]
  refine Eq.trans ?_ (congrArg₂ Nat.add hp hq)
  simp only [dist,hammingDist,Finset.card_filter,Fintype.sum_sum_type,pow_two]
  simp [Perm.sumCongr]

theorem attained (k : ℕ) (hk : 2 ≤ k) : Attains k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 4
    · interval_cases k
      · exact two_ok
      · exact three_ok
    · have h' := join (ih (k-2) (by omega) (by omega)) two_ok
      rwa [Nat.sub_add_cancel hk] at h'

theorem one_triple (x : Perm (Point 1)) : 2 ≤ dist (x^2 * sigma 1) (tau 1 * x) := by
  have h := sharp_hamming_obstruction 1 x
  let g := x^2 * sigma 1
  let t := tau 1 * x
  have ht : dist g t = (t⁻¹ * g).support.card := by
    rw [← dist_left t⁻¹, inv_mul_cancel]
    simp only [dist,hammingDist,Perm.one_apply,Perm.support]
  change 1 ≤ dist g t at h
  change 2 ≤ dist g t
  rw [ht] at h ⊢
  have := Perm.card_support_ne_one (t⁻¹ * g)
  omega

/-- The exact minimum number of errors on the prescribed triples. -/
theorem minimum_errors (k : ℕ) (hk : 1 ≤ k) :
    IsLeast (Set.range (fun x : Perm (Point k) => dist (x^2 * sigma k) (tau k * x)))
      (if k = 1 then 2 else k) := by
  by_cases h : k = 1
  · subst k
    simp only [if_true]
    exact ⟨⟨tau 1,by decide⟩,fun _ ⟨x,hx⟩ => hx ▸ one_triple x⟩
  · rw [if_neg h]
    exact ⟨attained k (by omega),fun _ ⟨x,hx⟩ => hx ▸ sharp_hamming_obstruction k x⟩

/-- The counterexample in the standard symmetric group on 3k letters,
with both involution identities and the explicit conjugacy witness. -/
theorem sharp_symmetric_group_counterexample (k : ℕ) :
    ∃ s t : Perm (Fin (3*k)), s*s = 1 ∧ t*t = 1 ∧ (∃ c, c*s*c⁻¹ = t) ∧
      ∀ x, k ≤ dist (x^2*s) (t*x) := by
  let e : Point k ≃ Fin (3*k) := (finProdFinEquiv (m := k) (n := 3)).trans (finCongr (Nat.mul_comm k 3))
  let C := e.permCongrHom
  refine ⟨C (sigma k),C (tau k),?_,?_,?_,?_⟩
  · rw [←map_mul,sigma_sq,map_one]
  · rw [←map_mul,tau_sq,map_one]
  · obtain ⟨a,ha⟩ := conjugate k
    exact ⟨C a,by rw [←map_inv,←map_mul,←map_mul,ha]⟩
  · intro x
    obtain ⟨y,rfl⟩ := C.surjective x
    rw [←map_pow,←map_mul,←map_mul]
    change k ≤ dist (e.permCongrHom _) (e.permCongrHom _)
    rw [relabel_dist]
    exact sharp_hamming_obstruction k y

/-- The original public bound, retained as a consequence of the sharp one. -/
theorem symmetric_group_counterexample (k : ℕ) :
    ∃ s t : Perm (Fin (3*k)), s*s = 1 ∧ t*t = 1 ∧ (∃ c, c*s*c⁻¹ = t) ∧
      ∀ x, 3*k ≤ 9 * dist (x^2*s) (t*x) := by
  obtain ⟨s,t,hs,ht,hc,h⟩ := sharp_symmetric_group_counterexample k
  exact ⟨s,t,hs,ht,hc,fun x => by have := h x; omega⟩

end MOResearchNotes.PermutationEquation
