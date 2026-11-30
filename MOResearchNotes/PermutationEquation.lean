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

private lemma good_count {k} (u : Perm (Point k)) (rev : SemiconjBy (sigma k) u u⁻¹) :
    9 * Fintype.card {i // Good u i} ≤ 3 * k := by
  let f : {i // Good u i} × Fin 9 → Point k :=
    fun z => u ^ (z.2.val : ℤ) • (z.1.val, (0:Fin 3))
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change u ^ (a.val : ℤ) • (i.val,(0:Fin 3)) =
      u ^ (b.val : ℤ) • (j.val,(0:Fin 3)) at he
    have hdiff : u ^ ((a.val : ℤ) - b.val) • (i.val,(0:Fin 3)) = (j.val,0) := by
      rw [show (a.val : ℤ) - b.val = -(b.val : ℤ) + a.val by omega, zpow_add, mul_smul, he,
          ← mul_smul, ← zpow_add]
      simp
    have hd := unique_reflection_fixed rev (a := (i.val,0)) (b := (j.val,0))
      rfl rfl (good_period i.property) hdiff
    have av := a.isLt
    have bv := b.isLt
    have e : a = b := Fin.ext (by omega)
    subst b
    simp at hdiff
    exact Prod.ext (Subtype.ext hdiff) rfl
  simpa [f, Nat.mul_comm] using Fintype.card_le_of_injective f inj

private lemma bad_count {k} (u : Perm (Point k)) :
    k - Fintype.card {i // Good u i} ≤ dist (tau k * sigma k) (u^3) := by
  classical
  let f : {i // ¬ Good u i} → {z : Point k // (tau k * sigma k) z ≠ (u^3) z} :=
    fun i => ⟨(i.val, Classical.choose (not_forall.mp i.property)),
      Ne.symm (Classical.choose_spec (not_forall.mp i.property))⟩
  have inj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (congrArg (fun z => z.val.1) h)
  have h := Fintype.card_le_of_injective f inj
  change Fintype.card {i // ¬ Good u i} ≤ _ at h
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at h
  simpa only [dist, hammingDist, Fintype.card_subtype] using h

/-- Two explicit permutations on disjoint triples are conjugate involutions. -/
theorem conjugate (k : ℕ) : ∃ c : Perm (Point k), c * sigma k * c⁻¹ = tau k := by
  refine ⟨(Equiv.refl _).prodCongr (Equiv.swap 0 2), ?_⟩
  ext ⟨i,j⟩ <;> fin_cases j <;> rfl

/-- On 3k letters, every solution candidate to the permutation equation has at
least (3k)/9 disagreements. The integer form also covers an empty domain. -/
theorem hamming_obstruction (k : ℕ) (x : Perm (Point k)) :
    3*k ≤ 9 * dist (x^2 * sigma k) (tau k * x) := by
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
  have hp : x*w*x⁻¹*s = t*s := by rw [hw]; group
  have hcube : u*w*u⁻¹*s = u^3 := by
    have h : s*u⁻¹ = u*s := by
      have hh := congrArg (fun z => u*z*u⁻¹) rev.eq
      simpa [mul_assoc] using hh.symm
    calc u*w*u⁻¹*s = u*u*(s*u⁻¹)*s := by dsimp [w]; group
         _ = u^3 := by rw [h]; simp [pow_succ, mul_assoc, hs]
  have hd : dist (t*s) (u^3) ≤ 2*dist x u := by
    rw [←hp,←hcube,dist_right]
    exact dist_conj x u w
  have good := good_count u rev
  have bad := bad_count u
  change k - Fintype.card {i // Good u i} ≤ dist (t*s) (u^3) at bad
  change 3*k ≤ 9 * dist (x^2*s) (t*x)
  omega


private lemma relabel_dist {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (p q : Perm α) :
    dist (e.permCongrHom p) (e.permCongrHom q) = dist p q := by
  classical
  let h := e.subtypeEquiv (p := fun i => p i ≠ q i)
    (q := fun j => e.permCongr p j ≠ e.permCongr q j) (fun i => by simp)
  simpa only [dist,hammingDist,Equiv.permCongrHom_coe,Fintype.card_subtype] using
    (Fintype.card_congr h).symm

/-- The counterexample in the standard symmetric group on 3k letters,
with both involution identities and the explicit conjugacy witness. -/
theorem symmetric_group_counterexample (k : ℕ) :
    ∃ s t : Perm (Fin (3*k)), s*s = 1 ∧ t*t = 1 ∧ (∃ c, c*s*c⁻¹ = t) ∧
      ∀ x, 3*k ≤ 9 * dist (x^2*s) (t*x) := by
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
    change 3*k ≤ 9*dist (e.permCongrHom _) (e.permCongrHom _)
    rw [relabel_dist]
    exact hamming_obstruction k y

end MOResearchNotes.PermutationEquation
