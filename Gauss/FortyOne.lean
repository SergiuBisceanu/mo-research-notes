import Gauss.Descent

/-!
The unit of ℤ[∛41].  The trace of a possible prime root would need to be
an integer multiple of three within 2/√V of its real value V.  Six
rational intervals suffice to rule out all proper powers.  We deduce
generation of the entire norm-one group without using a unit theorem.
-/

namespace Gauss.FortyOne

open Gauss.Descent

def w : Triple := ⟨-211991370839, 305478475184, -70761183382⟩

def U : Triple :=
  ⟨931197095781897587447729, 270051748734525954034260, 78316338533401657636358⟩

theorem certificate :
    norm 41 w = 1 ∧ adj 41 w = U ∧ norm 41 U = 1 ∧ mul 41 w U = const 1 := by
  decide

variable {ν : ℝ}

theorem root_bounds (hν : ν^3 = 41) : 17/5 < ν ∧ ν < 4 := by
  have ho : Odd 3 := by decide
  constructor <;> apply ho.pow_lt_pow.mp <;> rw [hν] <;> norm_num

theorem irrational_root (hν : ν^3 = 41) : Irrational ν := by
  obtain ⟨hl,hu⟩ := root_bounds hν
  refine irrational_nrt_of_notint_nrt 3 41 (by exact_mod_cast hν) ?_ (by decide)
  rintro ⟨k, hk⟩
  have h₁ : (3:ℝ) < k := by linarith
  have h₂ : (k:ℝ) < 4 := by linarith
  have : 3 < k := by exact_mod_cast h₁
  have : k < 4 := by exact_mod_cast h₂
  omega

/-- Symmetric factorization of the norm in the three scaled coordinates. -/
theorem identities (hν : ν^3 = 41) (t : Triple) (ht : norm 41 t = 1) :
    let V := eval ν t
    let x := (t.a:ℝ)
    let y := (t.b:ℝ)*ν
    let z := (t.c:ℝ)*ν^2
    V * ((3*x-V)^2 + 3*(y-z)^2) = 4 ∧
    V * ((3*z-V)^2 + 3*(x-y)^2) = 4 := by
  have hn : (↑(norm 41 t) : ℝ) = 1 := by rw [ht, Int.cast_one]
  unfold Descent.norm at hn
  push_cast at hn
  dsimp only [eval]
  rw [show (1681:ℝ) = 41^2 by norm_num, show (123:ℝ) = 3*41 by norm_num, ← hν] at hn
  constructor <;> linear_combination 4*hn

theorem positive (hν : ν^3 = 41) {t : Triple} (ht : norm 41 t = 1) :
    0 < eval ν t := by
  have h := (identities hν t ht).1
  by_contra! hle
  have hh := mul_nonpos_of_nonpos_of_nonneg hle
    (show 0 ≤ (3*(t.a:ℝ)-eval ν t)^2 + 3*((t.b:ℝ)*ν-t.c*ν^2)^2 by positivity)
  linarith

theorem trace_bound (hν : ν^3 = 41) {t : Triple} (ht : norm 41 t = 1) :
    eval ν t * (3*(t.a:ℝ) - eval ν t)^2 ≤ 4 := by
  have h := (identities hν t ht).1
  rw [← h]
  gcongr
  · exact (positive hν ht).le
  · exact le_add_of_nonneg_right (by positivity)

theorem gap (hν : ν^3 = 41) {t : Triple} (ht : norm 41 t = 1)
    (hv : 1 < eval ν t) : 31 < eval ν t := by
  obtain ⟨ha,hc⟩ := identities hν t ht
  have hα := (root_bounds hν).1
  have hα' : 11 < ν^2 := by nlinarith
  have h₁ : 3*((t.b:ℝ)*ν-t.c*ν^2)^2 ≤ 4 := by
    refine le_trans ?_ ha.le
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _))
      (le_mul_of_one_le_left (by positivity) hv.le)
  have h₂ : (3*((t.c:ℝ)*ν^2)-eval ν t)^2 ≤ 4 := by
    refine le_trans ?_ hc.le
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_mul_of_one_le_left (by positivity) hv.le)
  have hn : t.c ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, zero_mul, sub_zero, mul_pow] at h₁
    have hb : t.b = 0 := by
      by_contra hb
      have hh : (1:ℝ) ≤ |(t.b:ℝ)| := by exact_mod_cast Int.one_le_abs hb
      have hh' := one_le_pow₀ hh (n:=2)
      rw [sq_abs] at hh'
      nlinarith
    have ho : Odd 3 := by decide
    have h : t.a = 1 := ho.strictMono_pow.injective (by simpa [Descent.norm, hz, hb] using ht)
    simp [eval, hz, hb, h] at hv
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : (t.c:ℝ) ≤ -1 := by exact_mod_cast (show t.c ≤ -1 by omega)
    have hm : (t.c:ℝ)*ν^2 ≤ -11 := by nlinarith
    nlinarith
  · have hh : 1 ≤ (t.c:ℝ) := by exact_mod_cast (show 1 ≤ t.c by omega)
    have hm : 11 < (t.c:ℝ)*ν^2 := by nlinarith
    nlinarith

theorem U_large (hν : ν^3 = 41) : 1 < eval ν U := by
  have hn := (root_bounds hν).1
  norm_num [eval, U]
  nlinarith

theorem U_bounds (hν : ν^3 = 41) :
    2793591287345692762343186 < eval ν U ∧ eval ν U < 2793591287345692762343188 := by
  have hb := gap hν certificate.2.2.1 (U_large hν)
  have ht := trace_bound hν certificate.2.2.1
  have hc : (3*(U.a:ℝ) - eval ν U)^2 < 1 := by
    by_contra! h
    nlinarith
  have ha : (U.a:ℝ) = 931197095781897587447729 := by norm_num [U]
  rw [ha] at hc
  constructor <;> nlinarith

/-- An interval between consecutive multiples of three excludes a root
as soon as both margins are wider than its trace error. -/
theorem exclude {V : ℝ} {a : ℤ} {p : ℕ} (hV : 0 < V)
    (ht : V*(3*(a:ℝ)-V)^2 ≤ 4)
    (hb : 2793591287345692762343186 < V^p ∧ V^p < 2793591287345692762343188)
    (m : ℤ) (δ : ℝ) (hd : 0 < δ)
    (hδ : 4 < (3*(m:ℝ)+δ)*δ^2)
    (hl : (3*(m:ℝ)+δ)^p ≤ 2793591287345692762343186)
    (hu : 2793591287345692762343188 ≤ (3*((m:ℝ)+1)-δ)^p)
    (hpos : 0 ≤ 3*((m:ℝ)+1)-δ) : False := by
  have h₁ : 3*(m:ℝ)+δ < V := by
    by_contra! h
    exact (not_le_of_gt hb.1) ((pow_le_pow_left₀ hV.le h p).trans hl)
  have h₂ : V < 3*((m:ℝ)+1)-δ := by
    by_contra! h
    exact (not_le_of_gt hb.2) (hu.trans (pow_le_pow_left₀ hpos h p))
  have hs : δ^2 ≤ (3*(a:ℝ)-V)^2 := by
    rcases le_or_gt a m with h | h
    · have h' : (a:ℝ) ≤ m := by exact_mod_cast h
      nlinarith
    · have h' : (m:ℝ)+1 ≤ a := by exact_mod_cast (show m+1 ≤ a by omega)
      nlinarith
  have hf : 4 < V*δ^2 := hδ.trans (mul_lt_mul_of_pos_right h₁ (by positivity))
  exact hf.not_ge ((mul_le_mul_of_nonneg_left hs hV.le).trans ht)

set_option maxHeartbeats 800000 in
theorem no_prime_power (hν : ν^3 = 41) {t : Triple} (ht : norm 41 t = 1)
    (hv : 1 < eval ν t) {p : ℕ} (hp : Nat.Prime p) :
    eval ν t ^ p ≠ eval ν U := by
  intro he
  have hm := gap hν ht hv
  have hb := U_bounds hν
  rw [← he] at hb
  have h17 : p < 17 := by
    by_contra! h
    have hh := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 31) hm.le 17).trans
      (pow_le_pow_right₀ hv.le h)
    norm_num at hh
    linarith [hb.2]
  have hc := exclude (positive hν ht) (trace_bound hν ht) hb
  have hs : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · apply hc 557134662292 (1/5) <;> norm_num
  · apply hc 46946119 (1/2) <;> norm_num
  · apply hc 25829 (1/2) <;> norm_num
  · apply hc 1035 (1/2) <;> norm_num
  · apply hc 55 (1/2) <;> norm_num
  · apply hc 25 (1/2) <;> norm_num

def Sol (ν x : ℝ) : Prop := ∃ t, norm 41 t = 1 ∧ eval ν t = x

variable {x y : ℝ}

theorem Sol.one (ν : ℝ) : Sol ν 1 := ⟨const 1, by decide, by simp [eval,const]⟩

theorem Sol.pos (hν : ν^3 = 41) (hx : Sol ν x) : 0 < x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact positive hν ht

theorem Sol.mul (hν : ν^3 = 41) (hx : Sol ν x) (hy : Sol ν y) : Sol ν (x*y) := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  exact ⟨Descent.mul 41 s t, by rw [norm_mul,hs,ht,one_mul],
    eval_mul (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ)) s t⟩

theorem Sol.inv (hν : ν^3 = 41) (hx : Sol ν x) : Sol ν x⁻¹ := by
  obtain ⟨t,ht,rfl⟩ := hx
  refine ⟨adj 41 t, ?_, ?_⟩
  · have H := norm_mul 41 t (adj 41 t)
    rw [mul_adj, ht, one_mul] at H
    exact H.symm.trans (by decide)
  · apply mul_left_cancel₀ (positive hν ht).ne'
    rw [← eval_mul (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ)), mul_adj, ht,
        mul_inv_cancel₀ (positive hν ht).ne']
    simp [eval, const]

theorem Sol.div (hν : ν^3 = 41) (hx : Sol ν x) (hy : Sol ν y) : Sol ν (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hν (hy.inv hν)

theorem Sol.pow (hν : ν^3 = 41) (hx : Sol ν x) (j : ℕ) : Sol ν (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact Sol.one ν
  | succ k ih => rw [pow_succ]; exact ih.mul hν hx

theorem Sol.zpow (hν : ν^3 = 41) (hx : Sol ν x) (j : ℤ) : Sol ν (x^j) := by
  cases j with
  | ofNat k => simpa only [Int.ofNat_eq_coe, zpow_natCast] using hx.pow hν k
  | negSucc k =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    exact (hx.pow hν _).inv hν

theorem U_sol (ν : ℝ) : Sol ν (eval ν U) := ⟨U, certificate.2.2.1, rfl⟩

/-- Distinct positive solutions are separated by a factor exceeding 31.
Minimizing the integer part therefore minimizes the solution itself. -/
theorem least_solution (hν : ν^3 = 41) :
    ∃ V, Sol ν V ∧ 1 < V ∧ ∀ X, Sol ν X → 1 < X → V ≤ X := by
  classical
  let P (k : ℕ) := ∃ V, Sol ν V ∧ 1 < V ∧ ⌊V⌋₊ = k
  have H : ∃ k, P k := ⟨_, eval ν U, U_sol ν, U_large hν, rfl⟩
  obtain ⟨V,hV,hv,hk⟩ := Nat.find_spec H
  refine ⟨V,hV,hv,?_⟩
  intro X hX hx
  by_contra! h
  have h₁ : 1 < V/X := (one_lt_div (hX.pos hν)).mpr h
  have h₂ : 31 < V/X := by
    obtain ⟨t,ht,he⟩ := hV.div hν hX
    rw [← he] at h₁ ⊢
    exact gap hν ht h₁
  have hm : ⌊V⌋₊ ≤ ⌊X⌋₊ := hk.le.trans (Nat.find_min' H ⟨X,hX,hx,rfl⟩)
  have he : (⌊V⌋₊:ℝ) ≤ (⌊X⌋₊:ℝ) := by exact_mod_cast hm
  linarith [(lt_div_iff₀ (hX.pos hν)).mp h₂, Nat.floor_le (hX.pos hν).le, Nat.lt_floor_add_one V]

theorem generate (hν : ν^3 = 41) {V : ℝ} (hV : Sol ν V) (hv : 1 < V)
    (hmin : ∀ X, Sol ν X → 1 < X → V ≤ X) (hx : Sol ν x) : ∃ j : ℤ, x = V^j := by
  obtain ⟨j,hl,hu⟩ := exists_mem_Ico_zpow (hx.pos hν) hv
  refine ⟨j, hl.eq_or_lt.resolve_right (fun hs => ?_) |>.symm⟩
  have hp := zpow_pos (hV.pos hν) j
  have hh := hmin _ (hx.div hν (hV.zpow hν j)) ((one_lt_div hp).mpr hs)
  rw [zpow_add_one₀ (hV.pos hν).ne', mul_comm] at hu
  exact (not_le_of_gt hu) ((le_div_iff₀ hp).mp hh)

theorem no_proper_power (hν : ν^3 = 41) (hx : Sol ν x) (hh : 1 < x)
    {k : ℕ} (hk : k ≠ 0) (he : x^k = eval ν U) : k = 1 := by
  by_contra hn
  obtain ⟨p,hp,j,hj⟩ := Nat.exists_prime_and_dvd hn
  have hj' : j ≠ 0 := by intro h; rw [h,mul_zero] at hj; exact hk hj
  rw [hj, mul_comm, pow_mul] at he
  have hg := one_lt_pow₀ hh hj'
  obtain ⟨t,ht,ht'⟩ := hx.pow hν j
  rw [← ht'] at hg he
  exact no_prime_power hν ht hg hp he

/-- U is the least norm-one value greater than one in the power basis. -/
theorem fundamental (hν : ν^3 = 41) :
    1 < eval ν U ∧ ∀ X, Sol ν X → 1 < X → eval ν U ≤ X := by
  obtain ⟨V,hV,hv,hmin⟩ := least_solution hν
  obtain ⟨j,hj⟩ := generate hν hV hv hmin (U_sol ν)
  have hj' : 0 < j := by
    by_contra! h
    exact (U_large hν).not_ge (hj.trans_le (zpow_le_one_of_nonpos₀ hv.le h))
  have hk : V^j.toNat = eval ν U := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hj'.le,hj]
  have h := no_proper_power hν hV hv (by omega) hk
  rw [h, pow_one] at hk
  rw [← hk]
  exact ⟨hv,hmin⟩

theorem eval_inj (hν : ν^3 = 41) : Function.Injective (eval ν) := by
  intro s t h
  have hh : eval ν (plus s (scale (-1) t)) = 0 := by
    rw [eval_plus, eval_scale, h]
    simp
  have h0 := eval_kernel (by exact_mod_cast hν : ν^3 = ((41:ℤ):ℝ))
    (irrational_root hν) _ hh
  ext
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.a h0
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.b h0
  · simpa [plus,scale,const,← sub_eq_add_neg,sub_eq_zero] using congrArg Triple.c h0

theorem classification (hν : ν^3 = 41) (t : Triple) :
    norm 41 t = 1 ↔ ∃! j : ℤ, eval ν t = eval ν U ^ j := by
  constructor
  · intro ht
    obtain ⟨hv,hmin⟩ := fundamental hν
    obtain ⟨j,hj⟩ := generate hν (U_sol ν) hv hmin (show Sol ν (eval ν t) from ⟨t,ht,rfl⟩)
    exact ⟨j,hj,fun i hi => (zpow_right_strictMono₀ hv).injective (hi.symm.trans hj)⟩
  · rintro ⟨j,hj,_⟩
    obtain ⟨s,hs,he⟩ := (U_sol ν).zpow hν j
    rw [eval_inj hν (hj.trans he.symm)]
    exact hs

end Gauss.FortyOne
