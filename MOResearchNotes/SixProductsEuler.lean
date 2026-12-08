import Mathlib
import MOResearchNotes.SixProductsCounts

/-! Eisenstein norm congruences in the arithmetic calculation of the chamber mass. -/
namespace MOResearchNotes.SixProducts.Euler

/-- The norm of `a+bω`, where `ω²+ω+1=0`. -/
def norm {R : Type*} [CommRing R] (z : R × R) : R := z.1^2-z.1*z.2+z.2^2

/-- Residue classes of Eisenstein integers of the prescribed norm. -/
abbrev Roots (k : ℕ) (t : ZMod k) := {z : ZMod k × ZMod k // norm z = t}

/-- The paper's primitive-vector coefficient `ρₙ(k)`. -/
noncomputable def rho (n k : ℕ) := Nat.card (Roots k (-(n : ZMod k)))

private theorem map_norm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R × R) :
    f (norm z) = norm (f z.1, f z.2) := by simp [norm]

/-- The Chinese remainder bijection on pairs restricts to the norm fibers. -/
def rootsCRT (n a b : ℕ) (h : a.Coprime b) :
    Roots (a*b) (-(n : ZMod (a*b))) ≃ Roots a (-(n : ZMod a)) × Roots b (-(n : ZMod b)) := by
  let e := ZMod.chineseRemainder h
  let f := (RingHom.fst _ _).comp e.toRingHom
  let g := (RingHom.snd _ _).comp e.toRingHom
  refine {
    toFun := fun ⟨z,hz⟩ => (⟨(f z.1,f z.2), ?_⟩, ⟨(g z.1,g z.2), ?_⟩)
    invFun := fun (x,y) => ⟨(e.symm (x.1.1,y.1.1),e.symm (x.1.2,y.1.2)), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [← map_norm f, hz]; simp
  · rw [← map_norm g, hz]; simp
  · apply e.injective
    apply Prod.ext
    · change f (norm _) = f _
      rw [map_norm]
      simpa [f] using x.2
    · change g (norm _) = g _
      rw [map_norm]
      simpa [g] using y.2
  · rintro ⟨⟨x,y⟩,hxy⟩; apply Subtype.ext; simp [f,g]
  · rintro ⟨⟨⟨x,y⟩,hxy⟩,⟨⟨u,v⟩,huv⟩⟩; apply Prod.ext <;> apply Subtype.ext <;> simp [f,g]

/-- Multiplicativity of the actual norm-root counts. -/
theorem rho_mul (n a b : ℕ) (h : a.Coprime b) : rho n (a*b) = rho n a * rho n b := by
  simpa [rho, Nat.card_prod] using Nat.card_congr (rootsCRT n a b h)

@[simp] theorem rho_one (n : ℕ) : rho n 1 = 1 := by
  haveI : Unique (Roots 1 (-(n : ZMod 1))) := ⟨⟨⟨(0,0),Subsingleton.elim _ _⟩⟩,
    fun _ => Subsingleton.elim _ _⟩
  simp [rho]

/-- The coefficient of the formal Euler product at `k`. -/
theorem rho_factorization (n k : ℕ) (hk : k ≠ 0) :
    rho n k = k.factorization.prod (fun p e => rho n (p^e)) :=
  Nat.multiplicative_factorization (rho n) (rho_mul n) (rho_one n) hk

section PrimeField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev SqFibers (r : F → F) := Σ y : F, {x : F // x^2 = r y}

private theorem card_sq_fibers (hF : ringChar F ≠ 2) (r : F → F) :
    (Nat.card (SqFibers r) : ℤ) = ∑ y, (quadraticChar F (r y) + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  simpa only [Set.toFinset_card, Nat.card_eq_fintype_card] using quadraticChar_card_sqrts hF (r y)

/-- `u=y+x` determines every solution of `y²−x²=d` for nonzero `d`. -/
private def hyperbola (d : F) (hd : d ≠ 0) (h2 : (2 : F) ≠ 0) :
    SqFibers (fun y => y^2-d) ≃ Fˣ where
  toFun := fun ⟨y, x, hx⟩ => Units.mk0 (y+x) (by
    have he : (y+x)*(y-x)=d := by dsimp at hx; linear_combination -hx
    exact left_ne_zero_of_mul (he ▸ hd))
  invFun u := ⟨((u : F)+d/u)/2, ⟨((u : F)-d/u)/2, by field_simp; ring⟩⟩
  left_inv := by
    rintro ⟨y,x,hx⟩
    have he : (y+x)*(y-x)=d := by dsimp at hx; linear_combination -hx
    have hpos : y+x ≠ 0 := left_ne_zero_of_mul (he ▸ hd)
    have hdiv : d / (y+x) = y-x := (div_eq_iff hpos).mpr (by rw [← he]; ring)
    apply Sigma.subtype_ext <;> dsimp <;> rw [hdiv] <;> field_simp <;> ring
  right_inv := by intro u; apply Units.ext; dsimp; field_simp; ring

private theorem quadratic_sum_sub (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    ∑ y : F, quadraticChar F (y^2-d) = -1 := by
  have h := card_sq_fibers hF (fun y => y^2-d)
  rw [Nat.card_congr (hyperbola d hd (Ring.two_ne_zero hF))] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_units] at h
  have : 0 < Fintype.card F := Fintype.card_pos
  omega

private def completeSquare (p : ℕ) [Fact p.Prime] (t : ZMod p) (h2 : (2 : ZMod p) ≠ 0) :
    Roots p t ≃ SqFibers (fun y => 4*t-3*y^2) where
  toFun := fun ⟨⟨x,y⟩,h⟩ => ⟨y, ⟨2*x-y, by dsimp [norm] at h; linear_combination 4*h⟩⟩
  invFun := fun ⟨y,x,h⟩ => ⟨((x+y)/2,y), by unfold norm; dsimp; field_simp; dsimp at h; linear_combination h⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; simp; field_simp
  right_inv := by
    rintro ⟨y,x,h⟩
    apply Sigma.subtype_ext
    · rfl
    · dsimp; field_simp; ring

private theorem char_three_neg_one : quadraticChar (ZMod 3) (-1) = -1 := by
  rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]
  decide

private theorem char_three_nat (p : ℕ) : quadraticChar (ZMod 3) p = chi3 p := by
  rw [← ZMod.natCast_mod p 3]
  have hp : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases hp with h|h|h <;> simp [h,chi3]
  change quadraticChar (ZMod 3) (-1) = -1
  exact char_three_neg_one

private theorem char_neg_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    quadraticChar (ZMod p) (-3) = chi3 p := by
  have h := quadraticChar_card_card (F := ZMod 3) (F' := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by rwa [ZMod.ringChar_zmod_n])
    (by simpa only [ZMod.ringChar_zmod_n] using hp3)
  simpa only [ZMod.card, char_three_nat, char_three_neg_one, Int.cast_neg, Int.cast_one,
    neg_one_mul, Nat.cast_ofNat] using h.symm

private theorem quadratic_sum (hF : ringChar F ≠ 2) (d : F) :
    ∑ y : F, quadraticChar F (y^2-d) = if d=0 then (Fintype.card F : ℤ)-1 else -1 := by
  split_ifs with h
  · subst d
    have H (y : F) : quadraticChar F (y^2-0) = if y=0 then 0 else 1 := by
      by_cases hy : y=0
      · simp [hy]
      · rw [sub_zero, if_neg hy, quadraticChar_sq_one' hy]
    simp_rw [H]
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · exact quadratic_sum_sub hF d h

/-- The complete unramified odd-prime count, allowing a zero target. -/
theorem card_roots_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (t : ZMod p) :
    (Nat.card (Roots p t) : ℤ) = p + chi3 p * (if t=0 then (p : ℤ)-1 else -1) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2 := Ring.two_ne_zero hF
  have h3 : (3 : ZMod p) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three]; exact hp3
  let d := 4*t/3
  have h4 : (4 : ZMod p) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; norm_num
  have hd : d = 0 ↔ t = 0 := by simp [d,div_eq_zero_iff,h3,h4]
  have hf (y : ZMod p) : 4*t-3*y^2 = (-3)*(y^2-d) := by dsimp [d]; field_simp; ring
  rw [Nat.card_congr (completeSquare p t h2), card_sq_fibers hF,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card]
  simp_rw [hf,map_mul]
  rw [← Finset.mul_sum, quadratic_sum hF d, ZMod.card, char_neg_three hp2 hp3, if_congr hd rfl rfl]
  ring

/-- The factor at 3 begins with the degeneracy `N(x,y)=(x+y)² mod 3`. -/
theorem card_roots_three (t : ZMod 3) :
    Nat.card (Roots 3 t) = if t=0 then 3 else if t=1 then 6 else 0 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases t <;> decide

/-- The first coefficient in each unramified local Euler factor. -/
theorem rho_prime {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) (n : ℕ) :
    (rho n p : ℤ) = p + chi3 p * (if p ∣ n then (p : ℤ)-1 else -1) := by
  by_cases hp : p=2
  · subst p
    have H (t : ZMod 2) : Nat.card (Roots 2 t) = if t=0 then 1 else 3 := by
      rw [Nat.card_eq_fintype_card]; fin_cases t <;> decide
    rw [rho,H]
    simp only [neg_eq_zero,ZMod.natCast_eq_zero_iff]
    split_ifs <;> decide
  · simpa only [rho,neg_eq_zero,ZMod.natCast_eq_zero_iff] using card_roots_prime hp hp3 (-(n : ZMod p))

end PrimeField

section Lifting

variable (k p : ℕ) [NeZero k] [NeZero p]

private def digits : ZMod k × ZMod p ≃ ZMod (k*p) where
  toFun := fun (x,u) => ((x.val+k*u.val : ℕ) : ZMod (k*p))
  invFun z := (z.val,z.val/k)
  left_inv := by
    rintro ⟨x,u⟩
    have hb : x.val+k*u.val < k*p := calc
      _ < k * (u.val+1) := by rw [Nat.mul_succ]; have := ZMod.val_lt x; omega
      _ ≤ k*p := Nat.mul_le_mul_left _ (ZMod.val_lt u)
    simp only [ZMod.val_natCast_of_lt hb]
    apply Prod.ext
    · simp [Nat.cast_add,Nat.cast_mul]
    · rw [Nat.add_mul_div_left _ _ (NeZero.pos k),Nat.div_eq_of_lt (ZMod.val_lt x),zero_add]
      simp
  right_inv := by
    intro z
    have hb : z.val/k < p := (Nat.div_lt_iff_lt_mul (NeZero.pos k)).2 (by simpa [mul_comm] using ZMod.val_lt z)
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hb, Nat.mod_add_div]
    simp

private def digitPairs : (ZMod k × ZMod k) × (ZMod p × ZMod p) ≃ ZMod (k*p) × ZMod (k*p) :=
  (Equiv.prodProdProdComm ..).trans ((digits k p).prodCongr (digits k p))

private def integralNorm (a b : ℤ) := a^2-a*b+b^2

private theorem root_iff_dvd {m : ℕ} (a b : ℤ) (n : ℕ) :
    norm ((a : ZMod m), (b : ZMod m)) = -(n : ZMod m) ↔ (m : ℤ) ∣ integralNorm a b+n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [integralNorm,norm]
  exact eq_neg_iff_add_eq_zero

def derivA (x : ZMod k × ZMod k) : ZMod p := 2*x.1.val-x.2.val
def derivB (x : ZMod k × ZMod k) : ZMod p := 2*x.2.val-x.1.val
def carry (x : ZMod k × ZMod k) (n : ℕ) : ZMod p :=
  ((integralNorm x.1.val x.2.val+n)/(k : ℤ) : ℤ)

/-- The two new base-`p` digits solve one affine linear equation. -/
private theorem lift_iff (hpk : p ∣ k) (n : ℕ) (x : ZMod k × ZMod k) (u : ZMod p × ZMod p) :
    norm (digitPairs k p (x,u)) = -(n : ZMod (k*p)) ↔
    norm x = -(n : ZMod k) ∧
      carry k p x n + derivA k p x*u.1 + derivB k p x*u.2 = 0 := by
  let a : ℤ := x.1.val
  let b : ℤ := x.2.val
  let i : ℤ := u.1.val
  let j : ℤ := u.2.val
  let A := integralNorm a b+n
  let B := (2*a-b)*i+(2*b-a)*j+(k : ℤ)*integralNorm i j
  have expansion : integralNorm (a+k*i) (b+k*j)+n = A+k*B := by dsimp [A,B,integralNorm]; ring
  have left : norm (digitPairs k p (x,u)) = -(n : ZMod (k*p)) ↔ ((k*p : ℕ) : ℤ) ∣ A+k*B := by
    rw [← expansion, ← root_iff_dvd]
    dsimp [digitPairs,digits,a,b,i,j]
    push_cast
    rfl
  have base : norm x = -(n : ZMod k) ↔ (k : ℤ) ∣ A := by
    rw [← root_iff_dvd (m := k) a b n]
    simp [a,b]
  have high : carry k p x n + derivA k p x*u.1 + derivB k p x*u.2 = 0 ↔
      (p : ℤ) ∣ A/k+B := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hkp : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hpk
    simp [carry,derivA,derivB,A,B,a,b,i,j,hkp,add_assoc]
  rw [left,base,high, Nat.cast_mul]
  have hk : (k : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne k
  constructor
  · intro h
    have hA : (k : ℤ) ∣ A := (dvd_add_left (dvd_mul_right _ _)).mp (dvd_trans (dvd_mul_right _ _) h)
    refine ⟨hA,?_⟩
    rwa [← Int.mul_ediv_cancel' hA, ← mul_add, mul_dvd_mul_iff_left hk] at h
  · rintro ⟨hA,h⟩
    calc (k : ℤ)*p ∣ k*(A/k+B) := mul_dvd_mul_left _ h
      _ = A+k*B := by rw [mul_add,Int.mul_ediv_cancel' hA]

private abbrev Line (c a b : ZMod p) := {u : ZMod p × ZMod p // c + a*u.1 + b*u.2 = 0}

private def lineDigits (hpk : p ∣ k) (n : ℕ) :
    (Σ x : Roots k (-(n : ZMod k)), Line p (carry k p x n) (derivA k p x) (derivB k p x)) ≃
    Roots (k*p) (-(n : ZMod (k*p))) where
  toFun := fun ⟨x,u⟩ => ⟨digitPairs k p (x,u), (lift_iff k p hpk n x u).2 ⟨x.2,u.2⟩⟩
  invFun z := by
    let r := (digitPairs k p).symm z
    have H := (lift_iff k p hpk n r.1 r.2).1 (by simpa [r] using z.2)
    exact ⟨⟨r.1,H.1⟩,⟨r.2,H.2⟩⟩
  left_inv := by rintro ⟨x,u⟩; apply Sigma.subtype_ext <;> simp
  right_inv := by intro z; apply Subtype.ext; simp

private theorem lineCard [Fact p.Prime] (c a b : ZMod p) :
    Nat.card (Line p c a b) = if a ≠ 0 ∨ b ≠ 0 then p else if c=0 then p^2 else 0 := by
  by_cases ha : a ≠ 0
  · rw [if_pos (Or.inl ha)]
    let e : Line p c a b ≃ ZMod p := {
      toFun := fun u => u.1.2
      invFun := fun y => ⟨((-(c+b*y))/a,y), by dsimp; field_simp; ring⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; apply Prod.ext
        · dsimp at h ⊢; field_simp; linear_combination -h
        · rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card, ZMod.card]
  · have ha' := not_not.mp ha
    subst a
    by_cases hb : b ≠ 0
    · rw [if_pos (Or.inr hb)]
      let e : Line p c 0 b ≃ ZMod p := {
        toFun := fun u => u.1.1
        invFun := fun x => ⟨(x,(-c)/b), by dsimp; field_simp; ring⟩
        left_inv := by
          rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; apply Prod.ext
          · rfl
          · dsimp at h ⊢; field_simp; linear_combination -h
        right_inv := fun _ => rfl }
      rw [Nat.card_congr e,Nat.card_eq_fintype_card, ZMod.card]
    · have hb' := not_not.mp hb
      subst b
      by_cases hc : c=0
      · subst c
        let e : Line p 0 0 0 ≃ ZMod p × ZMod p := {
          toFun := Subtype.val, invFun := fun u => ⟨u,by simp⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]; simp [pow_two]
      · haveI : IsEmpty (Line p c 0 0) := ⟨fun u => hc (by simpa using u.2)⟩
        simp [hc]

/-- The higher-prime-power recursion, valid for every target including singular
roots. A smooth residue has `p` lifts. A singular residue has either `p²` or
zero, according as its integral representative already solves the next level. -/
theorem rho_lift (hpk : p ∣ k) [Fact p.Prime] (n : ℕ) :
    rho n (k*p) = ∑ x : Roots k (-(n : ZMod k)),
      if derivA k p x ≠ 0 ∨ derivB k p x ≠ 0 then p else if carry k p x n = 0 then p^2 else 0 := by
  classical
  rw [rho,Nat.card_congr (lineDigits k p hpk n).symm,Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Nat.card_eq_fintype_card, lineCard]

omit [NeZero p] in
private theorem smooth_unit [Fact p.Prime] (hpk : p ∣ k) {n : ℕ} (hn : ¬ p ∣ n)
    (x : Roots k (-(n : ZMod k))) : derivA k p x ≠ 0 ∨ derivB k p x ≠ 0 := by
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  let a : ZMod p := x.1.1.val
  let b : ZMod p := x.1.2.val
  change 2*a-b=0 at ha
  change 2*b-a=0 at hb
  have hnorm : a^2-a*b+b^2 = -(n : ZMod p) := by
    let f := ZMod.castHom hpk (ZMod p)
    have hx := congrArg f x.2
    rw [map_norm,map_neg,map_natCast] at hx
    have H (z : ZMod k) : f z = (z.val : ZMod p) := by nth_rw 1 [← ZMod.natCast_zmod_val z]; rw [map_natCast]
    simpa only [norm,H] using hx
  have hzero : (n : ZMod p) = 0 := by
    by_cases h2 : (2 : ZMod p) = 0
    · simp [h2] at ha hb
      simpa [ha,hb] using hnorm.symm
    · apply (mul_left_cancel₀ h2 : ∀ {u v : ZMod p}, 2*u=2*v → u=v)
      linear_combination 2*hnorm-a*ha-b*hb
  exact hn ((ZMod.natCast_eq_zero_iff n p).1 hzero)

/-- At every prime, all roots of a unit target have exactly `p` lifts. -/
theorem rho_lift_unit [Fact p.Prime] {n : ℕ} (hpk : p ∣ k) (hn : ¬p ∣ n) :
    rho n (k*p) = rho n k * p := by
  rw [rho_lift k p hpk]
  simp [smooth_unit k p hpk hn,rho,Nat.card_eq_fintype_card]

end Lifting

/-- The good local factors at every prime and every positive exponent. -/
theorem rho_pow_unit {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬p ∣ n) (j : ℕ) :
    rho n (p^(j+1)) = rho n p * p^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ p (j+1),rho_lift_unit _ p (dvd_pow_self _ (by omega)) hn,ih,pow_succ p j,mul_assoc]

section Ramified

variable (k : ℕ) [NeZero k]

/-- Write `r=x+y` with low digit mod 3 and write `y` with low digit mod k. -/
private def ramDigits : ((ZMod 3 × ZMod k) × (ZMod k × ZMod 3)) ≃ ZMod (3*k) × ZMod (3*k) :=
  ((digits 3 k).prodCongr ((digits k 3).trans (ZMod.ringEquivCongr (mul_comm k 3)).toEquiv)).trans
    { toFun := fun (r,y) => (r-y,y), invFun := fun (x,y) => (x+y,y),
      left_inv := by rintro ⟨r,y⟩; simp, right_inv := by rintro ⟨x,y⟩; simp }

private theorem ramDigits_iff (n : ℕ) (c : ZMod 3) (u v : ZMod k) (t : ZMod 3) :
    norm (ramDigits k ((c,u),(v,t))) = -(↑(3*n) : ZMod (3*k)) ↔
    c=0 ∧ norm (v-u,u) = -(n : ZMod k) := by
  let r : ℤ := c.val+3*(u.val : ℤ)
  let y : ℤ := v.val+k*(t.val : ℤ)
  have he : norm (ramDigits k ((c,u),(v,t))) = -(↑(3*n) : ZMod (3*k)) ↔
     ((3*k : ℕ) : ℤ) ∣ integralNorm (r-y) y + ↑(3*n) := by
    rw [← root_iff_dvd]
    dsimp [ramDigits,digits,r,y]
    push_cast
    simp only [map_add,map_mul,map_natCast]
  have mod3 (h : ((3*k : ℕ) : ℤ) ∣ integralNorm (r-y) y + ↑(3*n)) : c=0 := by
    have H : ((3 : ℕ) : ℤ) ∣ integralNorm (r-y) y + ↑(3*n) := dvd_trans (by exact_mod_cast dvd_mul_right 3 k) h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3] at H
    push_cast [integralNorm, r, y] at H
    have h3 : (3 : ZMod 3)=0 := rfl
    rw [h3] at H
    simp only [ZMod.natCast_zmod_val,zero_mul,add_zero] at H
    have hp (Y : ZMod 3) : (c-Y)^2-(c-Y)*Y+Y^2 = c^2 := by linear_combination (Y^2-c*Y)*h3
    rw [hp] at H
    have hh : c^2=0 := H
    exact sq_eq_zero_iff.mp hh
  rw [he]
  by_cases hc : c=0
  · subst c
    have hr : r = 3*u.val := by simp [r]
    have Y : (y : ZMod k) = v := by simp [y]
    have H : integralNorm (r-y) y + ↑(3*n) = 3*(integralNorm (y-u.val) u.val+n) := by
      rw [hr]; push_cast; dsimp [integralNorm]; ring
    rw [H,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    rw [mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)]
    simp only [true_and]
    rw [← root_iff_dvd]
    simp [Y]
  · exact ⟨fun h => False.elim (hc (mod3 h)), fun h => False.elim (hc h.1)⟩

/-- Multiplication by the Eisenstein prime above 3 cuts the norm by three.
Each root downstairs gives three roots upstairs, including singular targets. -/
theorem rho_three_mul (n : ℕ) : rho (3*n) (3*k) = 3*rho n k := by
  let E := ramDigits k
  let S := Roots k (-(n : ZMod k))
  let e : S × ZMod 3 ≃ Roots (3*k) (-(↑(3*n) : ZMod (3*k))) := {
    toFun := fun (z,t) => ⟨E ((0,z.1.2),(z.1.1+z.1.2,t)),
      (ramDigits_iff k n ..).2 ⟨rfl,by simpa using z.2⟩⟩
    invFun := fun z => by
      let a := E.symm z
      have H := (ramDigits_iff k n a.1.1 a.1.2 a.2.1 a.2.2).1 (by change norm (E (E.symm z.1)) = _; rw [E.apply_symm_apply]; exact z.2)
      exact (⟨(a.2.1-a.1.2,a.1.2),H.2⟩,a.2.2)
    left_inv := by rintro ⟨⟨⟨x,y⟩,hz⟩,t⟩; simp
    right_inv := by
      intro z
      let a := E.symm z
      have H := (ramDigits_iff k n a.1.1 a.1.2 a.2.1 a.2.2).1 (by change norm (E (E.symm z.1)) = _; rw [E.apply_symm_apply]; exact z.2)
      apply Subtype.ext
      change E ((0,a.1.2),((a.2.1-a.1.2)+a.1.2,a.2.2)) = z.1
      rw [← H.1,sub_add_cancel]; exact E.apply_symm_apply _ }
  rw [rho,Nat.card_congr e.symm,Nat.card_prod]
  simp [S,rho,mul_comm,Nat.card_eq_fintype_card,ZMod.card]

end Ramified
section Unramified

private def primitive (p : ℕ) {k : ℕ} (x : ZMod k × ZMod k) : Prop :=
  (x.1.val : ZMod p) ≠ 0 ∨ (x.2.val : ZMod p) ≠ 0

private abbrev PrimitiveRoots (p k n : ℕ) := {x : Roots k (-(n : ZMod k)) // primitive p x.1}
private abbrev SingularRoots (p k n : ℕ) := {x : Roots k (-(n : ZMod k)) // ¬primitive p x.1}

private theorem primitive_lift (k p : ℕ) [NeZero k] [NeZero p] (hpk : p ∣ k)
    (x : ZMod k × ZMod k) (u : ZMod p × ZMod p) :
    primitive p (digitPairs k p (x,u)) ↔ primitive p x := by
  let f := ZMod.castHom (dvd_trans hpk (dvd_mul_right k p)) (ZMod p)
  have H (z : ZMod (k*p)) : (z.val : ZMod p) = f z := by
    nth_rw 2 [← ZMod.natCast_zmod_val z]; rw [map_natCast]
  have hk : (k : ZMod p)=0 := (ZMod.natCast_eq_zero_iff k p).2 hpk
  unfold primitive
  simp only [H]
  dsimp [digitPairs,digits]
  rw [map_natCast,map_natCast]; simp [hk]

private theorem primitive_smooth {p k : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    (x : ZMod k × ZMod k) (h : primitive p x) : derivA k p x ≠ 0 ∨ derivB k p x ≠ 0 := by
  by_contra! hz
  obtain ⟨ha,hb⟩ := hz
  dsimp [derivA,derivB] at ha hb
  have h3 : (3 : ZMod p) ≠ 0 := by
    change (↑(3 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three]; exact hp3
  have hA : (x.1.val : ZMod p)=0 := (mul_eq_zero.mp (show 3*(x.1.val : ZMod p)=0 by linear_combination 2*ha+hb)).resolve_left h3
  have hB : (x.2.val : ZMod p)=0 := (mul_eq_zero.mp (show 3*(x.2.val : ZMod p)=0 by linear_combination ha+2*hb)).resolve_left h3
  rcases h with ha|hb <;> contradiction

private theorem primitive_lifts (k p : ℕ) [NeZero k] [Fact p.Prime] (hp3 : p ≠ 3) (hpk : p ∣ k) (n : ℕ) :
    Nat.card (PrimitiveRoots p (k*p) n) = Nat.card (PrimitiveRoots p k n)*p := by
  classical
  let e := lineDigits k p hpk n
  let e' : (Σ x : PrimitiveRoots p k n, Line p (carry k p x.1 n) (derivA k p x.1) (derivB k p x.1)) ≃
      PrimitiveRoots p (k*p) n := {
    toFun := fun ⟨x,u⟩ => ⟨e ⟨x.1,u⟩, (primitive_lift k p hpk x.1 u).2 x.2⟩
    invFun := fun z => by
      let a := e.symm z.1
      have H : primitive p (digitPairs k p (a.1.1,a.2.1)) := by
        change primitive p (e (e.symm z.1)).1; rw [e.apply_symm_apply]; exact z.2
      exact ⟨⟨a.1,(primitive_lift k p hpk _ _).1 H⟩,a.2⟩
    left_inv := by
      rintro ⟨⟨x,hx⟩,u⟩
      apply Sigma.subtype_ext
      · simp
      · exact congrArg (fun w => w.2.1) (e.symm_apply_apply ⟨x,u⟩)
    right_inv := by intro z; apply Subtype.ext; exact e.apply_symm_apply _ }
  rw [Nat.card_congr e'.symm,Nat.card_eq_fintype_card,Fintype.card_sigma]
  trans ∑ _x : PrimitiveRoots p k n, p
  · apply Finset.sum_congr rfl
    intro x _; rw [← Nat.card_eq_fintype_card,lineCard,if_pos (primitive_smooth hp3 _ x.2)]
  · simp [Nat.card_eq_fintype_card]

private theorem root_split (p k n : ℕ) [NeZero k] :
    rho n k = Nat.card (PrimitiveRoots p k n) + Nat.card (SingularRoots p k n) := by
  classical
  simpa only [rho,Nat.card_sum] using Nat.card_congr (Equiv.sumCompl (fun x : Roots k (-(n : ZMod k)) => primitive p x.1)).symm

private theorem prime_primitive_card {p : ℕ} [Fact p.Prime] (hp3 : p≠3) (n : ℕ) :
    (Nat.card (PrimitiveRoots p p (p*n)) : ℤ) = ((p : ℤ)-1)*(1+chi3 p) := by
  have zeroPair (x : SingularRoots p p (p*n)) : x.1.1 = (0,0) := by
    have H := x.2
    simp only [primitive,ZMod.natCast_zmod_val,not_or,not_not] at H
    exact Prod.ext H.1 H.2
  haveI : Unique (SingularRoots p p (p*n)) := {
    default := ⟨⟨(0,0),by simp [norm]⟩,by simp [primitive]⟩
    uniq := fun x => by apply Subtype.ext; apply Subtype.ext; exact zeroPair x }
  have H := root_split p p (p*n)
  have hs : Nat.card (SingularRoots p p (p*n))=1 := Nat.card_unique
  rw [hs] at H
  have hp := rho_prime hp3 (p*n)
  rw [if_pos (dvd_mul_right p n),H,Nat.cast_add,Nat.cast_one] at hp
  linear_combination hp

private theorem prime_primitive_power {p : ℕ} [Fact p.Prime] (hp3 : p≠3) (n j : ℕ) :
    (Nat.card (PrimitiveRoots p (p^(j+1)) (p*n)) : ℤ) = p^j * ((p : ℤ)-1)*(1+chi3 p) := by
  induction j with
  | zero => simpa using prime_primitive_card hp3 n
  | succ j ih =>
    rw [pow_succ p (j+1),primitive_lifts _ p hp3 (dvd_pow_self _ (by omega)),Nat.cast_mul,ih,pow_succ]
    ring

private theorem digit_low {k p : ℕ} [NeZero k] [NeZero p] (x : ZMod k) (t : ZMod p) :
    (((digits k p (x,t)).val : ℕ) : ZMod k) = x := by
  let f := ZMod.castHom (dvd_mul_right k p) (ZMod k)
  have H (z : ZMod (k*p)) : (z.val : ZMod k)=f z := by
    nth_rw 2 [← ZMod.natCast_zmod_val z]; rw [map_natCast]
  rw [H]
  dsimp [digits]; rw [map_natCast]; simp

private theorem low_zero {p j : ℕ} [NeZero j] [NeZero p] (z : ZMod p × ZMod p)
    (w : ZMod j × ZMod j) : ¬primitive p (digitPairs p j (z,w)) ↔ z=(0,0) := by
  change (¬((((digits p j (z.1,w.1)).val : ℕ) : ZMod p) ≠ 0 ∨
    (((digits p j (z.2,w.2)).val : ℕ) : ZMod p) ≠ 0)) ↔ _
  rw [digit_low,digit_low]; simp [Prod.ext_iff]

private theorem scaled_root (p k : ℕ) [NeZero p] [NeZero k] (n : ℕ) (w : ZMod (k*p) × ZMod (k*p)) :
    norm (digitPairs p (k*p) ((0,0),w)) = -(n : ZMod (p*(k*p))) ↔
    ((p*(k*p) : ℕ) : ℤ) ∣ (p : ℤ)^2 * integralNorm w.1.val w.2.val + n := by
  have H : integralNorm ((p : ℤ)*w.1.val) (p*w.2.val) = (p : ℤ)^2*integralNorm w.1.val w.2.val := by
    dsimp [integralNorm]; ring
  rw [← H, ← root_iff_dvd]
  simp [digitPairs,digits]

private theorem scaled_square {p k : ℕ} [NeZero k] [NeZero p] (n : ℕ)
    (x : ZMod k × ZMod k) (t : ZMod p × ZMod p) :
    norm (digitPairs p (k*p) ((0,0),digitPairs k p (x,t))) = -(↑(p^2*n) : ZMod (p*(k*p))) ↔
    norm x = -(n : ZMod k) := by
  let w := digitPairs k p (x,t)
  have hk : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [scaled_root]
  push_cast
  have H : (p : ℤ)*(k*p) = p^2*k := by ring
  rw [H,←mul_add,mul_dvd_mul_iff_left (pow_ne_zero _ hk),← root_iff_dvd]
  simp only [Int.cast_natCast]
  change norm (((w.1.val : ℕ) : ZMod k),((w.2.val : ℕ) : ZMod k)) = _ ↔ _
  change norm ((((digits k p (x.1,t.1)).val : ℕ) : ZMod k),(((digits k p (x.2,t.2)).val : ℕ) : ZMod k)) = _ ↔ _
  rw [digit_low,digit_low]

set_option maxHeartbeats 800000 in
private def singularSquare (p k : ℕ) [NeZero k] [NeZero p] (n : ℕ) :
    Roots k (-(n : ZMod k)) × (ZMod p × ZMod p) ≃ SingularRoots p (p*(k*p)) (p^2*n) := by
  let e := digitPairs p (k*p)
  let f := digitPairs k p
  refine {
    toFun := fun (x,t) => ⟨⟨e ((0,0),f (x.1,t)),(scaled_square (p := p) (k := k) n x.1 t).2 x.2⟩,(low_zero ((0,0) : ZMod p × ZMod p) (f (x.1,t))).2 rfl⟩
    invFun := fun z => ?_
    left_inv := ?_, right_inv := ?_ }
  · let a := e.symm z.1.1
    let b := f.symm a.2
    have H : e (a.1,a.2) = z.1.1 := e.apply_symm_apply _
    have h0 := (low_zero a.1 a.2).1 (by rw [show digitPairs p (k*p) (a.1,a.2) = z.1.1 from H]; exact z.2)
    refine (⟨b.1,(scaled_square n b.1 b.2).1 ?_⟩,b.2)
    change norm (e ((0,0),f (f.symm a.2))) = _
    rw [f.apply_symm_apply,←h0,H]; exact z.1.2
  · rintro ⟨⟨x,hx⟩,t⟩; simp
  · intro z
    let a := e.symm z.1.1
    let b := f.symm a.2
    have H : e (a.1,a.2) = z.1.1 := e.apply_symm_apply _
    have h0 := (low_zero a.1 a.2).1 (by rw [show digitPairs p (k*p) (a.1,a.2) = z.1.1 from H]; exact z.2)
    apply Subtype.ext; apply Subtype.ext
    change e ((0,0),f (f.symm a.2)) = z.1.1
    rw [f.apply_symm_apply,←h0,H]

private theorem singular_once {p k n : ℕ} [NeZero k] [NeZero p] (hn : ¬p ∣ n) :
    IsEmpty (SingularRoots p (p*(k*p)) (p*n)) := by
  constructor
  intro z
  let e := digitPairs p (k*p)
  let a := e.symm z.1.1
  have H : e (a.1,a.2) = z.1.1 := e.apply_symm_apply _
  have h0 := (low_zero a.1 a.2).1 (by rw [show digitPairs p (k*p) (a.1,a.2) = z.1.1 from H]; exact z.2)
  have hs := (scaled_root p k (p*n) a.2).1 (by rw [show digitPairs p (k*p) ((0,0),a.2) = z.1.1 by rwa [←h0]]; exact z.1.2)
  push_cast at hs
  have hsq : (p : ℤ)^2 ∣ p * (k*p : ℤ) := ⟨k,by ring⟩
  have hd := (dvd_add_right (dvd_mul_right _ _)).mp (dvd_trans hsq hs)
  rw [pow_two,mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne p : (p : ℤ) ≠ 0)] at hd
  exact hn (by exact_mod_cast hd)

/-- The higher coefficients when `p²` divides the target. -/
theorem rho_bad_square {p : ℕ} [Fact p.Prime] (hp3 : p≠3) (n j : ℕ) :
    (rho (p^2*n) (p^(j+2)) : ℤ) = (p : ℤ)^(j+1)*(p-1)*(1+chi3 p)+(p : ℤ)^2*rho n (p^j) := by
  have H := root_split p (p^(j+2)) (p^2*n)
  have P := prime_primitive_power hp3 (p*n) (j+1)
  rw [← mul_assoc,← pow_two] at P
  have he : p^(j+2) = p*(p^j*p) := by ring
  have S : Nat.card (SingularRoots p (p^(j+2)) (p^2*n))=rho n (p^j)*p^2 := by
    rw [he,Nat.card_congr (singularSquare p (p^j) n).symm,Nat.card_prod,Nat.card_prod]
    simp [Nat.card_eq_fintype_card,ZMod.card,rho,pow_two]
  rw [H,Nat.cast_add,S,Nat.cast_mul,Nat.cast_pow,P]; ring

/-- The singular fiber disappears when the target has valuation one. -/
theorem rho_bad_once {p : ℕ} [Fact p.Prime] (hp3 : p≠3) {n : ℕ} (hn : ¬p∣n) (j : ℕ) :
    (rho (p*n) (p^(j+2)) : ℤ) = (p : ℤ)^(j+1)*(p-1)*(1+chi3 p) := by
  have H := root_split p (p^(j+2)) (p*n)
  have he : p^(j+2) = p*(p^j*p) := by ring
  have S : Nat.card (SingularRoots p (p^(j+2)) (p*n))=0 := by
    rw [he]; letI := singular_once (k := p^j) hn; exact Nat.card_of_isEmpty
  rw [H,S,add_zero]; exact prime_primitive_power hp3 n (j+1)

end Unramified
end MOResearchNotes.SixProducts.Euler
