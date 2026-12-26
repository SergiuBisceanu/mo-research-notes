import Gauss.LatticeWeight

/-!
Prime divisibility in the coordinates m + r√(-3). At a represented
prime p the two slope conditions over the residue field give the two
multiplication images. Their intersection is p times the lattice.
At an inert prime the quadratic form has only the trivial zero modulo p.
-/

namespace Gauss.Cubic

abbrev Pair := ℤ × ℤ

def times (x y : Pair) : Pair :=
  (x.1*y.1 - 3*x.2*y.2, x.2*y.1 + x.1*y.2)

def sqN (x : Pair) : ℤ := x.1^2 + 3*x.2^2

def bar (x : Pair) : Pair := (x.1,-x.2)

theorem sqN_times (x y : Pair) : sqN (times x y) = sqN x * sqN y := by
  simp only [sqN,times]
  ring

@[simp] theorem sqN_bar (x : Pair) : sqN (bar x) = sqN x := by simp [sqN,bar]

@[simp] theorem bar_bar (x : Pair) : bar (bar x) = x := by simp [bar]

theorem times_comm (x y : Pair) : times x y = times y x := by
  ext <;> simp only [times] <;> ring

theorem times_assoc (x y z : Pair) : times (times x y) z = times x (times y z) := by
  ext <;> simp only [times] <;> ring

theorem times_bar (x : Pair) : times x (bar x) = (sqN x,0) := by
  ext <;> simp only [times,bar,sqN] <;> ring

@[simp] theorem times_scalar (m : ℤ) (y : Pair) : times (m,0) y = (m*y.1,m*y.2) := by
  simp [times]

theorem times_inj {x : Pair} (h : sqN x ≠ 0) : Function.Injective (times x) := by
  intro y z he
  have H := congrArg (times (bar x)) he
  rw [← times_assoc,← times_assoc,times_comm (bar x) x,times_bar,times_scalar,times_scalar] at H
  exact Prod.ext (mul_left_cancel₀ h (Prod.mk.inj H).1) (mul_left_cancel₀ h (Prod.mk.inj H).2)

theorem range_scalar (m : ℤ) (y : Pair) :
    y ∈ Set.range (times (m,0)) ↔ m ∣ y.1 ∧ m ∣ y.2 := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b), by rw [times_scalar]; exact Prod.ext ha.symm hb.symm⟩

private theorem range_bar {a : Pair} (ha : sqN a ≠ 0) (y : Pair) :
    y ∈ Set.range (times a) ↔ sqN a ∣ (times (bar a) y).1 ∧ sqN a ∣ (times (bar a) y).2 := by
  rw [← range_scalar]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, by rw [← times_assoc,times_comm (bar a) a,times_bar]⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,times_inj (x := bar a) (by rwa [sqN_bar]) ?_⟩
    rwa [← times_assoc,times_comm (bar a) a,times_bar]

variable {p : ℕ}

private theorem mod_norm (p : ℕ) (x : Pair) :
    (p:ℤ) ∣ sqN x ↔ (x.1:ZMod p)^2 + 3*(x.2:ZMod p)^2 = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sqN]

private theorem mod_pair (p : ℕ) (y : Pair) :
    y ∈ Set.range (times ((p:ℤ),0)) ↔ (y.1:ZMod p) = 0 ∧ (y.2:ZMod p) = 0 := by
  rw [range_scalar, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem prime_two (h3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp h

private theorem prime_three (h3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  have h : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) h3
  simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 3 p).mp h

private theorem second_ne (hp : p.Prime) {a : Pair} (ha : sqN a = p) :
    (a.2:ZMod p) ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hb
  have ht := (mod_norm p a).mp (ha ▸ dvd_refl _)
  have hc : (a.1:ZMod p) = 0 := by simpa [hb] using ht
  obtain ⟨x,rfl⟩ := (mod_pair p a).mpr ⟨hc,hb⟩
  rw [sqN_times,show sqN ((p:ℤ),0) = (p:ℤ)^2 by simp [sqN]] at ha
  have h : (p:ℤ) ∣ 1 := by
    refine ⟨sqN x, ?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
    linear_combination -ha
  exact hp.not_dvd_one (by exact_mod_cast h)

private theorem slope_iff (hp : p.Prime) {a : Pair} (ha : sqN a = p) (y : Pair) :
    y ∈ Set.range (times a) ↔ (a.1:ZMod p)*y.2 = (a.2:ZMod p)*y.1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have ht := (mod_norm p a).mp (ha ▸ dvd_refl _)
  rw [range_bar (by rw [ha]; exact_mod_cast hp.ne_zero),ha,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [times,bar]
  push_cast
  constructor
  · rintro ⟨_,H⟩
    linear_combination H
  · intro H
    constructor
    · apply mul_left_cancel₀ (second_ne hp ha)
      linear_combination (y.2:ZMod p)*ht - (a.1:ZMod p)*H
    · linear_combination H

/-- At a represented prime the vanishing locus is the union of two
images, given by a factor and its conjugate. -/
theorem split_dvd (hp : p.Prime) {a : Pair} (ha : sqN a = p) (y : Pair) :
    (p:ℤ) ∣ sqN y ↔
      y ∈ Set.range (times a) ∨ y ∈ Set.range (times (bar a)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hb : sqN (bar a) = p := (sqN_bar a).trans ha
  constructor
  · intro hy
    have H := (mod_norm p y).mp hy
    have A := (mod_norm p a).mp (ha ▸ dvd_refl _)
    rw [slope_iff hp ha,slope_iff hp hb]
    simp only [bar,Int.cast_neg,neg_mul]
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    linear_combination (y.2:ZMod p)^2*A - (a.2:ZMod p)^2*H
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩)
    · rw [sqN_times,ha]; exact dvd_mul_right _ _
    · rw [sqN_times,hb]; exact dvd_mul_right _ _

/-- The two images above a split prime meet in the multiples of p. -/
theorem split_inter (hp : p.Prime) (h3 : 3 < p) {a : Pair} (ha : sqN a = p) (y : Pair) :
    y ∈ Set.range (times a) ∧ y ∈ Set.range (times (bar a)) ↔
    y ∈ Set.range (times ((p:ℤ),0)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hb := second_ne hp ha
  have A := (mod_norm p a).mp (ha ▸ dvd_refl _)
  have hc : (a.1:ZMod p) ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0),zero_add] at A
    exact (mul_ne_zero (prime_three h3) (pow_ne_zero 2 hb)) A
  rw [slope_iff hp ha,slope_iff hp ((sqN_bar a).trans ha),mod_pair]
  simp only [bar,Int.cast_neg,neg_mul]
  constructor
  · rintro ⟨H,H'⟩
    constructor
    · apply mul_left_cancel₀ (mul_ne_zero (prime_two h3) hb)
      linear_combination H' - H
    · apply mul_left_cancel₀ (mul_ne_zero (prime_two h3) hc)
      linear_combination H' + H
  · rintro ⟨hm,hr⟩; simp [hm,hr]

private theorem inert_no_root (hp : p.Prime) (h3 : 3 < p) (hi : p % 3 = 2)
    (u : ZMod p) (hu : u^2 + u + 1 = 0) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  have h : u^3 = 1 := by linear_combination (u-1)*hu
  have hp' : u = u^2 := by
    calc
      u = u^p := (ZMod.pow_card u).symm
      _ = u^(3*(p/3)+2) := by congr 1; omega
      _ = u^2 := by rw [pow_add,pow_mul,h,one_pow,one_mul]
  have hn : u ≠ 0 := by intro he; simp [he] at h
  have ho : u = 1 := by
    apply mul_left_cancel₀ hn
    rw [← sq,← hp',mul_one]
  rw [ho] at hu
  exact prime_three h3 (by linear_combination hu)

/-- At an inert prime both coordinates must be divisible by p. -/
theorem inert_dvd (hp : p.Prime) (h3 : 3 < p) (hi : p % 3 = 2) (y : Pair) :
    (p:ℤ) ∣ sqN y ↔ y ∈ Set.range (times ((p:ℤ),0)) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [mod_norm,mod_pair]
  constructor
  · intro H
    have hr : (y.2:ZMod p) = 0 := by
      by_contra hn
      let x : ZMod p := y.1
      let r : ZMod p := y.2
      have h2 := prime_two h3
      apply inert_no_root hp h3 hi ((x-r)/(2*r))
      change x^2 + 3*r^2 = 0 at H
      change r ≠ 0 at hn
      field_simp
      linear_combination H
    exact ⟨by simpa [hr] using H,hr⟩
  · rintro ⟨hm,hr⟩; simp [hm,hr]

end Gauss.Cubic
