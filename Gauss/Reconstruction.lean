import Gauss.Checks
import Gauss.Ending

/-!
Recognition of a step from two adjacent absolute norms.

The input, the next absolute norm and the slope restriction are the data.
The integer divisor is allowed either sign. No bound on the real embedding,
choice of gcd, or primitivity assumption enters the candidate search.
-/
namespace Gauss.Reconstruction

open Gauss.Descent Gauss.Ledger

/-- Only the convention that the next constant coefficient is positive fixes
the common sign of the divisor and the output. -/
structure Step (x y v : Triple) (d : ℤ) : Prop where
  ne : d ≠ 0
  monic : v.c = 1
  centered : 2*|v.b| ≤ |d|
  product : mul 41 x v = scale d y

variable {x y v : Triple} {d : ℤ}

/-- The top coefficient of adj(x)·(x v) is the norm of x. -/
theorem divisor {n : ℤ} (hc : v.c = 1) (he : mul n x v = scale d y) :
    d ∣ norm n x := by
  have hh : mul n (adj n x) (mul n x v) = scale (norm n x) v := by
    ext <;> simp only [mul, adj, scale, Descent.norm] <;> ring
  rw [he] at hh
  refine ⟨(mul n (adj n x) y).c, ?_⟩
  have ht := congrArg Triple.c hh
  simp only [mul,scale,hc] at ht
  simp only [mul]
  linear_combination -ht

theorem norm_step {n : ℤ} (he : mul n x v = scale d y) :
    |norm n x| * |norm n v| = |d|^3 * |norm n y| := by
  have hn := congrArg (norm n) he
  rw [norm_mul, norm_scale] at hn
  rw [← abs_mul, hn, abs_mul, abs_pow]

theorem Step.dvd (h : Step x y v d) : |d| ∣ |norm 41 x| := by
  simpa only [abs_dvd, dvd_abs] using divisor h.monic h.product

/-- Eliminate the constant coefficient from the two highest coefficients
of the product. This is a useful inexpensive first test on slopes. -/
theorem Step.slope (h : Step x y v d) :
    |d| ∣ (adj 41 x).c * v.b - (adj 41 x).b := by
  rw [abs_dvd]
  refine ⟨x.b*y.c-x.c*y.b, ?_⟩
  have hb := congrArg Triple.b h.product
  have hc := congrArg Triple.c h.product
  simp only [mul, scale, h.monic] at hb hc
  simp only [adj]
  linear_combination x.b * hc - x.c * hb

theorem Step.constant (h : Step x y v d) :
    |d| ∣ x.a + x.b*v.b + x.c*v.a := by
  rw [abs_dvd]
  exact ⟨y.c, by simpa only [mul, scale, h.monic, mul_one] using congrArg Triple.c h.product⟩

private theorem cubic_bound {a b : ℤ} (hb : |b| ≤ 36)
    (hn : |norm 41 ⟨a,b,1⟩| ≤ 72^2 * 83) : |a| ≤ 150 := by
  have hid : a^3 = norm 41 ⟨a,b,1⟩ + (-(41*b^3)) + (-1681) + 123*a*b := by
    simp only [Descent.norm]
    ring
  have hb3 := pow_le_pow_left₀ (abs_nonneg _) hb 3
  have h : |a|^3 ≤ 72^2 * 83 + 41 * 36^3 + 1681 + 123*|a| * 36 := by
    rw [← abs_pow, hid]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (abs_add_le ..).trans (add_le_add ?_ (by norm_num))
      refine (abs_add_le ..).trans (add_le_add hn ?_)
      rw [abs_neg,abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<41)]
      exact mul_le_mul_of_nonneg_left hb3 (by decide)
    · rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ)<123)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
  by_contra! hgt
  nlinarith [mul_nonneg (show 0 ≤ |a| - 150 by omega)
    (show 0 ≤ |a|^2 + 150*|a| + 150^2 - 123*36 by nlinarith [abs_nonneg a])]

theorem Step.bounds (h : Step x y v d) (hx : 0 < |norm 41 x|)
    (hX : |norm 41 x| ≤ 72) (hY : |norm 41 y| ≤ 83) :
    |d| ≤ |norm 41 x| ∧ |v.b| ≤ 36 ∧ |v.a| ≤ 150 := by
  have hd := Int.le_of_dvd hx h.dvd
  have hb : |v.b| ≤ 36 := by linarith [h.centered]
  refine ⟨hd,hb, cubic_bound hb ?_⟩
  rw [show (⟨v.a,v.b,1⟩ : Triple) = v by exact Triple.ext rfl rfl h.monic.symm]
  apply le_of_mul_le_mul_left _ hx
  rw [norm_step h.product]
  calc
    _ = |d| * (|d|^2 * |norm 41 y|) := by ring
    _ ≤ |norm 41 x| * (72^2 * 83) := by
      have h72 := hd.trans hX
      gcongr

/-- An arithmetic filter. For fixed m the test concerns all monic
steps starting at norm M and ending at norm m. The two congruences are
only necessary. A successful test therefore rules out all other steps. -/
def search (t : Triple) (M m : ℤ) (accept : Triple → ℤ → Bool) : Bool :=
  (List.range M.toNat).all fun j =>
    let D := (j:ℤ)+1
    if M % D = 0 ∧ D^3 * m % M = 0 then
    (List.range (j+2)).all fun k =>
      let b := (k:ℤ)-D/2
      if 2*|b| ≤ D ∧ ((adj 41 t).c * b - (adj 41 t).b) % D = 0 then
      (List.range 301).all fun i =>
        let a := (i:ℤ)-150
        if (t.a + t.b*b + t.c*a)%D = 0 then
          let w : Triple := ⟨a,b,1⟩
          if M * |norm 41 w| = D^3 * m then accept w D else true
        else true
      else true
    else true

private theorem at_index {N : ℕ} {f : ℕ → Bool} (h : (List.range N).all f = true)
    (i : ℕ) (hi : i < N) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem sound_aux {t : Triple} {M m : ℤ} {accept : Triple → ℤ → Bool}
    (h : Step x y v d) (hx : |norm 41 x| = M) (hy : |norm 41 y| = m)
    (h0 : 0 < M) (h1 : M ≤ 72) (h2 : m ≤ 83)
    (hs : |d| ∣ (adj 41 t).c * v.b - (adj 41 t).b)
    (htop : |d| ∣ t.a + t.b*v.b + t.c*v.a)
    (cert : search t M m accept = true) : accept v |d| = true := by
  obtain ⟨hD,_,ha⟩ := h.bounds (by omega) (by omega) (by omega)
  have he := norm_step h.product
  rw [hx,hy] at he
  have hm : M % |d| = 0 := Int.emod_eq_zero_of_dvd (hx ▸ h.dvd)
  have ht : |d|^3 * m % M = 0 := Int.emod_eq_zero_of_dvd ⟨|norm 41 v|, he.symm⟩
  have hd := abs_pos.mpr h.ne
  have hb := h.centered
  have hba := le_abs_self v.b
  have hbb := neg_le_abs v.b
  have haa := abs_le.mp ha
  let j := (|d|-1).toNat
  have hj : (j:ℤ)+1 = |d| := by unfold j; omega
  have hj' := at_index cert j (by unfold j; omega)
  dsimp only at hj'
  rw [hj, if_pos ⟨hm, ht⟩] at hj'
  let k := (v.b + |d|/2).toNat
  have hk : (k:ℤ) - |d|/2 = v.b := by unfold k; omega
  have hk' := at_index hj' k (by unfold k j; omega)
  rw [hk, if_pos ⟨hb, Int.emod_eq_zero_of_dvd hs⟩] at hk'
  let i := (v.a + 150).toNat
  have hi : (i:ℤ) - 150 = v.a := by unfold i; omega
  have hi' := at_index hk' i (by unfold i; omega)
  rw [hi, if_pos (Int.emod_eq_zero_of_dvd htop),
    show (⟨v.a,v.b,1⟩ : Triple) = v by exact Triple.ext rfl rfl h.monic.symm,
    if_pos he] at hi'
  exact hi'

theorem sound {M m : ℤ} {accept : Triple → ℤ → Bool}
    (h : Step x y v d) (hx : |norm 41 x| = M) (hy : |norm 41 y| = m)
    (h0 : 0 < M) (h1 : M ≤ 72) (h2 : m ≤ 83)
    (cert : search x M m accept = true) : accept v |d| = true :=
  sound_aux h hx hy h0 h1 h2 h.slope h.constant cert

theorem signs {y' : Triple} {d' : ℤ} (he : scale d y = scale d' y')
    (hd : |d| = |d'|) (h0 : d ≠ 0) (hy : 0 < y.a) (hy' : 0 < y'.a) :
    d = d' ∧ y = y' := by
  have hs : d = d' := by
    rcases abs_eq_abs.mp hd with h|h
    · exact h
    · have ha := congrArg Triple.a he
      simp only [scale] at ha
      have hp : d * (y.a + y'.a) = 0 := by
        rw [h] at ha ⊢
        linarith
      exact False.elim ((mul_ne_zero h0 (by omega : y.a + y'.a ≠ 0)) hp)
  subst d'
  exact ⟨rfl, scale_inj h0 he⟩

end Gauss.Reconstruction
