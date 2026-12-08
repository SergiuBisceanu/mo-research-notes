import MOResearchNotes.SixProductsEuler
import MOResearchNotes.SixProductsMass

/-! Finite Dirichlet polynomials for comparing determinant n with determinant
one. The factor coming from common divisors of the two vector coordinates is
the same at both determinants. -/
namespace MOResearchNotes.SixProducts.Dirichlet

open ArithmeticFunction Finset
open Euler (rho)

noncomputable def roots (n : ℕ) : ArithmeticFunction ℤ := toArithmeticFunction (fun k => (rho n k : ℤ))

@[simp] theorem roots_apply (n : ℕ) {k : ℕ} (hk : k ≠ 0) : roots n k = rho n k :=
  if_neg hk

theorem roots_mult (n : ℕ) : (roots n).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp,?_⟩
  intro x y hx hy hc
  simp [roots_apply _ hx,roots_apply _ hy,mul_ne_zero hx hy,Euler.rho_mul _ _ _ hc]

def delta (q : ℕ) (c : ℤ) : ArithmeticFunction ℤ := toArithmeticFunction fun k => if k=q then c else 0

def ram (a : ℕ) (c : ℤ) : ArithmeticFunction ℤ := 1 - delta (3^(a+1)) c

def divisorPoly (m : ℕ) : ArithmeticFunction ℤ := toArithmeticFunction fun d =>
  if d ∣ m then chi3 d * (d : ℤ) else 0

theorem divisorPoly_mult (m : ℕ) : (divisorPoly m).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [divisorPoly,toArithmeticFunction,chi3],?_⟩
  intro a b ha hb hc
  have eq : a*b ∣ m ↔ a ∣ m ∧ b ∣ m := ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h,
    dvd_trans (dvd_mul_left _ _) h⟩,fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases da : a ∣ m <;> by_cases db : b ∣ m <;>
    (simp [divisorPoly,toArithmeticFunction,eq,da,db,ha,hb,chi3_mul]; try ring)

private theorem delta_apply {q k : ℕ} (c : ℤ) (hk : k ≠ 0) :
    delta q c k = if k=q then c else 0 := if_neg hk

private theorem prime_three_divisor {a b k : ℕ} (h : a*b=3^k) (ha : a ≠ 1) : 3 ∣ a := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (h ▸ dvd_mul_right a b)
  rw [hi]
  apply dvd_pow_self
  rintro rfl; simp_all

theorem ram_mult (a : ℕ) (c : ℤ) : (ram a c).IsMultiplicative := by
  let q := 3^(a+1)
  have hq : q ≠ 1 := (one_lt_pow₀ (by decide : 1 < 3) (by omega : a+1 ≠ 0)).ne'
  apply IsMultiplicative.iff_ne_zero.mpr
  have atOne : ram a c 1 = 1 := by
    change (1 : ArithmeticFunction ℤ) 1 - delta q c 1 = 1
    simp [delta_apply, Ne.symm hq]
  refine ⟨atOne,?_⟩
  intro x y hx hy hc
  by_cases hx1 : x=1
  · simp [hx1,atOne]
  by_cases hy1 : y=1
  · simp [hy1,atOne]
  have hxy : x*y ≠ q := by
    intro h
    have d := prime_three_divisor h hx1
    have d' := prime_three_divisor ((mul_comm y x).trans h) hy1
    exact (by decide : ¬ 3 ∣ 1) (hc.gcd_eq_one ▸ Nat.dvd_gcd d d')
  have both : ¬ (x=q ∧ y=q) := by
    rintro ⟨rfl,rfl⟩
    exact hq (by simpa using hc)
  have hn : x*y ≠ 1 := by
    have := Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hy)
    omega
  change (1 : ArithmeticFunction ℤ) (x*y) - delta q c (x*y) =
    ((1 : ArithmeticFunction ℤ) x - delta q c x)*((1 : ArithmeticFunction ℤ) y - delta q c y)
  simp only [ArithmeticFunction.one_apply, hx1,hy1,hn,
    if_false, delta_apply _ hx,delta_apply _ hy,delta_apply _ (mul_ne_zero hx hy)]
  change (0 - (if x*y=q then c else 0)) = (0-(if x=q then c else 0))*(0-(if y=q then c else 0))
  rw [if_neg hxy]
  split_ifs <;> simp_all

theorem delta_convolution (q : ℕ) (c : ℤ) (f : ArithmeticFunction ℤ) {k : ℕ} (hk : k ≠ 0)
    : (delta q c * f) k = if q ∣ k then c * f (k / q) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => delta q c a * f b)]
  calc
    _ = ∑ d ∈ k.divisors, if d=q then c*f (k/d) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [delta_apply _ (Nat.pos_of_mem_divisors hd).ne', ite_mul, zero_mul]
    _ = _ := by simp [Nat.mem_divisors,hk]

theorem ram_convolution (a : ℕ) (c : ℤ) (f : ArithmeticFunction ℤ) {k : ℕ} (hk : k ≠ 0) :
    (ram a c * f) k = f k - (if 3^(a+1) ∣ k then c*f (k/3^(a+1)) else 0) := by
  rw [ram, sub_mul,one_mul]
  change f k - (delta _ _ * f) k = _
  rw [delta_convolution _ _ _ hk]

private theorem chi_pow (p j : ℕ) : chi3 (p^j) = chi3 p ^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ,chi3_mul,ih,pow_succ]

theorem divisor_convolution_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (k : ℕ) (f : ArithmeticFunction ℤ) : (divisorPoly m * f) (p^k) =
      ∑ j ∈ range (min k (m.factorization p)+1), (chi3 p*(p:ℤ))^j * f (p^(k-j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => divisorPoly m a * f b), Nat.sum_divisors_prime_pow hp]
  have eq : ∀ j ∈ range (k+1), divisorPoly m (p^j) * f (p^k/p^j) =
      if j ≤ m.factorization p then (chi3 p*(p:ℤ))^j * f (p^(k-j)) else 0 := by
    intro j hj
    have h : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    change (if p^j=0 then 0 else if p^j ∣ m then _ else 0) * _ = _
    simp only [pow_ne_zero _ hp.ne_zero,if_false,hp.pow_dvd_iff_le_factorization hm,
      Nat.pow_div h hp.pos,chi_pow,Nat.cast_pow,mul_pow,ite_mul,zero_mul]
  rw [Finset.sum_congr rfl eq, ← Finset.sum_filter]
  congr 1
  ext j
  simp; omega

end MOResearchNotes.SixProducts.Dirichlet
