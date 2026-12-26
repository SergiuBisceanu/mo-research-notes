import Mathlib

/-!
A single step of Gauss's reduction in the power basis, including the
normalisation of both the congruence representative and the output.
The norm and the modulus ℓ are signed.
-/

namespace Gauss.Descent

@[ext]
structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

def const (d : ℤ) : Triple := ⟨d, 0, 0⟩

def scale (d : ℤ) (x : Triple) : Triple := ⟨d*x.a, d*x.b, d*x.c⟩

def plus (x y : Triple) : Triple := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩

def mul (n : ℤ) (x y : Triple) : Triple :=
  ⟨x.a*y.a + n*(x.b*y.c + x.c*y.b), x.a*y.b + x.b*y.a + n*x.c*y.c,
   x.a*y.c + x.b*y.b + x.c*y.a⟩

def norm (n : ℤ) (x : Triple) : ℤ :=
  x.a^3 + n*x.b^3 + n^2*x.c^3 - 3*n*x.a*x.b*x.c

def adj (n : ℤ) (x : Triple) : Triple :=
  ⟨x.a^2 - n*x.b*x.c, n*x.c^2 - x.a*x.b, x.b^2 - x.a*x.c⟩

def eval (ν : ℝ) (x : Triple) : ℝ := x.a + x.b*ν + x.c*ν^2

theorem mul_adj (n : ℤ) (x : Triple) :
    mul n x (adj n x) = const (norm n x) := by
  ext <;> simp only [mul, adj, const, norm] <;> ring

theorem adj_adj (n : ℤ) (x : Triple) :
    adj n (adj n x) = scale (norm n x) x := by
  ext <;> simp only [scale, adj, norm] <;> ring

theorem adj_scale (n k : ℤ) (x : Triple) :
    adj n (scale k x) = scale (k^2) (adj n x) := by
  ext <;> simp only [scale, adj] <;> ring

theorem norm_mul (n : ℤ) (x y : Triple) :
    norm n (mul n x y) = norm n x * norm n y := by
  simp only [norm, mul]
  ring

theorem norm_scale (n k : ℤ) (x : Triple) :
    norm n (scale k x) = k^3 * norm n x := by
  simp only [norm, scale]
  ring

theorem eval_mul {ν : ℝ} {n : ℤ} (hν : ν^3 = n) (x y : Triple) :
    eval ν (mul n x y) = eval ν x * eval ν y := by
  simp only [eval, mul]
  push_cast
  rw [← hν]
  ring

theorem eval_scale (ν : ℝ) (k : ℤ) (x : Triple) :
    eval ν (scale k x) = k * eval ν x := by
  simp only [eval, scale]
  push_cast
  ring

theorem eval_plus (ν : ℝ) (x y : Triple) :
    eval ν (plus x y) = eval ν x + eval ν y := by
  simp only [eval, plus]
  push_cast
  ring

theorem scale_inj {k : ℤ} (hk : k ≠ 0) : Function.Injective (scale k) := by
  intro x y h
  ext
  · exact mul_left_cancel₀ hk (congrArg Triple.a h)
  · exact mul_left_cancel₀ hk (congrArg Triple.b h)
  · exact mul_left_cancel₀ hk (congrArg Triple.c h)

def content (x : Triple) : ℤ := Int.gcd (Int.gcd x.a x.b) x.c

def dot (i x : Triple) : ℤ := i.a*x.a + i.b*x.b + i.c*x.c

def Primitive (x : Triple) : Prop := ∃ i, dot i x = 1

theorem dot_scale (i x : Triple) (k : ℤ) : dot i (scale k x) = k * dot i x := by
  simp only [dot, scale]
  ring

theorem content_bezout (x : Triple) : ∃ i, dot i x = content x := by
  let d : ℤ := Int.gcd x.a x.b
  refine ⟨⟨Int.gcdA x.a x.b * Int.gcdA d x.c, Int.gcdB x.a x.b * Int.gcdA d x.c,
           Int.gcdB d x.c⟩, ?_⟩
  change _ = (Int.gcd d x.c : ℤ)
  rw [Int.gcd_eq_gcd_ab d x.c]
  simp only [dot]
  have h : d = _ := Int.gcd_eq_gcd_ab x.a x.b
  linear_combination -(Int.gcdA d x.c) * h

theorem content_divides (x : Triple) : ∃ y, x = scale (content x) y := by
  let d : ℤ := Int.gcd x.a x.b
  have hd : content x ∣ d := Int.gcd_dvd_left d x.c
  obtain ⟨a, ha⟩ := hd.trans (Int.gcd_dvd_left x.a x.b)
  obtain ⟨b, hb⟩ := hd.trans (Int.gcd_dvd_right x.a x.b)
  obtain ⟨c, hc⟩ : content x ∣ x.c := Int.gcd_dvd_right d x.c
  exact ⟨⟨a,b,c⟩, Triple.ext ha hb hc⟩

theorem normalise {x : Triple} (hx : x ≠ const 0) :
    0 < content x ∧ ∃ y, x = scale (content x) y ∧ Primitive y := by
  obtain ⟨y, hy⟩ := content_divides x
  have hk : content x ≠ 0 := by
    intro hk
    apply hx
    rw [hy, hk]
    simp [scale, const]
  refine ⟨lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hk), y, hy, ?_⟩
  obtain ⟨i, hi⟩ := content_bezout x
  refine ⟨i, mul_left_cancel₀ hk ?_⟩
  rw [mul_one, ← dot_scale, ← hy]
  exact hi

theorem Primitive.nonzero {x : Triple} (hx : Primitive x) : x ≠ const 0 := by
  obtain ⟨i, hi⟩ := hx
  rintro rfl
  simp [dot, const] at hi

theorem primitive_iff_content {x : Triple} : Primitive x ↔ content x = 1 := by
  constructor
  · intro hx
    obtain ⟨hk, y, hy, _⟩ := normalise hx.nonzero
    obtain ⟨i, hi⟩ := hx
    have hd : content x ∣ 1 := ⟨dot i y, by rw [← dot_scale, ← hy, hi]⟩
    exact le_antisymm (Int.le_of_dvd (by decide) hd) (by omega)
  · intro h
    unfold Primitive
    rw [← h]
    exact content_bezout x

/-- The arithmetic data at a primitive input. -/
structure Pair (n : ℤ) (t u : Triple) (g ℓ : ℤ) : Prop where
  prim : Primitive u
  gcd_eq : g = content (adj n t)
  gpos : 0 < g
  lne : ℓ ≠ 0
  adj_t : adj n t = scale g u
  adj_u : adj n u = scale ℓ t
  norm_t : norm n t = g^2 * ℓ
  norm_u : norm n u = g * ℓ^2
  product : mul n t u = const (g * ℓ)

theorem adjoint_pair {n : ℤ} {t : Triple} (ht : Primitive t) (hD : norm n t ≠ 0) :
    ∃ (u : Triple) (g ℓ : ℤ), Pair n t u g ℓ := by
  have hn : adj n t ≠ const 0 := by
    intro h
    have H := mul_adj n t
    rw [h] at H
    exact hD (by simpa [const, mul] using (congrArg Triple.a H).symm)
  obtain ⟨hg, u, hu, hp⟩ := normalise hn
  let g := content (adj n t)
  have he : scale (g^2) (adj n u) = scale (norm n t) t := by
    rw [← adj_scale, ← hu, adj_adj]
  obtain ⟨i, hi⟩ := ht
  let ℓ := dot i (adj n u)
  have hN : norm n t = g^2 * ℓ := by
    have h := congrArg (dot i) he
    rw [dot_scale, dot_scale, hi, mul_one] at h
    exact h.symm
  have hl : ℓ ≠ 0 := by
    intro h
    exact hD (by rw [hN,h,mul_zero])
  have hf : adj n u = scale ℓ t := by
    apply scale_inj (pow_ne_zero 2 hg.ne')
    rw [he, hN]
    ext <;> simp only [scale] <;> ring
  have hm : mul n t u = const (g * ℓ) := by
    apply scale_inj hg.ne'
    calc
      scale g (mul n t u) = mul n t (scale g u) := by
        ext <;> simp only [scale, mul] <;> ring
      _ = const (norm n t) := by rw [← hu, mul_adj]
      _ = scale g (const (g * ℓ)) := by
        rw [hN]
        ext <;> simp only [scale, const] <;> ring
  refine ⟨u, g, ℓ, hp, rfl, hg, hl, hu, hf, hN, ?_, hm⟩
  have H := mul_adj n u
  rw [hf] at H
  have H' := congrArg Triple.a H
  have M := congrArg Triple.a hm
  simp only [mul, scale, const] at H' M
  linear_combination ℓ * M - H'

/-- Modulo (ℓ, u.c), the three entries of adj(u) kill a², ab and b².
Squaring the Bézout identity for u thus gives an explicit inverse. -/
theorem inverse_of_last {n ℓ : ℤ} {t u : Triple}
    (hu : Primitive u) (hf : adj n u = scale ℓ t) : IsCoprime u.c ℓ := by
  obtain ⟨i, hi⟩ := hu
  refine ⟨n*i.a^2*u.b + i.b^2*u.a + 2*n*i.a*i.b*u.c +
           2*i.c*(i.a*u.a+i.b*u.b) + i.c^2*u.c,
          i.a^2*t.a - 2*i.a*i.b*t.b + i.b^2*t.c, ?_⟩
  have A := congrArg Triple.a hf
  have B := congrArg Triple.b hf
  have C := congrArg Triple.c hf
  simp only [adj, scale] at A B C
  simp only [dot] at hi
  linear_combination (i.a*u.a+i.b*u.b+i.c*u.c+1)*hi - i.a^2*A + 2*i.a*i.b*B - i.b^2*C

/-- Writing v = su + ℓw makes the quotient tv/ℓ explicit. -/
theorem integral_quotient {n g ℓ : ℤ} {t u : Triple} (hp : Pair n t u g ℓ)
    (s : ℤ) (w : Triple) :
    mul n t (plus (scale s u) (scale ℓ w)) =
      scale ℓ (plus (const (s*g)) (mul n t w)) := by
  calc
    _ = plus (scale s (mul n t u)) (scale ℓ (mul n t w)) := by
      ext <;> simp only [mul, plus, scale] <;> ring
    _ = _ := by
      rw [hp.product]
      ext <;> simp only [plus, scale, const] <;> ring

theorem quotient_norm {n g ℓ : ℤ} {t u v q : Triple}
    (hp : Pair n t u g ℓ) (hq : mul n t v = scale ℓ q) :
    ℓ^2 * norm n q = g^2 * norm n v := by
  have h := congrArg (norm n) hq
  rw [norm_mul, norm_scale, hp.norm_t] at h
  apply mul_left_cancel₀ hp.lne
  linear_combination -h

/-- The power basis is linearly independent. Eliminate the square first. -/
theorem eval_kernel {ν : ℝ} {n : ℤ} (hν : ν^3 = n) (hi : Irrational ν)
    (x : Triple) (hx : eval ν x = 0) : x = const 0 := by
  have ha : x.b^2 - x.a*x.c = 0 := by
    by_contra hb
    apply (hi.intCast_mul hb).ne_int (x.c^2*n - x.a*x.b)
    push_cast
    unfold eval at hx
    linear_combination (x.b - x.c*ν)*hx + (x.c:ℝ)^2*hν
  have ha' : (x.b:ℝ)^2 - x.a*x.c = 0 := by exact_mod_cast ha
  unfold eval at hx
  have hh : (2*(x.c:ℝ)*ν + x.b)^2 + 3*(x.b:ℝ)^2 = 0 := by
    linear_combination 4*(x.c:ℝ)*hx + 4*ha'
  have hb' : (x.b:ℝ) = 0 := by nlinarith [sq_nonneg (2*(x.c:ℝ)*ν + x.b)]
  have hb : x.b = 0 := by exact_mod_cast hb'
  have hn : ν ≠ 0 := by simpa using hi.ne_int 0
  have hc : x.c = 0 := by
    simp [hb, hn] at hh
    exact hh
  have h0 : x.a = 0 := by simpa [hb,hc] using hx
  exact Triple.ext h0 hb hc

theorem norm_ne_zero {ν : ℝ} {n : ℤ} (hν : ν^3 = n) (hi : Irrational ν)
    {x : Triple} (hx : x ≠ const 0) : norm n x ≠ 0 := by
  have he : eval ν x ≠ 0 := fun h => hx (eval_kernel hν hi x h)
  have hA : eval ν (adj n x) ≠ 0 := by
    intro hz
    have hs : ((x.a:ℝ) - x.b*ν)^2 + ((x.a:ℝ) - x.c*ν^2)^2 +
        ((x.b:ℝ)*ν - x.c*ν^2)^2 = 0 := by
      simp only [eval, adj] at hz
      push_cast at hz
      rw [← hν] at hz
      linear_combination 2*hz
    have ha : (x.a:ℝ) - x.b*ν = 0 := by
      nlinarith [sq_nonneg ((x.a:ℝ) - x.c*ν^2), sq_nonneg ((x.b:ℝ)*ν - x.c*ν^2)]
    have hb : x.b = 0 := by
      by_contra hb
      exact (hi.intCast_mul hb).ne_int x.a (by linarith)
    apply he
    unfold eval
    rw [hb] at ha hs ⊢
    simp at ha
    rw [ha] at hs ⊢
    have hh : (x.c:ℝ)*ν^2 = 0 := by
      simp only [Int.cast_zero, zero_mul, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_sub, neg_sq, zero_add] at hs
      nlinarith
    simp [hh]
  intro hD
  have hh := congrArg (eval ν) (mul_adj n x)
  rw [eval_mul hν, hD] at hh
  exact mul_ne_zero he hA (by simpa [eval, const] using hh)

/-- A coefficient one in the top position excludes both half-integer ties. -/
theorem twice_ne_int {ν : ℝ} {n : ℤ} (hν : ν^3 = n) (hi : Irrational ν)
    {v : Triple} (hv : v.c = 1) (m : ℤ) : 2 * eval ν v ≠ m := by
  intro h
  have hz : eval ν (plus (scale 2 v) (const (-m))) = 0 := by
    rw [eval_plus, eval_scale]
    simp [eval, const] at h ⊢
    linarith
  have he := congrArg Triple.c (eval_kernel hν hi _ hz)
  norm_num [plus, scale, const, hv] at he

theorem centre (a : ℝ) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ∃ k : ℤ, |a + (ℓ:ℝ)*k| ≤ |(ℓ:ℝ)| / 2 := by
  have hn : (ℓ:ℝ) ≠ 0 := by exact_mod_cast hℓ
  refine ⟨-round (a / ℓ), ?_⟩
  rw [Int.cast_neg, show a + (ℓ:ℝ) * -↑(round (a / ℓ)) =
    (ℓ:ℝ) * (a / ℓ - ↑(round (a / ℓ))) by field_simp; ring, abs_mul]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (abs_sub_round (a / ℓ)) (abs_nonneg (ℓ:ℝ))

theorem representative {ν : ℝ} {n g ℓ : ℤ} {t u : Triple}
    (hν : ν^3 = n) (hi : Irrational ν) (hp : Pair n t u g ℓ) :
    ∃ (s : ℤ) (w v : Triple), v = plus (scale s u) (scale ℓ w) ∧ v.c = 1 ∧
      2 * |v.b| ≤ |ℓ| ∧ |eval ν v| < |(ℓ:ℝ)| / 2 := by
  obtain ⟨s, j, hj⟩ := inverse_of_last hp.prim hp.adj_u
  obtain ⟨r, hr⟩ := centre (↑(s*u.b)) hp.lne
  let v₀ := plus (scale s u) (scale ℓ ⟨0, r, j⟩)
  obtain ⟨k, hk⟩ := centre (eval ν v₀) hp.lne
  let w : Triple := ⟨k, r, j⟩
  let v := plus (scale s u) (scale ℓ w)
  have hc : v.c = 1 := by
    change s * u.c + ℓ * j = 1
    rw [mul_comm ℓ, hj]
  refine ⟨s, w, v, rfl, hc, ?_, ?_⟩
  · have hh : 2 * |(↑(s*u.b) : ℝ) + (ℓ:ℝ)*r| ≤ |(ℓ:ℝ)| := by linarith
    change 2 * |s*u.b + ℓ*r| ≤ |ℓ|
    exact_mod_cast hh
  · have he : eval ν v = eval ν v₀ + (ℓ:ℝ)*k := by
      simp only [v, v₀, w, eval, scale, plus]
      push_cast
      ring
    rw [← he] at hk
    refine lt_of_le_of_ne hk ?_
    intro H
    have hh : |2 * eval ν v| = |(ℓ:ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rcases abs_eq_abs.mp hh with h | h
    · exact twice_ne_int hν hi hc ℓ h
    · exact twice_ne_int hν hi hc (-ℓ) (by rwa [Int.cast_neg])

theorem contraction {ν : ℝ} {n ℓ : ℤ} {t v q : Triple}
    (hν : ν^3 = n) (ht : eval ν t ≠ 0) (hℓ : ℓ ≠ 0)
    (hq : mul n t v = scale ℓ q) (hv : |eval ν v| < |(ℓ:ℝ)| / 2) :
    |eval ν q| < |eval ν t| / 2 := by
  have hm := congrArg (fun x => |eval ν x|) hq
  dsimp only at hm
  rw [eval_mul hν, eval_scale, abs_mul, abs_mul] at hm
  have hn : (ℓ:ℝ) ≠ 0 := by exact_mod_cast hℓ
  apply lt_of_mul_lt_mul_left _ (abs_nonneg (ℓ:ℝ))
  rw [← hm]
  convert mul_lt_mul_of_pos_left hv (abs_pos.mpr ht) using 1
  ring

/-- All data for one strict descent, with the primitive output y. -/
structure Step (ν : ℝ) (n : ℤ) (t y : Triple) : Prop where
  data : ∃ (g ℓ s d : ℤ) (u w v q : Triple),
    Pair n t u g ℓ ∧ v = plus (scale s u) (scale ℓ w) ∧ v.c = 1 ∧
    2 * |v.b| ≤ |ℓ| ∧ |eval ν v| < |(ℓ:ℝ)| / 2 ∧
    mul n t v = scale ℓ q ∧ ℓ^2 * norm n q = g^2 * norm n v ∧
    d = content q ∧ 0 < d ∧ q = scale d y
  prim : Primitive y
  small : |eval ν y| < |eval ν t| / 2

theorem descent {ν : ℝ} {n : ℤ} {t : Triple}
    (hν : ν^3 = n) (hi : Irrational ν) (ht : Primitive t) :
    ∃ y, Step ν n t y := by
  obtain ⟨u, g, ℓ, hp⟩ := adjoint_pair ht (norm_ne_zero hν hi ht.nonzero)
  obtain ⟨s, w, v, hv, hc, hb, hs⟩ := representative hν hi hp
  let q := plus (const (s*g)) (mul n t w)
  have he : mul n t v = scale ℓ q := by rw [hv]; exact integral_quotient hp s w
  have hn : eval ν t ≠ 0 := fun h => ht.nonzero (eval_kernel hν hi _ h)
  have hq : q ≠ const 0 := by
    intro hz
    have h := congrArg (eval ν) he
    rw [eval_mul hν, eval_scale, hz] at h
    have hm : eval ν t * eval ν v = 0 := by simpa [eval, const] using h
    have hvz := eval_kernel hν hi v (mul_eq_zero.mp hm |>.resolve_left hn)
    rw [hvz] at hc
    simp [const] at hc
  obtain ⟨hd, y, hy, hprim⟩ := normalise hq
  refine ⟨y, ⟨g, ℓ, s, content q, u, w, v, q, hp, hv, hc, hb, hs, he,
      quotient_norm hp he, rfl, hd, hy⟩, hprim, ?_⟩
  have H := contraction hν hn hp.lne he hs
  have hd' : (1:ℝ) ≤ |(content q:ℝ)| := by exact_mod_cast Int.one_le_abs hd.ne'
  have he' := congrArg (eval ν) hy
  rw [eval_scale] at he'
  rw [he', abs_mul] at H
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hd') H

end Gauss.Descent
