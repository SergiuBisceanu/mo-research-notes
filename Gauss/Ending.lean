import Gauss.Gap

/-!
The last two steps at n = 41. The integrality of one product forces
the penultimate norm, the next denominator and a unit. The last visible
coefficient then determines the remaining multiplier by divisibility.
-/

namespace Gauss.Ending

open Gauss.Descent Gauss.FortyOne

def p : Triple := ⟨5,2,-1⟩
def l : Triple := ⟨-8,-1,1⟩
def r : Triple := ⟨-15,1,1⟩
def s : Triple := ⟨23,7,2⟩

def e (x y : Triple) : Triple :=
  plus (mul 41 ⟨-18,5,0⟩ x) (mul 41 ⟨0,1,0⟩ y)

theorem data :
    norm 41 p = 2 ∧ norm 41 s = 72 ∧ mul 41 l r = scale 24 p ∧
    mul 41 s r = const 24 ∧ adj 41 s = scale 3 r := by
  decide

variable {x y v z : Triple} {ν : ℝ}

theorem factor (h : mul 41 x l = scale 2 y) :
    mul 41 x p = scale 2 (e x y) ∧ y = mul 41 (e x y) s := by
  have ha := congrArg Triple.a h
  have hb := congrArg Triple.b h
  have hc := congrArg Triple.c h
  simp only [mul,scale,l] at ha hb hc
  constructor <;> ext <;> simp only [mul,scale,e,plus,p,s] <;> omega

theorem unit (hx : |norm 41 x| = 4) (h : mul 41 x l = scale 2 y) :
    |norm 41 (e x y)| = 1 := by
  have hn := congrArg (norm 41) (factor h).1
  rw [norm_mul, norm_scale, data.1] at hn
  have H := congrArg abs hn
  rw [abs_mul,abs_mul,hx] at H
  norm_num at H
  linarith

theorem penultimate_norm (hx : |norm 41 x| = 4) (h : mul 41 x l = scale 2 y) :
    |norm 41 y| = 72 := by
  rw [(factor h).2, norm_mul, abs_mul, unit hx h, data.2.1]
  decide

theorem adj_mul (a b : Triple) :
    adj 41 (mul 41 a b) = mul 41 (adj 41 a) (adj 41 b) := by
  ext <;> simp only [adj,mul] <;> ring

/-- Content scales exactly on a primitive triple. -/
theorem content_scale_pos {k : ℤ} (hk : 0 < k) (hv : Primitive v) :
    content (scale k v) = k := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := content_bezout (scale k v)
  obtain ⟨u,hu⟩ := content_divides (scale k v)
  have hc : content (scale k v) ∣ k := by
    refine ⟨dot i u, ?_⟩
    rw [← dot_scale, ← hu, dot_scale, hi, mul_one]
  have hd : k ∣ content (scale k v) := ⟨dot j v, by rw [← dot_scale,hj]⟩
  have hn : 0 < content (scale k v) := by
    have hg : content (scale k v) ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hc
      exact hk.ne' hc
    exact lt_of_le_of_ne (Int.natCast_nonneg _) hg.symm
  exact le_antisymm (Int.le_of_dvd hk hc) (Int.le_of_dvd hn hd)

/-- The top coefficient of u·(adj(u)·r) is ±1, giving a Bézout witness. -/
theorem primitive_tail {u : Triple} (hu : |norm 41 u| = 1) :
    Primitive (mul 41 (adj 41 u) r) := by
  have he : mul 41 u (mul 41 (adj 41 u) r) = scale (norm 41 u) r := by
    calc
      _ = mul 41 (mul 41 u (adj 41 u)) r := by
        ext <;> simp only [mul] <;> ring
      _ = _ := by rw [mul_adj]; ext <;> simp [mul,scale,const]
  have hc := congrArg Triple.c he
  let k := norm 41 u
  let t := mul 41 (adj 41 u) r
  change u.a*t.c + u.b*t.b + u.c*t.a = k*1 at hc
  refine ⟨scale k ⟨u.c,u.b,u.a⟩, ?_⟩
  change dot (scale k ⟨u.c,u.b,u.a⟩) t = 1
  have hk : k^2 = 1 := by rw [← sq_abs, show |k| = 1 from hu, one_pow]
  simp only [dot,scale]
  linear_combination k*hc + hk

theorem penultimate_content (hx : |norm 41 x| = 4) (h : mul 41 x l = scale 2 y) :
    content (adj 41 y) = 3 := by
  rw [(factor h).2, adj_mul, data.2.2.2.2]
  have he (u : Triple) : mul 41 u (scale 3 r) = scale 3 (mul 41 u r) := by
    ext <;> simp only [mul, scale] <;> ring
  rw [he]
  exact content_scale_pos (by decide) (primitive_tail (unit hx h))

theorem final_product (h : mul 41 x l = scale 2 y) :
    mul 41 y r = scale 24 (e x y) := by
  calc
    _ = mul 41 (e x y) (mul 41 s r) := by
      nth_rw 1 [(factor h).2]
      ext <;> simp only [mul] <;> ring
    _ = _ := by
      rw [data.2.2.2.1]
      ext <;> simp only [mul,scale,const] <;> ring

theorem last_divisibility (hy : |norm 41 y| = 72) (hz : mul 41 y v = scale 24 z) :
    192 ∣ norm 41 v := by
  have hh := congrArg (norm 41) hz
  rw [norm_mul,norm_scale] at hh
  rcases (abs_eq (by decide : (0:ℤ) ≤ 72)).mp hy with h | h
  · rw [h] at hh
    exact ⟨norm 41 z, by linarith⟩
  · rw [h] at hh
    exact ⟨-norm 41 z, by linarith⟩

theorem last_candidates (ha : |v.a| = 15) (hb : |v.b| ≤ 12) (hc : v.c = 1)
    (hd : 192 ∣ norm 41 v) : v = r := by
  obtain ⟨a,b,c⟩ := v
  change c = 1 at hc
  subst c
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  change -12 ≤ b at hl
  change b ≤ 12 at hu
  rcases (abs_eq (by decide : (0:ℤ) ≤ 15)).mp ha with h | h <;>
    change a = _ at h <;> subst a <;> interval_cases b <;>
      first | rfl | exact absurd hd (by decide)

theorem last_unique (hx : |norm 41 x| = 4) (h : mul 41 x l = scale 2 y)
    (ha : |v.a| = 15) (hb : |v.b| ≤ 12) (hc : v.c = 1)
    (hz : mul 41 y v = scale 24 z) : v = r ∧ z = e x y := by
  have hv := last_candidates ha hb hc (last_divisibility (penultimate_norm hx h) hz)
  rw [hv] at hz
  exact ⟨hv, scale_inj (by decide : (24:ℤ) ≠ 0) (hz.symm.trans (final_product h))⟩

/-- All information at the end follows from the indicated product and
the single absolute norm at the input. -/
theorem ending (hx : |norm 41 x| = 4) (h : mul 41 x l = scale 2 y) :
    |norm 41 y| = 72 ∧ content (adj 41 y) = 3 ∧ |norm 41 (e x y)| = 1 ∧
    mul 41 y r = scale 24 (e x y) ∧
    ∀ v z : Triple, |v.a| = 15 → |v.b| ≤ 12 → v.c = 1 →
      mul 41 y v = scale 24 z → v = r ∧ z = e x y :=
  ⟨penultimate_norm hx h, penultimate_content hx h, unit hx h, final_product h,
    fun _ _ => last_unique hx h⟩

theorem small_l (hν : ν^3 = 41) : |eval ν l| < 2 := by
  obtain ⟨hl,hu⟩ := Gap.root_interval hν
  norm_num [l,eval,abs_lt]
  constructor <;> nlinarith

theorem small_r (hν : ν^3 = 41) : |eval ν r| < 24 := by
  obtain ⟨hl,hu⟩ := Gap.root_interval hν
  norm_num [r,eval,abs_lt]
  constructor <;> nlinarith

/-- Fifteen unknown steps suffice. No unit hypothesis at the endpoint
and no norm hypothesis at the penultimate row are needed. -/
theorem reconstruction (hν : ν^3 = 41) (T : ℕ → Triple)
    (hs : T 14 = Gap.start)
    (hstep : ∀ i, 14 ≤ i → i < 29 → Gap.Link ν i (T i) (T (i+1)))
    (hx : |norm 41 (T 29)| = 4) (h : mul 41 (T 29) l = scale 2 y) :
    e (T 29) y = w ∨ e (T 29) y = scale (-1) w := by
  let S (i : ℕ) := if i = 31 then e (T 29) y else if i = 30 then y else T i
  have h₀ : S 14 = Gap.start := by simpa [S] using hs
  have h₁ : |norm 41 (S 31)| = 1 := unit hx h
  have h₂ : ∀ i, 14 ≤ i → i < 31 → Gap.Link ν i (S i) (S (i+1)) := by
    intro i hi hh
    by_cases hlt : i < 29
    · simpa [S, show i ≠ 31 by omega, show i ≠ 30 by omega,
        show i+1 ≠ 31 by omega, show i+1 ≠ 30 by omega] using hstep i hi hlt
    rcases (show i = 29 ∨ i = 30 by omega) with rfl | rfl
    · exact ⟨2,l,by decide,rfl,by decide,by simpa using small_l hν,h⟩
    · exact ⟨24,r,by decide,rfl,by decide,by simpa using small_r hν,final_product h⟩
  exact Gap.endpoint hν S h₀ h₁ h₂

/-- If the adjoint has even content, reduction modulo two guarantees
that the indicated penultimate product divides by two. -/
theorem admits_l (hx : 2 ∣ content (adj 41 x)) :
    ∃ y, mul 41 x l = scale 2 y := by
  obtain ⟨u,hu⟩ := content_divides (adj 41 x)
  obtain ⟨g,hg⟩ := hx
  rw [hg] at hu
  have H (a b c : ZMod 2) :
      a^2 - 41*b*c = 0 → 41*c^2 - a*b = 0 → b^2 - a*c = 0 →
      a*(-8)+41*(b*1+c*(-1)) = 0 ∧
      a*(-1)+b*(-8)+41*c*1 = 0 ∧ a*1+b*(-1)+c*(-8) = 0 := by
    revert a b c
    decide
  have HA := congrArg (fun t => (t.a : ZMod 2)) hu
  have HB := congrArg (fun t => (t.b : ZMod 2)) hu
  have HC := congrArg (fun t => (t.c : ZMod 2)) hu
  simp only [adj,scale] at HA HB HC
  push_cast at HA HB HC
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [h2,zero_mul] at HA HB HC
  have ht : (((mul 41 x l).a : ZMod 2) = 0) ∧ (((mul 41 x l).b : ZMod 2) = 0) ∧
        (((mul 41 x l).c : ZMod 2) = 0) := by
    simp only [mul,l]
    push_cast
    exact H _ _ _ HA HB HC
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at ht
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ht
  exact ⟨⟨a,b,c⟩,Triple.ext ha hb hc⟩

theorem recover_x (h : mul 41 x l = scale 2 y) :
    x = mul 41 (adj 41 p) (e x y) := by
  have H := (factor h).1
  apply scale_inj (by decide : (2:ℤ) ≠ 0)
  calc
    scale 2 x = mul 41 (mul 41 p (adj 41 p)) x := by
      rw [mul_adj, data.1]
      ext <;> simp [mul,scale,const]
    _ = mul 41 (adj 41 p) (mul 41 x p) := by
      ext <;> simp only [mul] <;> ring
    _ = _ := by
      rw [H]
      ext <;> simp only [mul,scale] <;> ring

/-- Not even the last two multipliers need be supplied for recovering
the triple on row 29. Its norm and the parity of the adjoint suffice. -/
theorem row29 (hν : ν^3 = 41) (T : ℕ → Triple)
    (hs : T 14 = Gap.start)
    (hstep : ∀ i, 14 ≤ i → i < 29 → Gap.Link ν i (T i) (T (i+1)))
    (hx : |norm 41 (T 29)| = 4) (hg : 2 ∣ content (adj 41 (T 29))) :
    T 29 = mul 41 (adj 41 p) w ∨ T 29 = scale (-1) (mul 41 (adj 41 p) w) := by
  obtain ⟨y,h⟩ := admits_l hg
  have He := recover_x h
  rcases reconstruction hν T hs hstep hx h with he | he
  · rw [he] at He
    exact .inl He
  · rw [he] at He
    right
    rw [He]
    ext <;> simp only [mul,scale] <;> ring

end Gauss.Ending
