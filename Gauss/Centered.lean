import Gauss.Optimal

/-!
For the full denominator d = gℓ the monic multipliers form an affine lattice.
There is exactly one strictly centred element above every admissible slope.
-/

namespace Gauss.Optimal
open Gauss.Descent

variable {ν : ℝ} {n g ℓ b : ℤ} {t u : Triple}

private theorem centre_unique {v w : Triple} {d : ℤ}
    (hc : v.c = w.c) (hb : v.b = w.b) (hd : d ∣ v.a-w.a)
    (hv : |eval ν v| < |(d:ℝ)|/2) (hw : |eval ν w| < |(d:ℝ)|/2) : v = w := by
  obtain ⟨k,hk⟩ := hd
  refine Triple.ext ?_ hb hc
  by_contra ha
  have hn : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact ha (sub_eq_zero.mp hk)
  have he : eval ν v - eval ν w = (d:ℝ)*k := by
    have H := congrArg (Int.cast (R := ℝ)) hk
    push_cast at H
    unfold eval
    rw [hb,hc]
    linear_combination H
  have hl : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hu := abs_sub (eval ν v) (eval ν w)
  rw [he, abs_mul] at hu
  linarith [le_mul_of_one_le_right (abs_nonneg (d:ℝ)) hl]

/-- Every admissible slope gives one and only one strictly centred monic element of uR. -/
theorem centered_iff (hν : ν^3 = n) (hi : Irrational ν) (hp : Pair n t u g ℓ)
    (ht : Primitive t) :
    ℓ ∣ u.c*b-u.b ↔ ∃! v, MonicIn n u v ∧ v.b = b ∧
      |eval ν v| < |((g*ℓ:ℤ):ℝ)|/2 := by
  constructor
  · intro hb
    obtain ⟨v₀,h₀⟩ := monic_exists n hp.prim
    obtain ⟨h,r,hr⟩ := shear hp ht
    obtain ⟨i,j,hij⟩ := inverse_of_last hp.prim hp.adj_u
    obtain ⟨k,hk⟩ := hb
    obtain ⟨k₀,hk₀⟩ := slope hp h₀
    let m := i*(k-k₀)+j*(b-v₀.b)
    have hm : b-v₀.b = ℓ*m := by
      unfold m
      linear_combination i*hk - i*hk₀ - (b-v₀.b)*hij
    obtain ⟨l,hl⟩ := centre (eval ν (shift v₀ g ℓ h m 0)) (mul_ne_zero hp.gpos.ne' hp.lne)
    let v := shift v₀ g ℓ h m l
    have hv : MonicIn n u v := shift_monic hp h₀ hr m l
    have hs : v.b = b := by simp only [v,shift]; linarith only [hm]
    have he : eval ν v = eval ν (shift v₀ g ℓ h m 0) + ((g*ℓ:ℤ):ℝ)*l := by
      simp only [v,shift,eval]
      push_cast
      ring
    rw [← he] at hl
    have hlt : |eval ν v| < |((g*ℓ:ℤ):ℝ)|/2 := by
      refine lt_of_le_of_ne hl ?_
      intro H
      have hh : |2 * eval ν v| = |((g*ℓ:ℤ):ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith only [H]
      rcases abs_eq_abs.mp hh with h' | h'
      · exact twice_ne_int hν hi hv.1 (g*ℓ) h'
      · exact twice_ne_int hν hi hv.1 (-(g*ℓ)) (by rwa [Int.cast_neg])
    refine ⟨v, ⟨hv, hs, hlt⟩, ?_⟩
    rintro w ⟨hw,hw',hw''⟩
    have hs' := hw'.trans hs.symm
    exact centre_unique (hw.1.trans hv.1.symm) hs' (intercept_dvd hp ht hv hw hs') hw'' hlt
  · rintro ⟨v, ⟨hv,rfl,_⟩, _⟩
    exact slope hp hv

/-- Centring the slope as well gives a full-denominator step with primitive quotient. -/
theorem centered_descent (hν : ν^3 = n) (hi : Irrational ν) (hp : Pair n t u g ℓ)
    (ht : Primitive t) :
    ∃ v y : Triple, v.c = 1 ∧ 2 * |v.b| ≤ |ℓ| ∧ |eval ν v| < |((g*ℓ:ℤ):ℝ)|/2 ∧
      mul n t v = scale (g*ℓ) y ∧ Primitive y ∧ |eval ν y| < |eval ν t|/2 := by
  obtain ⟨v₀,h₀⟩ := monic_exists n hp.prim
  obtain ⟨j,hj⟩ := centre v₀.b hp.lne
  let s := v₀.b+ℓ*j
  have hs : 2 * |s| ≤ |ℓ| := by
    have h : 2*|(v₀.b:ℝ)+(ℓ:ℝ)*j| ≤ |(ℓ:ℝ)| := by linarith only [hj]
    unfold s
    exact_mod_cast h
  have hb : ℓ ∣ u.c*s-u.b := by
    obtain ⟨k,hk⟩ := slope hp h₀
    refine ⟨k+u.c*j, ?_⟩
    unfold s
    linear_combination hk
  obtain ⟨v,⟨⟨hc,y,hy⟩,hs',hlt⟩,_⟩ := (centered_iff hν hi hp ht).mp hb
  have hd := mul_ne_zero hp.gpos.ne' hp.lne
  have he := (multiplier_iff hd hp.product v y).mpr hy
  have hn : eval ν t ≠ 0 := fun h => ht.nonzero (eval_kernel hν hi _ h)
  exact ⟨v,y,hc,hs' ▸ hs,hlt,he,(monic_multiplier hd hp.product he hc).2.2,
    contraction hν hn hd he hlt⟩

end Gauss.Optimal
