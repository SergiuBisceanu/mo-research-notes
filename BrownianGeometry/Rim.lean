import BrownianGeometry.Sides

/-!
For a chord from the left semicircle to the right, the positive side
contains the north pole. On either semicircle this is precisely the part
above the corresponding endpoint. Stereographic projection from the south
pole reduces the sign calculation to the order of three real numbers.
-/

open Complex
namespace BrownianGeometry
namespace Rim
noncomputable section

def slope (z : ℂ) := z.re / (1 + z.im)
def height (z : ℂ) := z.im / |z.re|
def above (a b x : ℂ) := 0 < ((b - x) / (a - x)).im

variable {a b x : ℂ}

private lemma sq (h : ‖x‖ = 1) : x.re^2 + x.im^2 = 1 := by
  have e := Complex.sq_norm x
  rw [h,Complex.normSq_apply] at e
  nlinarith

lemma pos (h : ‖x‖ = 1) (hx : x.re ≠ 0) : 0 < 1+x.im := by
  nlinarith [sq h,sq_pos_of_ne_zero hx]

private lemma formula (h : ‖x‖ = 1) (hx : 0 < 1+x.im) :
    (1+x.im)*(1+slope x ^ 2) = 2 := by
  unfold slope
  field_simp
  nlinarith [sq h]

private lemma bias (h : ‖x‖ = 1) (hx : x.re ≠ 0) :
    2 * height x * |slope x| = 1 - |slope x| ^ 2 := by
  have hp := pos h hx
  unfold height slope
  rw [abs_div,abs_of_pos hp]
  have hr := abs_pos.mpr hx
  field_simp
  rw [sq_abs]
  nlinarith [sq h]

lemma order (ha : ‖a‖ = 1) (la : a.re ≠ 0) (hx : ‖x‖ = 1) (lx : x.re ≠ 0) :
    height a < height x ↔ |slope x| < |slope a| := by
  have s := abs_pos.mpr (div_ne_zero la (pos ha la).ne')
  have t := abs_pos.mpr (div_ne_zero lx (pos hx lx).ne')
  change 0 < |slope a| at s
  change 0 < |slope x| at t
  have e : (height x - height a) * (2 * |slope a| * |slope x|) =
      (|slope a| - |slope x|) * (1 + |slope a| * |slope x|) := by
    linear_combination |slope a| * (bias hx lx) - |slope x| * (bias ha la)
  rw [← sub_pos, ← mul_pos_iff_of_pos_right (show 0 < 2 * |slope a| * |slope x| by positivity),
    e, mul_pos_iff_of_pos_right (show 0 < 1 + |slope a| * |slope x| by positivity), sub_pos]

private lemma sign (ne : a ≠ x) :
    above a b x ↔ 0 < (b.im-x.im)*(a.re-x.re) - (b.re-x.re)*(a.im-x.im) := by
  unfold above
  rw [Complex.div_im, ← sub_div, div_pos_iff_of_pos_right
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr ne)), Complex.sub_im, Complex.sub_re,
    Complex.sub_re, Complex.sub_im]

lemma interval (ha : ‖a‖ = 1) (la : a.re < 0) (hb : ‖b‖ = 1) (lb : 0 < b.re)
    (hx : ‖x‖ = 1) (px : 0 < 1+x.im) (ne : a ≠ x) :
    above a b x ↔ slope a < slope x ∧ slope x < slope b := by
  have pa := pos ha la.ne
  have pb := pos hb lb.ne'
  have sa : slope a < 0 := div_neg_of_neg_of_pos la pa
  have sb : 0 < slope b := div_pos lb pb
  have rel (z : ℂ) (p : 0 < 1+z.im) : z.re = slope z * (1+z.im) :=
    (div_mul_cancel₀ _ p.ne').symm
  have det : 2 * ((b.im-x.im)*(a.re-x.re) - (b.re-x.re)*(a.im-x.im)) =
      (1+a.im)*(1+b.im)*(1+x.im)*(slope b - slope a) *
      ((slope x - slope a) * (slope b - slope x)) := by
    rw [rel a pa, rel b pb, rel x px]
    linear_combination
      ((1+b.im)*(1+x.im)*(slope x - slope b)) * (formula ha pa) +
      ((1+a.im)*(1+x.im)*(slope a - slope x)) * (formula hb pb) +
      ((1+a.im)*(1+b.im)*(slope b - slope a)) * (formula hx px)
  rw [sign ne, ← mul_pos_iff_of_pos_left (show (0:ℝ) < 2 by norm_num), det,
    mul_pos_iff_of_pos_left (mul_pos (mul_pos (mul_pos pa pb) px) (sub_pos.mpr (sa.trans sb))),
    mul_pos_iff,sub_pos,sub_pos]
  exact ⟨fun h => h.resolve_right (by rintro ⟨h₁,h₂⟩; linarith), Or.inl⟩

lemma on_left (ha : ‖a‖ = 1) (la : a.re < 0) (hb : ‖b‖ = 1) (lb : 0 < b.re)
    (hx : ‖x‖ = 1) (lx : x.re < 0) (ne : a ≠ x) :
    above a b x ↔ height a < height x := by
  have sa : slope a < 0 := div_neg_of_neg_of_pos la (pos ha la.ne)
  have sb : 0 < slope b := div_pos lb (pos hb lb.ne')
  have sx : slope x < 0 := div_neg_of_neg_of_pos lx (pos hx lx.ne)
  rw [interval ha la hb lb hx (pos hx lx.ne) ne, and_iff_left (sx.trans sb),
    order ha la.ne hx lx.ne,abs_of_neg sx,abs_of_neg sa,neg_lt_neg_iff]

lemma on_right (ha : ‖a‖ = 1) (la : a.re < 0) (hb : ‖b‖ = 1) (lb : 0 < b.re)
    (hx : ‖x‖ = 1) (lx : 0 < x.re) :
    above a b x ↔ height b < height x := by
  have sa : slope a < 0 := div_neg_of_neg_of_pos la (pos ha la.ne)
  have sb : 0 < slope b := div_pos lb (pos hb lb.ne')
  have sx : 0 < slope x := div_pos lx (pos hx lx.ne')
  rw [interval ha la hb lb hx (pos hx lx.ne') (fun e => (la.trans lx).ne (congrArg re e)),
    and_iff_right (sa.trans sx),order hb lb.ne' hx lx.ne',abs_of_pos sx,abs_of_pos sb]

lemma north (ha : ‖a‖ = 1) (la : a.re < 0) (hb : ‖b‖ = 1) (lb : 0 < b.re) :
    above a b Complex.I := by
  have sa : slope a < 0 := div_neg_of_neg_of_pos la (pos ha la.ne)
  have sb : 0 < slope b := div_pos lb (pos hb lb.ne')
  rw [interval ha la hb lb norm_I (by simp) (fun e => by simp [e] at la)]
  simpa [slope] using And.intro sa sb

lemma south (ha : ‖a‖ = 1) (la : a.re < 0) (hb : ‖b‖ = 1) (lb : 0 < b.re) :
    ¬ above a b (-Complex.I) := by
  rw [sign (fun e => by simp [e] at la)]
  simp only [neg_im,I_im,neg_re,I_re,neg_zero,sub_zero,sub_neg_eq_add,not_lt]
  have p := mul_neg_of_pos_of_neg (pos hb lb.ne') la
  have q := mul_pos lb (pos ha la.ne)
  linarith

lemma poles (hx : ‖x‖ = 1) (h : x.re = 0) : x = Complex.I ∨ x = -Complex.I := by
  have e : (x.im-1)*(x.im+1) = 0 := by nlinarith [sq hx]
  rcases mul_eq_zero.mp e with f|f
  · exact .inl (Complex.ext h (by simp;linarith))
  · exact .inr (Complex.ext (by simpa) (by simp;linarith))


end
end Rim
end BrownianGeometry
