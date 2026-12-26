import Gauss.PaperProducts

/-!
The product form of the cubic identity, before imposing reciprocity.
The notation a,b,c is fixed here by the products in Borwein, Borwein
and Garvan, (2.1) and Proposition 2.2. No theta-series identification
or special value is used as a hypothesis.
-/

namespace Gauss.Products
noncomputable section
namespace CubicProducts

def b (u : ℝ) := P u ^ 3 / P (u^3)
def c (u : ℝ) := 3 * u ^ (1/3 : ℝ) * P (u^3)^3 / P u
def a (u : ℝ) := b u + 3*c (u^3)

theorem ratio {u : ℝ} (hu : 0 < u) (hl : u < 1) :
    a u / b u = 1 + x u := by
  have hp := product_pos hu hl
  have h3 := positive_power_product hu hl (by decide : 3 ≠ 0)
  have he : (u^3)^(1/3:ℝ) = u := by
    rw [← Real.rpow_natCast_mul hu.le]
    norm_num
  rw [a,c,he,← pow_mul,show 3*3 = 9 by decide,b,x]
  field_simp
  ring

theorem cube_ratio {u : ℝ} (hu : 0 < u) (hl : u < 1) :
    (c u / b u)^3 = 27*u * P (u^3)^12 / P u^12 := by
  have hp := product_pos hu hl
  have h3 := positive_power_product hu hl (by decide : 3 ≠ 0)
  have he : (u^(1/3:ℝ))^3 = u := by
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  unfold c b
  rw [div_pow,div_pow,mul_pow,mul_pow,he]
  field_simp
  ring

theorem cubic_identity {u : ℝ} (hu : 0 < u) (hl : u < 1) :
    a u ^ 3 = b u ^ 3 + c u ^ 3 := by
  have hp := product_pos hu hl
  have h3 := positive_power_product hu hl (by decide : 3 ≠ 0)
  have h9 := positive_power_product hu hl (by decide : 9 ≠ 0)
  have hb : 0 < b u := div_pos (pow_pos hp _) h3
  have he : (a u/b u)^3 = 1 + (c u/b u)^3 := by
    rw [ratio hu hl,cube_ratio hu hl]
    calc
      _ = 1 + 3*x u*(1 + x u + (x u)^2/3) := by ring
      _ = _ := by
        rw [product_ratio_general hu hl,x]
        field_simp
        ring
  rw [div_pow,div_pow] at he
  field_simp at he
  linear_combination he

theorem specialization :
    b nome = c nome ∧ a nome / b nome = 1 + x nome ∧
    a nome / b nome = alpha := by
  obtain ⟨hu,hl⟩ := nome_bounds
  have hb : 0 < b nome := div_pos (pow_pos (product_pos hu hl) _)
    (positive_power_product hu hl (by decide))
  have hr := ratio hu hl
  refine ⟨?_, hr, by rw [hr,product_unit]; ring⟩
  have hc := cube_ratio hu hl
  rw [← (show P nome ^ 12 = 27*nome * P (nome^3)^12 from nome_reciprocal),
    div_self (pow_ne_zero _ (product_pos hu hl).ne'), ← one_pow 3] at hc
  exact ((div_eq_one_iff_eq hb.ne').mp ((show Odd 3 by decide).strictMono_pow.injective hc)).symm

end CubicProducts
end
end Gauss.Products
