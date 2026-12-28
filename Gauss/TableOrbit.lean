import Gauss.OrbitBySeries
import Gauss.PaperOpening
import Gauss.PaperSeries

/-!
The substitution at the foot of Handb. 5, p. [154], acts on
coefficients in descending order. With the first multiplier of the
power table, it takes successive differences after appending 2x.
-/

namespace Gauss.TableOrbit
open PaperOpening Descent
abbrev Row := ℤ × ℤ × ℤ

/-- The order on the right of the manuscript's vertical rule. -/
def display (p : Triple) : Row := (p.c, p.b, p.a)

def substitution (n a b c : ℤ) (p : Row) : Row :=
  (a*p.1 + b*p.2.1 + c*p.2.2, n*c*p.1 + a*p.2.1 + b*p.2.2,
    n*b*p.1 + n*c*p.2.1 + a*p.2.2)

theorem substitution_mul (n a b c : ℤ) (p : Triple) :
    substitution n a b c (display p) = display (mul n ⟨a,b,c⟩ p) := by
  ext <;> simp only [display, substitution, mul] <;> ring

/-- The unfinished note in Fricke's reading. -/
theorem substitution_norm (n a b c x y z : ℤ) :
    let q := substitution n a b c (x,y,z)
    norm n ⟨q.2.2, q.2.1, q.1⟩ = norm n ⟨a,b,c⟩ * norm n ⟨z,y,x⟩ := by
  change norm n ⟨(substitution n a b c (display ⟨z,y,x⟩)).2.2,
    (substitution n a b c (display ⟨z,y,x⟩)).2.1,
    (substitution n a b c (display ⟨z,y,x⟩)).1⟩ = _
  rw [substitution_mul]
  exact norm_mul n _ _

def T : Equiv.Perm Row where
  toFun p := (p.2.1 - p.1, p.2.2 - p.2.1, 2*p.1 - p.2.2)
  invFun p := (p.1+p.2.1+p.2.2, 2*p.1+p.2.1+p.2.2, 2*p.1+2*p.2.1+p.2.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring

theorem specialization (p : Row) : substitution 2 (-1) 1 0 p = T p := by
  ext <;> simp only [T, Equiv.coe_fn_mk, substitution] <;> ring

theorem difference_value {α : ℝ} (ha : α^3 = 2) (x y z : ℤ) :
    let q := T (x,y,z)
    q.1 * α^2 + q.2.1 * α + q.2.2 = (α-1) * (x * α^2 + y * α + z) := by
  simp only [T,Equiv.coe_fn_mk]
  push_cast
  linear_combination -(x:ℝ) * ha

/-- The same differences read down the left column, in reverse order,
and up the right column, in the order written. -/
theorem table_directions (j : ℕ) :
    T (display (lower j)) = display (lower (j+1)) ∧
    T (display (upper (j+1))) = display (upper j) := by
  unfold lower upper
  rw [Bridge.row_succ, Bridge.row_succ]
  constructor <;> ext <;> simp only [display, mul, T, Equiv.coe_fn_mk] <;> ring

theorem fourth_row :
    display (upper 4) = (46,58,73) ∧
    T (46,58,73) = (12,15,19) ∧
    display (upper 3) = (12,15,19) ∧
    2 * (upper 4).c = 92 ∧
    fractions 2 (upper 4) = (58/46,73/58,92/73) := by decide +kernel

/-- The column of quotients can also be read as one plus the
coordinatewise ratios of two successive rows. -/
theorem successive_quotients (j : ℕ) :
    let p := upper (j+1)
    let q := upper j
    fractions 2 p = (1 + q.c / (p.c:ℚ), 1 + q.b / (p.b:ℚ), 1 + q.a / (p.a:ℚ)) := by
  obtain ⟨ha,hb,hc⟩ := powers_positive (Nat.succ_pos j)
  have he := (table_directions j).2
  simp only [display,T,Equiv.coe_fn_mk,Prod.mk.injEq] at he
  dsimp only [fractions]
  rw [← he.1, ← he.2.1, ← he.2.2]
  push_cast
  ext <;> field_simp <;> ring

def reverse (p : Row) : Row := (p.2.2,p.2.1,p.1)

theorem T_reverse (p : Row) : T (reverse p) = reverse (Units.step⁻¹ p) := rfl

theorem T_power (j : ℤ) :
    (T^j) (0,0,1) = reverse (Units.unitPower (-j)) := by
  unfold Units.unitPower
  induction j using Int.induction_on with
  | zero => rw [neg_zero,zpow_zero,zpow_zero]; rfl
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, T_reverse,
      neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  | pred i ih =>
    apply T.injective
    rw [T_reverse, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_neg_one, ← zpow_add]
    nth_rw 1 [← zpow_one T]
    rw [← zpow_add]
    convert ih using 3 <;> congr 2 <;> omega

open Real Products Filter Topology

/-- The fourth power clears the fourth root of three in Theorem 1. -/
theorem fourth_from_sum :
    3 * exp (6 * √3 / π * result) = (1+alpha+alpha^2)^4 ∧
    (1+alpha+alpha^2)^4 = 46*alpha^2 + 58*alpha + 73 := by
  refine ⟨?_, fourth_power alpha_cube⟩
  have ha : 0 < alpha := by unfold alpha; positivity
  have hπ := Real.pi_pos
  have he : 6 * √3 / π * result = log ((1+alpha+alpha^2)^4 / 3) := by
    rw [result, log_div (by positivity) (by positivity),
      log_rpow (by norm_num : (0:ℝ) < 3), log_div (by positivity) (by positivity),
      log_pow]
    push_cast
    field_simp
    ring
  rw [he, Real.exp_log (by positivity)]
  ring

theorem recover_fourth {z : ℂ} (hz : IsPrimitiveRoot z 3) {s : ℝ}
    (hs : Tendsto (puncturedRows z) atTop (𝓝 (s:ℂ))) :
    3 * exp (6 * √3 / π * s) = 46*alpha^2 + 58*alpha + 73 := by
  have he : s = result := Complex.ofReal_injective
    (tendsto_nhds_unique hs (theorem_one hz).1)
  rw [he]
  exact fourth_from_sum.1.trans fourth_from_sum.2

theorem invariant (x y z : ℤ) :
    let q := T (x,y,z)
    q.2.2^3 + 2*q.2.1^3 + 4*q.1^3 - 6*q.2.2*q.2.1*q.1 =
      z^3 + 2*y^3 + 4*x^3 - 6*z*y*x := by
  simp only [T,Equiv.coe_fn_mk]
  ring

/-- All solutions, with the variables of folio 15r in their written
order and the coefficients of the substitution in descending order. -/
theorem one_orbit (x y z : ℤ) :
    x^3 + 2*y^3 + 4*z^3 - 6*x*y*z = 1 ↔
      ∃! j : ℤ, (z,y,x) = (T^j) (0,0,1) := by
  have hc : x^3 + 2*y^3 + 4*z^3 - 6*x*y*z = 1 ↔
      ∃! k : ℤ, (x,y,z) = Units.unitPower k :=
    Cubic.classification_by_series (x,y,z)
  have he (k : ℤ) : (z,y,x) = (T^k) (0,0,1) ↔ (x,y,z) = Units.unitPower (-k) := by
    rw [T_power]
    exact ⟨fun h => congrArg reverse h, fun h => congrArg reverse h⟩
  simp only [he]
  rw [hc]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨-k,by simpa only [neg_neg] using hk,fun j hj => ?_⟩
    exact neg_eq_iff_eq_neg.mp (h (-j) hj)
  · rintro ⟨k,hk,h⟩
    refine ⟨-k,hk,fun j hj => ?_⟩
    apply neg_eq_iff_eq_neg.mp
    exact h (-j) (by simpa only [neg_neg] using hj)

end Gauss.TableOrbit
