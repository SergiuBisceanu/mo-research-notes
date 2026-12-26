import Gauss.ThetaB

/-!
The cubic theta series of Borwein, Borwein and Garvan. The coset
m − n ≡ 1 mod 3 is the image of (p,k) ↦ (2p+k+1,k−p). Its
exponent is three times the shifted form at (p+1/3,k+1/3).
Combining this dissection with the Jacobi dissection gives the
product for the shifted series directly from that for b.
-/

namespace Gauss.Products.Theta
noncomputable section

/-- The unshifted hexagonal theta series, with real parameter. -/
def a (q : ℝ) : ℝ := ∑' x, q ^ Q x

/-- The actual shifted exponent, before extracting the leading cube root. -/
def shifted (x : ℤ × ℤ) : ℝ :=
  (x.1 + (1/3:ℝ))^2 + (x.1 + (1/3:ℝ))*(x.2 + (1/3:ℝ)) + (x.2 + (1/3:ℝ))^2

def c (q : ℝ) : ℝ := ∑' x, q ^ shifted x

theorem Q_int (x : ℤ × ℤ) : (Q x : ℤ) = x.1^2+x.1*x.2+x.2^2 := by
  apply Int.toNat_of_nonneg
  nlinarith [sq_nonneg (x.1+x.2),sq_nonneg x.1,sq_nonneg x.2]

theorem Q_real (x : ℤ × ℤ) : (Q x : ℝ) = (x.1:ℝ)^2+x.1*(x.2:ℝ)+(x.2:ℝ)^2 := by
  exact_mod_cast Q_int x

private def branch (d : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (2*x.1+x.2+d,x.2-x.1)

private abbrev Lattice := ℤ × ℤ

private def combine : Lattice ⊕ Lattice ⊕ Lattice → Lattice
  | .inl x => branch 0 x
  | .inr (.inl x) => branch 1 x
  | .inr (.inr x) => -branch 1 x

private theorem combine_injective : Function.Injective combine := by
  rintro (x|x|x) (y|y|y) h <;>
    simp only [combine,branch,Prod.mk.injEq,Prod.neg_mk] at h <;>
    first | omega | (have : x = y := Prod.ext (by omega) (by omega); rw [this])

private theorem combine_surjective : Function.Surjective combine := by
  rintro ⟨m,n⟩
  let p := (m-n)/3
  rcases (show m-n = 3*p ∨ m-n = 3*p+1 ∨ m-n = 3*p+2 by unfold p; omega) with h|h|h
  · exact ⟨.inl (p,n+p),Prod.ext (by change 2*p+(n+p)+0 = m; omega)
      (by change n+p-p = n; omega)⟩
  · exact ⟨.inr (.inl (p,n+p)),Prod.ext (by change 2*p+(n+p)+1 = m; omega)
      (by change n+p-p = n; omega)⟩
  · refine ⟨.inr (.inr (-p-1,-n-p-1)),?_⟩
    simp only [combine,branch,Prod.neg_mk,Prod.mk.injEq]
    constructor <;> omega

private def reindex : Lattice ⊕ Lattice ⊕ Lattice ≃ Lattice :=
  Equiv.ofBijective combine ⟨combine_injective,combine_surjective⟩

private theorem split_sum {f : Lattice → ℂ} (hf : Summable f) :
    (∑' x, f x) = (∑' x, f (branch 0 x)) +
      ((∑' x, f (branch 1 x)) + ∑' x, f (-branch 1 x)) := by
  let g := f ∘ reindex
  have hg : Summable g := reindex.summable_iff.mpr hf
  have hg' := hg.comp_injective Sum.inr_injective
  rw [← reindex.tsum_eq f]
  exact (Summable.tsum_sum (f := g) (hg.comp_injective Sum.inl_injective) hg').trans
    (congrArg ((∑' x, g (.inl x)) + ·) (Summable.tsum_sum (f := g ∘ Sum.inr)
      (hg'.comp_injective Sum.inl_injective) (hg'.comp_injective Sum.inr_injective)))

private theorem Q_neg (x : Lattice) : Q (-x) = Q x := by
  apply Int.ofNat_inj.mp
  rw [Q_int,Q_int]
  simp

private theorem Q_zero_class (x : Lattice) : Q (branch 0 x) = 3 * Q x := by
  apply Int.ofNat_inj.mp
  push_cast
  rw [Q_int,Q_int,branch]
  simp only
  ring

private theorem Q_one_class (x : Lattice) :
    (Q (branch 1 x) : ℤ) = 3*(x.1^2 + x.1*x.2 + x.2^2 + x.1 + x.2) + 1 := by
  rw [Q_int,branch]
  simp only
  ring

private theorem Q_shift (x : Lattice) : (Q (branch 1 x) : ℝ) = 3*shifted x := by
  rw [Q_real,branch,shifted]
  push_cast
  ring

private theorem cube_term {q : ℝ} (hq : 0 ≤ q) (x : Lattice) :
    (q^3 : ℝ) ^ shifted x = q ^ Q (branch 1 x) := by
  rw [← Real.rpow_natCast_mul hq,← Real.rpow_natCast q (Q _),Q_shift,Nat.cast_ofNat]

private theorem root_bounds {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    0 < q^(1/3:ℝ) ∧ q^(1/3:ℝ) < 1 ∧ (q^(1/3:ℝ))^3 = q := by
  refine ⟨Real.rpow_pos_of_pos hq _,Real.rpow_lt_one hq.le hl (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast hq.le]
  norm_num

private theorem norm_lt {q : ℝ} (hq : 0 < q) (hl : q < 1) : ‖(q:ℂ)‖ < 1 := by
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]

theorem summable_a {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    Summable (fun x => q ^ Q x) := by
  rw [← Complex.summable_ofReal]
  simpa only [Complex.ofReal_pow] using summable_Q (norm_lt hq hl)

theorem summable_c {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    Summable (fun x => q ^ shifted x) := by
  obtain ⟨hr,hs,he⟩ := root_bounds hq hl
  have hi : Function.Injective (branch 1) := by
    intro x y he
    exact Sum.inl.inj (Sum.inr.inj (combine_injective
      (show combine (.inr (.inl x)) = combine (.inr (.inl y)) from he)))
  exact ((summable_a hr hs).comp_injective hi).congr fun x =>
    (cube_term hr.le x).symm.trans (by rw [he])

private theorem a_cast (q : ℝ) : (a q : ℂ) = ∑' x, (q:ℂ)^Q x := by
  simp [a,Complex.ofReal_tsum]

private theorem c_cube_cast {q : ℝ} (hq : 0 < q) :
    (c (q^3) : ℂ) = ∑' x, (q:ℂ) ^ Q (branch 1 x) := by
  simp [c,Complex.ofReal_tsum,cube_term hq.le]

private theorem root_cube {z : ℂ} (hz : IsPrimitiveRoot z 3) (m : ℤ) :
    z^((3:ℤ)*m) = 1 :=
  (hz.zpow_eq_one_iff_dvd _).mpr (by simp)

private theorem phase_zero {z : ℂ} (hz : IsPrimitiveRoot z 3) (x : Lattice) :
    z^((branch 0 x).1-(branch 0 x).2) = 1 := by
  rw [show (branch 0 x).1-(branch 0 x).2 = 3*x.1 by simp only [branch]; ring,root_cube hz]

private theorem phase_pos {z : ℂ} (hz : IsPrimitiveRoot z 3) (x : Lattice) :
    z^((branch 1 x).1-(branch 1 x).2) = z := by
  rw [show (branch 1 x).1-(branch 1 x).2 = 3*x.1+1 by simp only [branch]; ring,
    zpow_add₀ (hz.ne_zero (by decide)),root_cube hz,one_mul,zpow_one]

private theorem phase_neg {z : ℂ} (hz : IsPrimitiveRoot z 3) (x : Lattice) :
    z^((-branch 1 x).1-(-branch 1 x).2) = z^2 := by
  rw [show (-branch 1 x).1-(-branch 1 x).2 = 3*(-x.1-1)+(2:ℕ) by
        simp only [branch,Prod.fst_neg,Prod.snd_neg,Nat.cast_ofNat]; ring,
    zpow_add₀ (hz.ne_zero (by decide)),root_cube hz,one_mul,zpow_natCast]

private theorem phase_Q {z : ℂ} (hz : IsPrimitiveRoot z 3) (x : Lattice) :
    z^Q (branch 1 x) = z := by
  rw [← zpow_natCast,Q_one_class,zpow_add₀ (hz.ne_zero (by decide)),
    root_cube hz,one_mul,zpow_one]

/-- At the two nonzero residue classes the exponents agree and the
phases add to −1. -/
private theorem b_split {q z : ℂ} (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot z 3) :
    b q z = (∑' x, (q^3)^Q x) - ∑' x, q ^ Q (branch 1 x) := by
  have he : 1 + z + z^2 = 0 := by
    simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide)
  rw [b,split_sum (summable_b hq hz)]
  simp only [bTerm,phase_zero hz,phase_pos hz,phase_neg hz,Q_zero_class,Q_neg,
    pow_mul,one_mul,tsum_mul_left]
  linear_combination (∑' x, q ^ Q (branch 1 x)) * he

/-- The two shifted cosets have identical total mass. -/
theorem a_dissection {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    a q = a (q^3) + 2*c (q^3) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,a_cast,a_cast,c_cube_cast hq,
    split_sum (summable_Q (norm_lt hq hl))]
  simp only [Q_neg,Q_zero_class,pow_mul,Complex.ofReal_pow,two_mul]

theorem b_dissection {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    b q z = (a (q^3):ℂ) - c (q^3) := by
  rw [a_cast,c_cube_cast hq,Complex.ofReal_pow]
  exact b_split (norm_lt hq hl) hz

theorem b_twist {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    b (z*q) z = (a (q^3):ℂ) - z*c (q^3) := by
  have hn : ‖z*(q:ℂ)‖ < 1 := by
    rw [norm_mul,hz.norm'_eq_one (by decide),one_mul]
    exact norm_lt hq hl
  rw [b_split hn hz,a_cast,c_cube_cast hq,Complex.ofReal_pow,mul_pow,hz.pow_eq_one,one_mul]
  simp only [mul_pow,phase_Q hz,tsum_mul_left]

/-- Borwein, Borwein and Garvan, equation (2.1). -/
theorem relation {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    (a q : ℂ) = b q z + 3*c (q^3) := by
  rw [a_dissection hq hl,b_dissection hq hl hz]
  push_cast
  ring

/-- The other two real dissection relations in Lemma 2.1 of BBG. -/
theorem b_from_a {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    b q z = (3*(a (q^3):ℂ) - a q)/2 := by
  rw [b_dissection hq hl hz,a_dissection hq hl]
  push_cast
  ring

theorem c_from_a {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    c q = (a (q^(1/3:ℝ)) - a q)/2 := by
  obtain ⟨hr,hs,he⟩ := root_bounds hq hl
  have ha := a_dissection hr hs
  rw [he] at ha
  linarith

/-- Only two values of the product for b are needed for c(q³). -/
theorem c_cube_of_pair {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1)
    (hz : IsPrimitiveRoot z 3)
    (hb : b q z = P (q:ℂ)^3 / P ((q:ℂ)^3))
    (ht : b (z*q) z = P (z*(q:ℂ))^3 / P ((z*(q:ℂ))^3)) :
    c (q^3) = CubicProducts.c (q^3) := by
  have hn := norm_lt hq hl
  have hzq : ‖z*(q:ℂ)‖ < 1 := by rwa [norm_mul,hz.norm'_eq_one (by decide),one_mul]
  have h9 : ‖(q:ℂ)^9‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have he : (1-z)*c (q^3) = b (z*q) z - b q z := by
    rw [b_twist hq hl hz,b_dissection hq hl hz]
    ring
  rw [hb,ht,mul_pow z _ 3,hz.pow_eq_one,one_mul,
    dissection hz.pow_eq_one (jacobi hn) (jacobi hzq) (jacobi h9)] at he
  have hr : (q^3)^(1/3:ℝ) = q := by
    rw [← Real.rpow_natCast_mul hq.le]; norm_num
  have h3 := product_cast (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide))
  have h₉ := product_cast (pow_pos hq 9) (pow_lt_one₀ hq.le hl (by decide))
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hz.ne_one (by decide)).symm : 1-z ≠ 0)
  rw [he,CubicProducts.c,hr,← pow_mul,show 3*3 = 9 by decide]
  push_cast
  rw [← h₉,← h3]
  push_cast
  ring

theorem b_real {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    b q z = (CubicProducts.b q : ℂ) := by
  rw [b_product (norm_lt hq hl) hz,product_cast hq hl,← Complex.ofReal_pow q 3,
    product_cast (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide)),CubicProducts.b]
  push_cast
  rfl

/-- A real cube root removes the restriction to c(q³). -/
theorem c_product {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    c q = CubicProducts.c q := by
  obtain ⟨hr,hs,he⟩ := root_bounds hq hl
  have hn := norm_lt hr hs
  have hu : ‖zeta*(↑(q^(1/3:ℝ)):ℂ)‖ < 1 := by
    rwa [norm_mul,zeta_primitive.norm'_eq_one (by decide),one_mul]
  have h := c_cube_of_pair hr hs zeta_primitive
    (b_product hn zeta_primitive) (b_product hu zeta_primitive)
  rw [he] at h
  exact h

/-- The order b(q) − b(zq) gives the sign z − 1. -/
theorem b_difference {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    b q z - b (z*q) z = (z-1)*c (q^3) ∧
    b q z - b (z*q) z = 3*(z-1)*q*(↑(P (q^9) : ℝ):ℂ)^3 / ↑(P (q^3) : ℝ) := by
  have he : b q z - b (z*q) z = (z-1)*c (q^3) := by
    rw [b_twist hq hl hz,b_dissection hq hl hz]
    ring
  have hr : (q^3)^(1/3:ℝ) = q := by
    rw [← Real.rpow_natCast_mul hq.le]; norm_num
  refine ⟨he,?_⟩
  rw [he,c_product (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide)),CubicProducts.c,hr,
    ← pow_mul,show 3*3 = 9 by decide]
  push_cast
  ring

theorem a_product {q : ℝ} (hq : 0 < q) (hl : q < 1) :
    a q = CubicProducts.a q := by
  apply Complex.ofReal_injective
  rw [relation hq hl zeta_primitive,b_real hq hl zeta_primitive,
    c_product (pow_pos hq 3) (pow_lt_one₀ hq.le hl (by decide)),CubicProducts.a]
  push_cast
  rfl

theorem b_positive {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    ∃ r : ℝ, 0 < r ∧ b q z = r :=
  ⟨CubicProducts.b q,div_pos (pow_pos (product_pos hq hl) _)
    (positive_power_product hq hl (by decide)),b_real hq hl hz⟩

/-- BBG's cubic identity for the three convergent double sums with a
positive real nome. The two primitive choices give the same value of b. -/
theorem cubic_identity {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    (a q : ℂ)^3 = b q z ^ 3 + (c q : ℂ)^3 := by
  rw [a_product hq hl,b_real hq hl hz,c_product hq hl]
  exact_mod_cast CubicProducts.cubic_identity hq hl

theorem ratio {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    (a q : ℂ)/b q z = 1 + x q := by
  rw [a_product hq hl,b_real hq hl hz]
  exact_mod_cast CubicProducts.ratio hq hl

theorem specialization {z : ℂ} (hz : IsPrimitiveRoot z 3) :
    b nome z = (c nome : ℂ) ∧ (a nome : ℂ)/b nome z = 1 + x nome ∧
    (a nome : ℂ)/b nome z = alpha := by
  obtain ⟨hq,hl⟩ := nome_bounds
  rw [a_product hq hl,b_real hq hl hz,c_product hq hl]
  obtain ⟨h₁,h₂,h₃⟩ := CubicProducts.specialization
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩

/-- An expanded version of the identity without natural-number
truncation. Every exponent of the nome is a real number. -/
theorem cubic_series {q : ℝ} {z : ℂ} (hq : 0 < q) (hl : q < 1) (hz : IsPrimitiveRoot z 3) :
    let F := fun m n : ℝ => m^2+m*n+n^2
    let A := fun x : ℤ × ℤ => q ^ F x.1 x.2
    let B := fun x : ℤ × ℤ => z^(x.1-x.2) * (A x : ℂ)
    let C := fun x : ℤ × ℤ => q ^ F (x.1+1/3) (x.2+1/3)
    Summable A ∧ Summable B ∧ Summable C ∧
      (↑(∑' x, A x) : ℂ)^3 = (∑' x, B x)^3 + (↑(∑' x, C x) : ℂ)^3 := by
  dsimp only
  simp only [← Q_real,Real.rpow_natCast,Complex.ofReal_pow]
  exact ⟨summable_a hq hl,summable_b (norm_lt hq hl) hz,summable_c hq hl,
    cubic_identity hq hl hz⟩

end
end Gauss.Products.Theta
