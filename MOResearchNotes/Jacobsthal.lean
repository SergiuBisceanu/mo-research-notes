import MOResearchNotes.BorderedLegendreDeterminant
import MOResearchNotes.LegendreCoefficients

/-! # The primitive-parameter Jacobsthal sum

The real coordinate of a translated quartic Jacobi sum is the alternating
quadratic-character mode. Its norm is the prime and that coordinate is even.
An elementary divisibility argument identifies the even coordinate in any
representation of the prime by two squares. -/
namespace MOResearchNotes.Jacobsthal
open Finset Complex Polynomial
open MOResearchNotes.BorderedLegendreDeterminant MOResearchNotes.LegendreCoefficients
open scoped Classical
variable {p k : ℕ} [Fact p.Prime]

private lemma even_multiple_small {P t : ℤ} (hP : 0 < P) (hodd : Odd P)
    (ht : Even t) (hd : P ∣ t) (hb : t ^ 2 ≤ P ^ 2) : t = 0 := by
  obtain ⟨m,rfl⟩ := hd
  have bounds : -1 ≤ m ∧ m ≤ 1 := by
    constructor
    · by_contra! h
      have hh : P*m < -P := by nlinarith [mul_neg_of_pos_of_neg hP (by omega : m+1<0)]
      nlinarith [mul_pos (by linarith : -P-P*m>0) (by linarith : P-P*m>0)]
    · by_contra! h
      have hh : P*m > P := by nlinarith [mul_pos hP (by omega : m-1>0)]
      nlinarith [mul_pos (by linarith : P*m-P>0) (by linarith : P*m+P>0)]
  have he : Even m := (Int.even_mul.mp ht).resolve_left (by obtain ⟨r, hr⟩ := hodd; rw [Int.even_iff];omega)
  have : m=0 := by rw [Int.even_iff] at he; omega
  simp [this]

/-- A prime represented by two squares has a unique absolute even coordinate. -/
theorem even_coordinate {a b x d : ℤ} (hpo : Odd (p:ℤ))
    (h₁ : a^2+b^2=(p:ℤ)) (h₂ : x^2+d^2=(p:ℤ))
    (hb : Even b) (hd : Even d) : |b|=|d| := by
  have hpos : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : (p:ℤ) ∣ (a*d-b*x)*(a*d+b*x) := by
    refine ⟨d^2-b^2, ?_⟩
    linear_combination d^2*h₁-b^2*h₂
  have bounds₁ : (a*d-b*x)^2 ≤ (p:ℤ)^2 := by
    calc
      _ ≤ (a*d-b*x)^2+(a*x+b*d)^2 := by linarith [sq_nonneg (a*x+b*d)]
      _ = (a^2+b^2)*(x^2+d^2) := by ring
      _ = _ := by rw [h₁,h₂];ring
  have bounds₂ : (a*d+b*x)^2 ≤ (p:ℤ)^2 := by
    calc
      _ ≤ (a*d+b*x)^2+(a*x-b*d)^2 := by linarith [sq_nonneg (a*x-b*d)]
      _ = (a^2+b^2)*(x^2+d^2) := by ring
      _ = _ := by rw [h₁,h₂];ring
  have hsq : (a*d)^2=(b*x)^2 := by
    rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_mul.mp hdiv with h|h
    · have hzero := even_multiple_small hpos hpo ((hd.mul_left a).sub (hb.mul_right x)) h bounds₁
      rw [sub_eq_zero.mp hzero]
    · have hzero := even_multiple_small hpos hpo ((hd.mul_left a).add (hb.mul_right x)) h bounds₂
      rw [show a*d=-(b*x) by omega];ring
  have h : (p:ℤ)*(d^2-b^2)=0 := by
    linear_combination hsq-d^2*h₁+b^2*h₂
  have := (mul_eq_zero.mp h).resolve_left hpos.ne'
  simpa [sq_abs] using (sq_eq_sq₀ (abs_nonneg b) (abs_nonneg d)).mp
    (show |b|^2=|d|^2 by simp only [sq_abs];omega)

private lemma exists_quartic (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) : ∃ ρ : MulChar (ZMod p) ℂ, ρ g=I := by
  have hh : 0 < p-1 := by omega
  letI : NeZero (p-1) := ⟨hh.ne'⟩
  let u := (hg.isUnit hh.ne').unit
  have hu : (u : ZMod p)=g := IsUnit.unit_spec _
  have hgen : ∀ v, v ∈ Subgroup.zpowers u := by
    intro v
    obtain ⟨j,_,hj⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one v.ne_zero)
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨j,Units.ext ?_⟩
    simpa [hu] using hj
  let i := Units.mk0 I I_ne_zero
  have hi : i ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [_root_.mem_rootsOfUnity, ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
    apply Units.ext
    change I^(p-1)=1
    rw [show p-1=4*(k+1) by omega,pow_mul,I_pow_four,one_pow]
  exact ⟨MulChar.ofRootOfUnity hi hgen,hu ▸ MulChar.ofRootOfUnity_spec hi hgen⟩

private noncomputable def chi (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quartic_norm (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) {ρ : MulChar (ZMod p) ℂ} (hρ : ρ g=I) :
    normSq (∑ t, ρ t * chi p (t+g)) = (p:ℝ) := by
  have hu := hg.isUnit (by omega)
  have hc : chi p g = -1 := by
    change ((quadraticChar (ZMod p) g : ℤ):ℂ) = -1
    rw [primitive_character hp (show IsPrimitiveRoot g (4*(k+1)) from by convert hg using 1;omega)]
    norm_num
  have hr : ρ ≠ 1 := by
    intro h
    have he := congrArg Complex.re (hρ.symm.trans (h ▸ MulChar.one_apply hu))
    norm_num at he
  have hs : chi p ≠ 1 := by
    intro h
    have := (hc.symm.trans (h ▸ MulChar.one_apply hu))
    norm_num at this
  have ht : ρ*chi p ≠ 1 := by
    intro h
    have eq := congrArg (fun c : MulChar (ZMod p) ℂ => c g) h
    change ρ g*chi p g=(1:MulChar (ZMod p) ℂ) g at eq
    rw [hρ,hc,MulChar.one_apply hu] at eq
    have := congrArg Complex.re eq
    norm_num at this
  have hnorm := jacobiSum_mul_jacobiSum_inv (show ringChar ℂ ≠ ringChar (ZMod p) by
    rw [ringChar.eq ℂ 0,ZMod.ringChar_zmod_n];omega) hr hs ht
  have hconj : jacobiSum ρ⁻¹ (chi p)⁻¹ = (starRingEnd ℂ) (jacobiSum ρ (chi p)) := by
    simp only [jacobiSum,map_sum,map_mul,starRingEnd_apply,MulChar.star_apply']
  rw [hconj,Complex.mul_conj,ZMod.card] at hnorm
  have hJ : normSq (jacobiSum ρ (chi p)) = (p:ℝ) := by exact_mod_cast hnorm
  have hK : (∑ t, ρ t * chi p (t+g)) = (ρ (-g)*chi p g)*jacobiSum ρ (chi p) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-g) (neg_ne_zero.mpr hu.ne_zero))
      (fun t => ρ t * chi p (t+g))]
    simp only [Equiv.mulLeft₀_apply,jacobiSum,Finset.mul_sum,map_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [show -g*s+g=g*(1-s) by ring,map_mul]
    ring
  have hroot : normSq (ρ (-g))=1 := by
    let u := Units.mk0 (-g) (neg_ne_zero.mpr hu.ne_zero)
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (ρ.apply_mem_rootsOfUnity u)
    change ‖ρ (-g)‖=1 at h
    rw [normSq_eq_norm_sq,h];norm_num
  rw [hK,normSq_mul,normSq_mul,hroot,hc,hJ];simp

private theorem sum_nonzero_powers {T : Type*} [AddCommMonoid T] (p : ℕ) [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) (f : ZMod p → T) (hf : f 0=0) :
    (∑ x, f x) = ∑ j ∈ Finset.range (p-1), f (g^j) := by
  classical
  have hp := (Fact.out : p.Prime).one_lt
  letI : NeZero (p-1) := ⟨by omega⟩
  have hg' := (hg.isUnit (by omega)).ne_zero
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p)),hf,zero_add]
  symm
  apply Finset.sum_nbij (g^·)
  · intro j _; simp [pow_ne_zero _ hg']
  · intro i hi j hj hij
    exact hg.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro x hx
    obtain ⟨hx₀,_⟩ := Finset.mem_erase.mp hx
    obtain ⟨j,hj,hpower⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx₀)
    exact ⟨j,Finset.mem_range.mpr hj,hpower⟩
  · intro j _; rfl

private def part (w : ℕ → ℤ) (n r : ℕ) : ℤ :=
  ∑ j ∈ range n, (-1:ℤ)^j*w (2*j+r)

private lemma split_coordinates (w : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range (2*n), I^j*(w j : ℂ)) =
      (part w n 0 : ℂ)+(part w n 1 : ℂ)*I := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ,sum_range_succ,ih]
    simp only [part,sum_range_succ,add_zero,Int.cast_add,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,pow_succ (n := 2*n),pow_mul,I_sq]
    ring

private lemma twice_real_mode (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) (hχ : quadraticChar (ZMod p) g = -1) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x*(x^2+g))) =
      2*part (fun j => quadraticChar (ZMod p) (g^j+g)) (2*(k+1)) 0 := by
  let n := 2*(k+1)
  let w := fun j : ℕ => quadraticChar (ZMod p) (g^j+g)
  let b := fun i : ℕ => (-1:ℤ)^i*w (2*i)
  have he : p-1=n+n := by dsimp [n];omega
  have hterm (i : ℕ) : quadraticChar (ZMod p) (g^i*((g^i)^2+g))=b i := by
    rw [map_mul,map_pow,hχ,←pow_mul,Nat.mul_comm i 2]
  have hperiod (i : ℕ) : b (n+i)=b i := by
    have hgpow : g^(2*n)=1 := by rw [show 2*n=p-1 by omega,hg.pow_eq_one]
    have hsign : (-1:ℤ)^n=1 := by dsimp [n];rw [pow_mul];norm_num
    simp [b,w,pow_add,hsign,Nat.mul_add,hgpow]
  rw [sum_nonzero_powers p hg _ (by simp),he,Finset.sum_range_add]
  simp_rw [hterm,hperiod]
  change _ = 2*part w n 0
  simp only [part,add_zero]
  dsimp [b]
  ring

private lemma even_real_mode (hp : p=4*(k+1)+1) {g : ZMod p}
    (hg : IsPrimitiveRoot g (p-1)) :
    Even (part (fun j => quadraticChar (ZMod p) (g^j+g)) (2*(k+1)) 0) := by
  let n := 2*(k+1)
  let w := fun j : ℕ => quadraticChar (ZMod p) (g^j+g)
  change Even (part w n 0)
  have hg' : IsPrimitiveRoot g (4*(k+1)) := by convert hg using 1;omega
  have hpar (j : ℕ) (hj : j ∈ range n) : ((-1:ℤ)^j*w (2*j))%2=1 := by
    have h := coefficient_unit hp hg' (j : ZMod n)
    have hj' := Finset.mem_range.mp hj
    change quadraticChar (ZMod p) ((g^2)^(j:ZMod n).val+g)=1 ∨
      quadraticChar (ZMod p) ((g^2)^(j:ZMod n).val+g)= -1 at h
    rw [ZMod.val_natCast_of_lt hj',←pow_mul] at h
    change ((-1:ℤ)^j * quadraticChar (ZMod p) (g^(2*j)+g))%2=1
    rcases h with h|h <;> rcases neg_one_pow_eq_or ℤ j with hs|hs <;> rw [h,hs] <;> decide
  rw [Int.even_iff,part,Finset.sum_int_mod]
  simp only [add_zero]
  rw [Finset.sum_congr rfl hpar]
  simp [n]

/-- Jacobsthal's primitive-parameter formula, with the sign removed. -/
theorem evaluation (hp : p=4*(k+1)+1) {x y : ℤ} (hy : 0 ≤ y)
    (hrep : x^2+4*y^2=(p:ℤ)) {g : ZMod p} (hg : IsPrimitiveRoot g (p-1)) :
    |∑ u : ZMod p, quadraticChar (ZMod p) (u*(u^2+g))| = 4*y := by
  obtain ⟨ρ,hρ⟩ := exists_quartic hp hg
  let w := fun j : ℕ => quadraticChar (ZMod p) (g^j+g)
  let n := 2*(k+1)
  let B := part w n 0
  let A := part w n 1
  have he : p-1=2*n := by dsimp [n];omega
  have hsplit : (∑ t, ρ t*chi p (t+g))=(B:ℂ)+(A:ℂ)*I := by
    rw [sum_nonzero_powers p hg _ (by rw [ρ.map_zero,zero_mul]),he,←split_coordinates w n]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_pow,hρ]
    rfl
  have hnorm := quartic_norm hp hg hρ
  rw [hsplit,normSq_apply] at hnorm
  simp only [add_re,add_im,mul_re,mul_im,intCast_re,intCast_im,I_re,I_im,
    mul_one,mul_zero,sub_zero,add_zero,zero_add] at hnorm
  have hsum : A^2+B^2=(p:ℤ) := by
    exact_mod_cast (show (A:ℝ)^2+(B:ℝ)^2=(p:ℝ) by nlinarith [hnorm])
  have h₀ : Odd (p:ℤ) := ⟨2*((k:ℤ)+1),by exact_mod_cast (show p=2*(2*(k+1))+1 by omega)⟩
  have hcoord := even_coordinate h₀ hsum (show x^2+(2*y)^2=(p:ℤ) by linarith [hrep])
    (even_real_mode hp hg) (show Even (2*y) from ⟨y,by ring⟩)
  have hchi := primitive_character hp (show IsPrimitiveRoot g (4*(k+1)) from by convert hg using 1;omega)
  rw [twice_real_mode hp hg hchi,abs_mul]
  change |(2:ℤ)| * |B| = _
  rw [hcoord,abs_of_nonneg (by positivity : 0≤2*y)]
  norm_num;ring

end MOResearchNotes.Jacobsthal
