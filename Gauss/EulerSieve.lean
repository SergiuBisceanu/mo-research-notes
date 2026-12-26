import Gauss.EulerFactors

/-! A finite Euler sieve for absolutely convergent Dirichlet series. -/
namespace Gauss.Cubic
noncomputable section
open scoped Classical
open Filter Topology

variable {A : Type} {ι : Type} {B : Type} [RCLike B]

/-- Retain exactly those terms which have no divisor in T. -/
def sift [Dvd A] (T : Finset A) (f : A → B) (x : A) :=
  if ∀ p ∈ T, ¬p ∣ x then f x else 0

theorem sift_sum [CancelCommMonoidWithZero A] [Subsingleton Aˣ] (f : A → B)
    (hs : Summable f) (hm : ∀ a b, f (a*b) = f a * f b)
    (T : Finset A) (hT : ∀ p ∈ T, Prime p) :
    (∑' x, sift T f x) = (∏ p ∈ T, (1 - f p)) * ∑' x, f x := by
  induction T using Finset.induction_on with
  | empty => simp [sift]
  | @insert p T hp ih =>
    have h : Prime p := hT p (by simp)
    have hT' : ∀ q ∈ T, Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have g : Summable (sift T f) := by
      refine hs.norm.of_norm_bounded ?_
      intro x
      unfold sift
      split <;> simp
    let d (x : A) := if p ∣ x then sift T f x else 0
    have hd : Summable d := by
      refine g.norm.of_norm_bounded ?_
      intro x
      unfold d
      split <;> simp
    have re : (∑' x, d x) = f p * ∑' x, sift T f x := by
      have inj : Function.Injective (fun y : A => p*y) := mul_right_injective₀ h.ne_zero
      have sub : Function.support d ⊆ Set.range (fun y => p*y) := by
        intro x hx
        by_cases hv : p ∣ x
        · exact (show ∃ y, x=p*y from hv).imp fun _ hh => hh.symm
        exact (hx (if_neg hv)).elim
      rw [← inj.tsum_eq sub, ← tsum_mul_left]
      apply tsum_congr
      intro x
      have e : (∀ q ∈ T, ¬q ∣ p*x) ↔ (∀ q ∈ T, ¬q ∣ x) := by
        refine ⟨fun y q hq hv => y q hq (dvd_mul_of_dvd_right hv _), ?_⟩
        intro y q hq hv
        rcases (hT' q hq).dvd_or_dvd hv with hl | hr
        · exact hp ((associated_iff_eq.mp (((hT' q hq).dvd_prime_iff_associated h).mp hl)) ▸ hq)
        exact y q hq hr
      simp only [d, dvd_mul_right, if_true, sift, e, hm, mul_ite, mul_zero]
    have eq : sift (insert p T) f = fun x => sift T f x - d x := by
      funext x
      by_cases hv : p ∣ x <;> simp [sift, d, hv]
    rw [eq, g.tsum_sub hd, re, ih hT', Finset.prod_insert hp]
    ring


theorem sift_limit [CancelCommMonoidWithZero A] [Subsingleton Aˣ] (f : A → B)
    (hs : Summable f) (hm : ∀ a b, f (a*b) = f a * f b) (h1 : f 1 = 1) (h0 : f 0 = 0)
    (F : ι → Finset A) (hp : ∀ i, ∀ q ∈ F i, Prime q)
    (hd : ∀ i j q, q ∈ F i → q ∈ F j → i=j)
    (he : ∀ x : A, x ≠ 0 → x ≠ 1 → ∃ i, ∃ q ∈ F i, q ∣ x) :
    Tendsto (fun S : Finset ι => (∏ i ∈ S, ∏ p ∈ F i, (1 - f p)) * ∑' x, f x)
      atTop (𝓝 1) := by
  let g (x : A) := if x=1 then f x else 0
  have eg : ∑' x, g x = 1 := by
    rw [tsum_eq_single 1 (fun x hx => if_neg hx)]
    simp [h1]
  have ht : Tendsto (fun S : Finset ι => ∑' x, sift (S.biUnion F) f x) atTop (𝓝 1) := by
    rw [← eg]
    apply tendsto_tsum_of_dominated_convergence hs.norm
    · intro x
      apply tendsto_const_nhds.congr'
      by_cases hx : x = 1
      · subst x
        filter_upwards with S
        have h : ∀ q ∈ S.biUnion F, ¬q ∣ 1 := by
          intro q hq
          obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hq
          exact (hp i q hqi).not_dvd_one
        simp only [sift, if_pos h, g, if_true]
      by_cases hz : x = 0
      · subst x
        filter_upwards with S
        simp [sift, g, h0]
      obtain ⟨i,q,hq,hxq⟩ := he x hz hx
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with S hS
      have h : ¬∀ a ∈ S.biUnion F, ¬a ∣ x :=
        fun h => h q (Finset.mem_biUnion.mpr ⟨i,hS (Finset.mem_singleton_self _),hq⟩) hxq
      simp only [sift, if_neg h, g, if_neg hx]
    · filter_upwards with S x
      unfold sift
      split <;> simp
  apply ht.congr
  intro S
  have hdis : (↑S : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun {q} hq hq' => hij (hd i j q hq hq')
  rw [sift_sum f hs hm, Finset.prod_biUnion hdis]
  intro q hq
  obtain ⟨i,_,hqi⟩ := Finset.mem_biUnion.mp hq
  exact hp i q hqi

def zQ (s : ℝ) : ℝ := ∑' n : ℕ, (n:ℝ)^(-s)

theorem zQ_eq {s : ℝ} (hs : 1 < s) : (zQ s : ℂ) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), zQ, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Real.rpow_neg (by positivity), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity),
    Complex.ofReal_natCast, one_div]

theorem zQ_pos {s : ℝ} (hs : 1 < s) : 0 < zQ s := by
  have h := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  exact h.tsum_pos (fun i => by positivity) 1 (by simp)

theorem sieveQ {s : ℝ} (hs : 1 < s) :
    Tendsto (fun S : Finset Nat.Primes => (∏ p ∈ S, (1 - (p.val:ℝ)^(-s))) * zQ s)
      atTop (𝓝 1) := by
  have h := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  simpa only [Finset.prod_singleton, zQ] using sift_limit _ h
    (by intros; rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)])
    (by simp) (by simp [Real.zero_rpow (show -s ≠ 0 by linarith)])
    (fun p : Nat.Primes => ({p.val} : Finset ℕ))
    (by simp [← Nat.prime_iff]; exact fun p => p.property) (by simp; exact fun _ _ h => Subtype.ext h)
    (by
      intro x _ hx
      obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hx
      exact ⟨⟨p,hp⟩,p,Finset.mem_singleton_self _,hpx⟩)

end
end Gauss.Cubic
