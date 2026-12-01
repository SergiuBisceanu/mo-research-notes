import Mathlib

/-! A uniform supply of denominators whose reduced residue classes occupy
at least half a complete block. The prime-square estimate is elementary. -/
namespace MOResearchNotes.ParabolaDenominators
open Finset
open scoped Classical

private def weight (n : ℕ) : ℚ := if n.Prime then 1/(n:ℚ)^2 else 0

private theorem wpos (n : ℕ) : 0 ≤ weight n := by unfold weight;split <;> positivity

private theorem prime_pair (k : ℕ) (hk : 3≤k) :
    (∑ p ∈ range (2*k+2), weight p) ≤ 49/100-1/(4*((k:ℚ)+1)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [show 2*3+2=8 by decide,weight,Finset.sum_range_succ]
  | succ k hk ih =>
    rw [show 2*(k+1)+2=(2*k+2+1)+1 by omega,sum_range_succ,sum_range_succ]
    have even : ¬(2*k+2).Prime := by
      intro h
      have hd : 2 ∣ 2*k+2 := ⟨k+1,by omega⟩
      rcases (Nat.dvd_prime h).mp hd with h|h <;> omega
    have old : weight (2*k+2)=0 := by simp [weight,even]
    rw [old,add_zero]
    have next : weight (2*k+2+1)≤1/((2:ℚ)*k+3)^2 := by
      unfold weight
      split
      · push_cast;ring_nf; rfl
      · positivity
    push_cast
    have h₁ : 0<(k:ℚ)+1 := by positivity
    have h₂ : 0<(k:ℚ)+1+1 := by positivity
    have h₃ : 0<(2:ℚ)*k+3 := by positivity
    have step : 1/((2:ℚ)*k+3)^2 ≤ 1/(4*((k:ℚ)+1))-1/(4*((k:ℚ)+1+1)) := by
      field_simp
      nlinarith
    linarith

/-- The bound is uniform at every finite cutoff; no evaluation of ζ(2) is needed. -/
theorem prime_square_sum (Q : ℕ) :
    (∑ p ∈ (Ioc 0 Q).filter Nat.Prime, (1:ℚ)/(p:ℚ)^2) ≤ 49/100 := by
  have H := prime_pair (Q+3) (by omega)
  calc _ = ∑ p ∈ Ioc 0 Q, weight p := by simp [weight,sum_filter]
       _ ≤ ∑ p ∈ range (2*(Q+3)+2), weight p :=
          sum_le_sum_of_subset_of_nonneg (by intro i hi;have := (mem_Ioc.mp hi).2;apply mem_range.mpr;omega)
            (fun i _ _ => wpos i)
       _ ≤ _ := by linarith [show (0:ℚ)≤1/(4*((Q+3:ℕ)+1:ℚ)) by positivity]

private theorem union_bound (S : Finset ℕ) (hp : ∀ p ∈ S, 1 ≤ p) :
    1-∏ p ∈ S, (1-(p:ℚ)⁻¹) ≤ ∑ p ∈ S, (p:ℚ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha]
    have hS : ∀ p ∈ S, 1≤p := fun p h => hp p (mem_insert_of_mem h)
    have h₁ := ih hS
    have hp' : (∏ p ∈ S, (1-(p:ℚ)⁻¹)) ≤ 1 := prod_le_one (fun p h => by
      have e : (1:ℚ)≤p := by exact_mod_cast hS p h
      have h := (inv_le_one₀ (by linarith : 0<(p:ℚ))).mpr e
      linarith) (fun p _ => sub_le_self _ (by positivity))
    have h₃ := mul_le_mul_of_nonneg_left hp' (show (0:ℚ)≤(a:ℚ)⁻¹ by positivity)
    linarith

/-- At least two percent of the denominators are good, for every cutoff. -/
theorem good_denominators (Q : ℕ) :
    (Q:ℚ)/50 ≤ ((Ioc 0 Q).filter fun q => q≤2*q.totient).card := by
  let D := Ioc 0 Q
  let P := D.filter Nat.Prime
  let bad := D.filter (fun q => 2*q.totient<q)
  let good := D.filter (fun q => q≤2*q.totient)
  let f (q:ℕ) := (1:ℚ)-(q.totient:ℚ)/q
  have hpos (q) (hq : q∈D) : (0:ℚ)<q := by exact_mod_cast (mem_Ioc.mp hq).1
  have hbound (q) (hq : q∈D) : f q ≤ ∑ p ∈ P, if p ∣ q then (p:ℚ)⁻¹ else 0 := by
    have hn := hpos q hq
    have he : f q = 1-∏ p ∈ q.primeFactors, (1-(p:ℚ)⁻¹) := by
      dsimp [f];rw [Nat.totient_eq_mul_prod_factors];field_simp
    rw [he,←sum_filter]
    apply (union_bound q.primeFactors (fun p hp => Nat.pos_of_mem_primeFactors hp)).trans
    apply sum_le_sum_of_subset_of_nonneg _ (by intros;positivity)
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,(Nat.le_of_dvd (mem_Ioc.mp hq).1 pd).trans (mem_Ioc.mp hq).2⟩,pp⟩,pd⟩
  have total : ∑ q ∈ D, f q ≤ Q*(49/100:ℚ) := by
    apply (sum_le_sum hbound).trans
    rw [sum_comm]
    calc _ ≤ ∑ p ∈ P, (Q:ℚ)*(1/(p:ℚ)^2) := by
             apply sum_le_sum
             intro p hp
             rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
             have pp := (mem_filter.mp hp).2
             have hp₀ : (0:ℚ)<p := by exact_mod_cast pp.pos
             have hv : ((Q/p:ℕ):ℚ)*p ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q p
             field_simp
             nlinarith [mul_le_mul_of_nonneg_right hv hp₀.le]
         _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (prime_square_sum Q) (by positivity)
  have lower : (bad.card:ℚ)/2 ≤ ∑ q ∈ D, f q := by
    calc _ = ∑ _q ∈ bad, (1/2:ℚ) := by simp;ring
         _ ≤ ∑ q ∈ bad, f q := by
          apply sum_le_sum
          intro q hq
          obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
          have hp := hpos q h₁
          have ht : 2*(q.totient:ℚ)<q := by exact_mod_cast h₂
          dsimp [f]
          rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,div_le_iff₀ hp]
          linarith
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ => by
           have h := Nat.totient_le q
           have hh : (q.totient:ℚ)≤q := by exact_mod_cast h
           dsimp [f];rw [sub_nonneg,div_le_iff₀ (hpos q hq)];linarith)
  have hcard : good.card+bad.card=Q := by
    have h := filter_card_add_filter_neg_card_eq_card (s:=D) (fun q => q≤2*q.totient)
    simpa [D,good,bad,not_le] using h
  change _ ≤ (good.card:ℚ)
  have HC : (good.card:ℚ)+bad.card=Q := by exact_mod_cast hcard
  linarith

end MOResearchNotes.ParabolaDenominators
