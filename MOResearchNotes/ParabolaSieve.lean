import Mathlib
import MOResearchNotes.ParabolaIncidence

/-! # An elementary denominator sieve for crossing parabola chords

For the three successive gaps `a,b,c`, the reduced crossing abscissa has
denominator `(a+c)/gcd (a+c) (a*b)`. A short gap sum or a large common
divisor costs at most a constant times `n³/L` triples. -/
namespace MOResearchNotes.ParabolaSieve
open Finset

abbrev Gap := ℕ × ℕ × ℕ

def box (n : ℕ) : Finset Gap := Icc 1 n ×ˢ (Icc 1 n ×ˢ Icc 1 n)

def Bad (n L : ℕ) (g : Gap) : Prop :=
  (g.1+g.2.2)*L < n ∨ L < Nat.gcd g.1 g.2.2 ∨ L < Nat.gcd (g.1+g.2.2) g.2.1

instance (n L : ℕ) (g : Gap) : Decidable (Bad n L g) := by unfold Bad; infer_instance

def badGaps (n L : ℕ) := (box n).filter (Bad n L)

def denominator (g : Gap) := (g.1+g.2.2) / Nat.gcd (g.1+g.2.2) (g.1*g.2.1)

/-- The product estimate is valid with arbitrary common prime powers. -/
theorem gcd_product_le (d a b : ℕ) (hd : 0 < d) :
    Nat.gcd d (a*b) ≤ Nat.gcd d a * Nat.gcd d b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_pos_of_pos_left _ hd))
    (gcd_mul_dvd_mul_gcd d a b)

theorem good_denominator {n L : ℕ} {g : Gap} (h : g ∈ box n) (good : ¬ Bad n L g) :
    Nat.gcd (g.1+g.2.2) (g.1*g.2.1) ≤ L^2 ∧ n ≤ L^3 * denominator g := by
  obtain ⟨a,b,c⟩ := g
  simp only [box,mem_product,mem_Icc] at h
  simp only [Bad,not_or,not_lt] at good
  have hd : 0 < a+c := by omega
  have hg := gcd_product_le (a+c) a b hd
  have hc : Nat.gcd (a+c) a = Nat.gcd a c := by rw [Nat.add_comm a c,Nat.gcd_add_self_left,Nat.gcd_comm]
  rw [hc] at hg
  have hg' := hg.trans (Nat.mul_le_mul good.2.1 good.2.2)
  change Nat.gcd (a+c) (a*b) ≤ L^2 ∧ n ≤ L^3 * ((a+c)/Nat.gcd (a+c) (a*b))
  constructor
  · simpa [pow_two] using hg'
  · calc n ≤ (a+c)*L := good.1
         _ = ((a+c)/Nat.gcd (a+c) (a*b)) * Nat.gcd (a+c) (a*b) * L := by
              rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
         _ ≤ ((a+c)/Nat.gcd (a+c) (a*b)) * (L*L) * L := by gcongr
         _ = _ := by ring

/-- The arithmetic denominator is the reduced denominator of the actual
crossing, after any integer translation of the four endpoints. -/
theorem crossing_denominator (t a b c : ℕ) (hd : 0 < a+c) :
    (ParabolaIncidence.crossing t (t+a) (t+a+b) (t+a+b+c)).1.den = denominator (a,b,c) := by
  have hd' : (a:ℚ)+c ≠ 0 := by exact_mod_cast hd.ne'
  have X : (ParabolaIncidence.crossing t (t+a) (t+a+b) (t+a+b+c)).1 =
      ((t+a:ℕ):ℚ) + ((a*b:ℕ):ℚ)/(a+c:ℕ) := by
    simp only [ParabolaIncidence.crossing,Nat.cast_add,Nat.cast_mul]
    rw [show (t:ℚ)+a+(t+a+b+c)-t-(t+a+b) = a+c by ring]
    field_simp
    ring
  rw [X,Rat.natCast_add_den]
  have F (A D : ℕ) (hD : D ≠ 0) : ((A:ℚ)/D).den = D/Nat.gcd D A := by
    have H := Rat.den_divInt (A:ℤ) (D:ℤ)
    simpa [Rat.divInt_eq_div,hD] using H
  exact F _ _ hd.ne'

/-- Positive coordinates prevent a row of zero multiples from polluting
the tail estimate. -/
def highPairs (u v L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 u ×ˢ Icc 1 v).filter (fun w : ℕ × ℕ => L < Nat.gcd w.1 w.2)

private def multiples (n d : ℕ) := (Icc 1 (n/d)).image (fun x => d*x)

private theorem mem_multiples {x n d : ℕ} (hx : 0 < x) (hxn : x ≤ n) (hd : 0 < d)
    (divides : d ∣ x) : x ∈ multiples n d := by
  rcases divides with ⟨k,rfl⟩
  apply mem_image.mpr
  refine ⟨k,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · apply Nat.pos_of_ne_zero; rintro rfl; simp at hx
  · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hxn)

private theorem multiples_card (n d : ℕ) : (multiples n d).card ≤ n/d := by
  calc (multiples n d).card ≤ (Icc 1 (n/d)).card := card_image_le
       _ = _ := by simp

private theorem highPairs_sum (u v L : ℕ) :
    (highPairs u v L).card ≤ ∑ j ∈ range v, (u/(L+j+1))*(v/(L+j+1)) := by
  let S (j : ℕ) := multiples u (L+j+1) ×ˢ multiples v (L+j+1)
  have incl : highPairs u v L ⊆ (range v).biUnion S := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hg⟩ := mem_filter.mp h
    obtain ⟨⟨hx,hxu⟩,hy,hyv⟩ := (show (1≤x ∧ x≤u) ∧ (1≤y ∧ y≤v) by
      simpa only [mem_product,mem_Icc] using hm)
    let d := Nat.gcd x y
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
    have hv : d ≤ v := (Nat.gcd_le_right _ hy).trans hyv
    have hh : L < d := hg
    refine mem_biUnion.mpr ⟨d-L-1,mem_range.mpr (by omega),?_⟩
    change (x,y) ∈ multiples u (L+(d-L-1)+1) ×ˢ multiples v (L+(d-L-1)+1)
    rw [show L+(d-L-1)+1 = d by omega]
    exact mem_product.mpr ⟨mem_multiples hx hxu hd (Nat.gcd_dvd_left _ _),
      mem_multiples hy hyv hd (Nat.gcd_dvd_right _ _)⟩
  calc (highPairs u v L).card ≤ ((range v).biUnion S).card := card_le_card incl
       _ ≤ ∑ j ∈ range v, (S j).card := card_biUnion_le
       _ ≤ _ := sum_le_sum fun j _ => by
        dsimp [S]
        rw [card_product]
        exact Nat.mul_le_mul (multiples_card _ _) (multiples_card _ _)

private theorem telescoping (L v : ℕ) :
    (∑ j ∈ range v, ((1:ℚ)/(L+j)-1/(L+j+1))) = 1/(L:ℚ)-1/(L+v) := by
  induction v with
  | zero => simp
  | succ v ih => rw [sum_range_succ,ih]; push_cast; ring

/-- A rectangle of positive pairs has at most uv/L pairs with gcd greater
than L. The proof sums rectangles of multiples over all possible divisors. -/
theorem highPairs_bound (u v L : ℕ) (hL : 0 < L) :
    (highPairs u v L).card * L ≤ u*v := by
  have term (j : ℕ) :
      (((u/(L+j+1))*(v/(L+j+1)) : ℕ) : ℚ) ≤
        (u*v:ℚ)*(1/(L+j)-1/(L+j+1)) := by
    push_cast
    let x : ℚ := L+j
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : 0 < x+1 := by linarith
    have h₁ := (Nat.cast_div_le (α := ℚ) (m := u) (n := L+j+1))
    have h₂ := (Nat.cast_div_le (α := ℚ) (m := v) (n := L+j+1))
    push_cast at h₁ h₂
    calc _ ≤ (u/(x+1):ℚ)*(v/(x+1):ℚ) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
         _ = (u*v:ℚ)/((x+1)*(x+1)) := div_mul_div_comm _ _ _ _
         _ ≤ (u*v:ℚ)/(x*(x+1)) := by
           apply div_le_div_of_nonneg_left (by positivity) (mul_pos hx hx')
           gcongr
           linarith
         _ = (u*v:ℚ)*(1/x-1/(x+1)) := by field_simp; ring
  have h := highPairs_sum u v L
  have hh : ((highPairs u v L).card : ℚ) ≤
      ∑ j ∈ range v, (((u/(L+j+1))*(v/(L+j+1)):ℕ):ℚ) := by exact_mod_cast h
  have h' := hh.trans (sum_le_sum (fun j _ => term j))
  rw [←mul_sum,telescoping] at h'
  have hm : ((highPairs u v L).card : ℚ) ≤ (u*v:ℚ)/(L:ℚ) := by
    rw [div_eq_mul_inv]
    calc _ ≤ (u*v:ℚ)*(1/L-1/(L+v)) := h'
         _ ≤ _ := by gcongr; simp; positivity
  have final := (le_div_iff₀ (by exact_mod_cast hL : (0:ℚ)<L)).mp hm
  exact_mod_cast final

theorem badGaps_bound (n L : ℕ) (hL : 0 < L) :
    (badGaps n L).card * L ≤ 4*n^3 := by
  let small : Finset Gap := Icc 1 (n/L) ×ˢ (Icc 1 n ×ˢ Icc 1 n)
  let ac : Finset Gap := ((highPairs n n L) ×ˢ Icc 1 n).image
    (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.2,z.1.2))
  let db : Finset Gap := ((highPairs (2*n) n L) ×ˢ Icc 1 n).image
    (fun z : (ℕ × ℕ) × ℕ => (z.2,z.1.2,z.1.1-z.2))
  have sub : badGaps n L ⊆ (small ∪ ac) ∪ db := by
    rintro ⟨a,b,c⟩ h
    obtain ⟨hbox,hbad⟩ := mem_filter.mp h
    obtain ⟨⟨ha,han⟩,⟨hb,hbn⟩,hc,hcn⟩ :=
      (show (1≤a ∧ a≤n) ∧ (1≤b ∧ b≤n) ∧ (1≤c ∧ c≤n) by simpa [box] using hbox)
    simp only [mem_union]
    rcases hbad with hs|hac|hdb
    · left; left
      have haL : a*L ≤ n := (Nat.mul_le_mul_right L (Nat.le_add_right a c)).trans (Nat.le_of_lt hs)
      simp [small,ha,(Nat.le_div_iff_mul_le hL).mpr haL,hb,hbn,hc,hcn]
    · left; right
      exact mem_image.mpr ⟨((a,c),b),by simp [highPairs,ha,han,hc,hcn,hb,hbn,hac],rfl⟩
    · right
      refine mem_image.mpr ⟨((a+c,b),a),?_,by simp⟩
      simp [highPairs,ha,han,hb,hbn,hdb,show 1≤a+c by omega,show a+c≤2*n by omega]
  have h₁ : small.card = n/L * (n*n) := by simp [small]
  have h₂ : ac.card ≤ (highPairs n n L).card * n := by
    exact (card_image_le).trans_eq (by simp)
  have h₃ : db.card ≤ (highPairs (2*n) n L).card * n := by
    exact (card_image_le).trans_eq (by simp)
  have count := (card_le_card sub).trans (card_union_le _ _)
  have hU := card_union_le small ac
  have mains : (badGaps n L).card ≤ n/L * (n*n) + (highPairs n n L).card*n +
      (highPairs (2*n) n L).card*n := by omega
  calc (badGaps n L).card * L ≤ _ := Nat.mul_le_mul_right L mains
       _ = n/L*L*(n*n) + ((highPairs n n L).card*L)*n +
            ((highPairs (2*n) n L).card*L)*n := by ring
       _ ≤ n*(n*n) + (n*n)*n + ((2*n)*n)*n := by
         exact Nat.add_le_add (Nat.add_le_add
           (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
           (Nat.mul_le_mul_right _ (highPairs_bound _ _ _ hL)))
           (Nat.mul_le_mul_right _ (highPairs_bound _ _ _ hL))
       _ = 4*n^3 := by ring

end MOResearchNotes.ParabolaSieve
