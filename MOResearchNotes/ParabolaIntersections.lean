import Mathlib

/-! Concurrent crossing chords on the integer parabola and the reduction to
de la Bretèche's equal-sums/equal-products count. -/
namespace MOResearchNotes.ParabolaIntersections

def chord {R : Type*} [CommRing R] (s t x : R) : R := (s + t) * x - s * t

theorem integerSlice (m a b : ℤ) : chord (m-a) (m+b) m = m^2+a*b := by
  unfold chord
  ring

theorem rationalSlice (s t p q : ℚ) (hq : q ≠ 0) :
    (q*s-p)*(q*t-p) = p^2-q^2*chord s t (p/q) := by
  unfold chord
  field_simp
  ring

structure Gaps where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
deriving DecidableEq

def Gaps.span (g : Gaps) : ℤ := g.a+g.b+g.c+g.d+g.e
def Gaps.Positive (g : Gaps) : Prop := 0<g.a ∧ 0<g.b ∧ 0<g.c ∧ 0<g.d ∧ 0<g.e

def Gaps.Concurrent (g : Gaps) : Prop :=
  ∃ x : ℚ, chord (R := ℚ) 0 (g.a+g.b+g.c : ℤ) x = chord (R := ℚ) g.a (g.span-g.e : ℤ) x ∧
    chord (R := ℚ) 0 (g.a+g.b+g.c : ℤ) x = chord (R := ℚ) (g.a+g.b : ℤ) g.span x

theorem concurrence_iff (g : Gaps) (hp : g.Positive) :
    g.Concurrent ↔ g.a*g.c*g.e = g.b*g.d*g.span := by
  rcases g with ⟨a,b,c,d,e⟩
  change 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e at hp
  rcases hp with ⟨ha,hb,hc,hd,he⟩
  simp only [Gaps.Concurrent, Gaps.span, chord, Int.cast_add, Int.cast_sub,
    zero_add, zero_mul, sub_zero]
  let L : ℚ := a+b+c+d+e
  change (∃ x : ℚ, _ ∧ _) ↔ _
  constructor
  · rintro ⟨x,h₁,h₂⟩
    have H₁ : ((a:ℚ)+d)*x = a*(L-e) := by dsimp [L]; linear_combination -h₁
    have H₂ : (L-c)*x = (a+b)*L := by dsimp [L]; linear_combination -h₂
    have h : (a:ℚ)*(L-e)*(L-c) = (a+b)*L*(a+d) := by rw [←H₁, ←H₂]; ring
    dsimp [L] at h
    exact_mod_cast (show (a:ℚ)*c*e = b*d*(a+b+c+d+e) by linear_combination h)
  · intro h
    have h' : (a:ℚ)*c*e = b*d*L := by dsimp [L]; exact_mod_cast h
    have hn : (a:ℚ)+d ≠ 0 := by exact_mod_cast (show a+d ≠ 0 by omega)
    refine ⟨a*(L-e)/(a+d), ?_, ?_⟩
    · dsimp [L]; field_simp; ring
    · dsimp [L] at h' ⊢; field_simp; linear_combination -h'

abbrev Triple := ℤ × ℤ × ℤ
def encode (g : Gaps) : Triple × Triple := ((g.a,g.c,g.e),(-g.b,-g.d,g.span))

theorem encode_injective : Function.Injective encode := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ heq
  simp only [encode, Prod.mk.injEq, neg_inj] at heq
  obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,_⟩ := heq
  rfl

def admissible (B : ℤ) (w : Triple × Triple) : Prop :=
  let (x,y,z) := w.1; let (u,v,t) := w.2
  x+y+z=u+v+t ∧ x*y*z=u*v*t ∧
  (∀ a ∈ [x,y,z,u,v,t], a ≠ 0 ∧ |a| ≤ B) ∧
  (∀ a ∈ [x,y,z], ∀ b ∈ [u,v,t], a ≠ b)

theorem encoded_admissible (g : Gaps) (hp : g.Positive) (hc : g.Concurrent)
    {B : ℤ} (hB : g.span ≤ B) : admissible B (encode g) := by
  have he := (concurrence_iff g hp).mp hc
  rcases hp with ⟨ha,hb,hc,hd,he'⟩
  simp [admissible, encode, Gaps.span, List.mem_cons, abs_le] at *
  refine ⟨by omega, by linear_combination he, ?_, ?_⟩ <;> repeat' constructor <;> omega

theorem pattern_count {S : Finset Gaps} {box : Finset (Triple × Triple)} {B : ℤ}
    (hS : ∀ g ∈ S, g.Positive ∧ g.Concurrent ∧ g.span ≤ B)
    (hbox : ∀ w, admissible B w → w ∈ box) : S.card ≤ box.card := by
  classical
  calc S.card = (S.image encode).card := (Finset.card_image_of_injective S encode_injective).symm
       _ ≤ box.card := Finset.card_le_card (by
          intro w hw
          obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hw
          exact hbox _ (encoded_admissible g (hS g hg).1 (hS g hg).2.1 (hS g hg).2.2))

/-- The actual ordered six endpoints before translating the parabola. -/
structure Endpoints where
  x₀ : ℕ
  x₁ : ℕ
  x₂ : ℕ
  x₃ : ℕ
  x₄ : ℕ
  x₅ : ℕ
deriving DecidableEq

def Endpoints.gaps (v : Endpoints) : Gaps :=
  ⟨(v.x₁:ℤ)-v.x₀, (v.x₂:ℤ)-v.x₁, (v.x₃:ℤ)-v.x₂, (v.x₄:ℤ)-v.x₃, (v.x₅:ℤ)-v.x₄⟩

def Endpoints.Ordered (v : Endpoints) : Prop :=
  v.x₀<v.x₁ ∧ v.x₁<v.x₂ ∧ v.x₂<v.x₃ ∧ v.x₃<v.x₄ ∧ v.x₄<v.x₅

def Endpoints.Concurrent (v : Endpoints) : Prop :=
  ∃ x : ℚ, chord (R := ℚ) v.x₀ v.x₃ x = chord (R := ℚ) v.x₁ v.x₄ x ∧
    chord (R := ℚ) v.x₀ v.x₃ x = chord (R := ℚ) v.x₂ v.x₅ x

theorem translate_concurrence (v : Endpoints) (hc : v.Concurrent) : v.gaps.Concurrent := by
  obtain ⟨x,h₁,h₂⟩ := hc
  refine ⟨x-v.x₀, ?_, ?_⟩ <;>
    simp only [chord, Endpoints.gaps, Gaps.span, Int.cast_add, Int.cast_sub, Int.cast_natCast] at * <;>
    first | linear_combination h₁ | linear_combination h₂

def placement (v : Endpoints) : ℕ × (Triple × Triple) := (v.x₀, encode v.gaps)

theorem placement_injective : Function.Injective placement := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ H
  obtain ⟨rfl,H⟩ := Prod.mk.inj H
  apply encode_injective at H
  simp only [Endpoints.gaps, Gaps.mk.injEq] at H
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := H
  have : b=h := by omega
  have : c=i := by omega
  have : d=j := by omega
  have : e=k := by omega
  have : f=l := by omega
  congr

/-- At most n translated copies of any admissible arithmetic pattern occur.
S may be the family of all ordered concurrent six-tuples in [0,n). -/
theorem six_point_count (n : ℕ) (S : Finset Endpoints) (box : Finset (Triple × Triple))
    (hS : ∀ v ∈ S, v.Ordered ∧ v.Concurrent ∧ v.x₅ < n)
    (hbox : ∀ w, admissible n w → w ∈ box) : S.card ≤ n*box.card := by
  classical
  calc S.card = (S.image placement).card := (Finset.card_image_of_injective S placement_injective).symm
       _ ≤ ((Finset.range n) ×ˢ box).card := Finset.card_le_card (by
         intro w hw
         obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
         obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hc,hn⟩ := hS v hv
         apply Finset.mem_product.mpr
         refine ⟨Finset.mem_range.mpr (by dsimp [placement]; omega), hbox _ ?_⟩
         refine encoded_admissible v.gaps ?_ (translate_concurrence v hc) ?_
         · simp only [Gaps.Positive, Endpoints.gaps]
           omega
         · simp only [Gaps.span, Endpoints.gaps]
           omega)
       _ = _ := by simp

private theorem choose_two_large (r : ℕ) (hr : 2 ≤ r) : r ≤ 2*r.choose 2 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [Nat.choose_succ_succ']; simp only [Nat.choose_one_right]; omega

theorem loss_le_twice_triples (r : ℕ) (hr : 2 ≤ r) : r.choose 2 ≤ 1+2*r.choose 3 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
    simp only [Nat.choose_one_right]
    norm_num at *
    have := choose_two_large n hn
    omega

/-- Finite incidence accounting. The inputs separate double counting the pairs,
encoding each triple with its first endpoint, and the external arithmetic count. -/
theorem deficit_bound {ι : Type*} (P : Finset ι) (r : ι → ℕ) (n C : ℕ)
    (hr : ∀ p ∈ P, 2 ≤ r p) (hpair : (∑ p ∈ P, (r p).choose 2) = n.choose 4)
    (htriple : (∑ p ∈ P, (r p).choose 3) ≤ n*C) :
    n.choose 4 - P.card ≤ 2*n*C := by
  have h := Finset.sum_le_sum (s := P) (fun p hp => loss_le_twice_triples (r p) (hr p hp))
  rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  change n.choose 4 ≤ P.card + 2 * ∑ p ∈ P, (r p).choose 3 at h
  rw [Nat.mul_assoc]
  omega

/-- The geometric input identifies triples at intersection points with ordered
six-tuples. The arithmetic box can subsequently be bounded by Corollary 1.4
of de la Bretèche. -/
theorem parabola_deficit {ι : Type*} (P : Finset ι) (r : ι → ℕ) (n : ℕ)
    (S : Finset Endpoints) (box : Finset (Triple × Triple))
    (hr : ∀ p ∈ P, 2 ≤ r p) (hpair : (∑ p ∈ P, (r p).choose 2) = n.choose 4)
    (htriple : (∑ p ∈ P, (r p).choose 3) = S.card)
    (hS : ∀ v ∈ S, v.Ordered ∧ v.Concurrent ∧ v.x₅ < n)
    (hbox : ∀ w, admissible n w → w ∈ box) :
    n.choose 4-P.card ≤ 2*n*box.card := by
  apply deficit_bound P r n box.card hr hpair
  rw [htriple]
  exact six_point_count n S box hS hbox

end MOResearchNotes.ParabolaIntersections
