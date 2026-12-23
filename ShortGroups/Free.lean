import ShortGroups.ShortFamily
import ShortGroups.Tietze
import Mathlib.Tactic.Ring

/-!
The presentation on monomials of degree at most two, counted in signed
letters. The extra symbol names the identity, so the zero input of a
circuit has a name even before the first gate. A pair of symbols for
which a relation does not apply contributes an empty word.
-/
namespace ShortGroups.Paper
noncomputable section

open Steinberg

variable {A G : Type} [Group G]

local notation "R" => FreeAlgebra (ZMod 2) A

namespace Short

abbrev Code (A : Type) := Root 5 × ShortWord A
abbrev Name (A : Type) := Code A ⊕ Unit
abbrev Index (A : Type) := Name A ⊕ (Code A × Code A) ⊕ (Code A × Code A)

def comm (a b : Name A) : Word (Name A) :=
  [(a,true),(b,true),(a,false),(b,false)]

def mult (a b c : Name A) : Word (Name A) :=
  [(a,true),(b,true),(a,false),(b,false),(c,false)]

theorem comm_ok (g : Name A → G) (a b : Name A) :
    value g (comm a b) = 1 ↔ g a * g b = g b * g a := by
  rw [← mul_inv_eq_one (a := g a * g b)]
  simp only [value,comm,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    cond_true,cond_false,mul_one,mul_inv_rev,mul_assoc]

theorem mult_ok (g : Name A → G) (a b c : Name A) :
    value g (mult a b c) = 1 ↔ g a * g b = g c * (g b * g a) := by
  rw [← mul_inv_eq_one (a := g a * g b)]
  simp only [value,mult,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    cond_true,cond_false,mul_one,mul_inv_rev,mul_assoc]

def rel : Index A → Word (Name A)
  | .inl (.inr _) => [(.inr (),true)]
  | .inl (.inl a) => [(.inl a,true),(.inl a,true)]
  | .inr (.inl (a,b)) =>
    if a.1.col ≠ b.1.row ∧ a.1.row ≠ b.1.col then comm (.inl a) (.inl b) else []
  | .inr (.inr (a,b)) =>
    if h : a.1.col = b.1.row ∧ a.1.row ≠ b.1.col ∧ a.2.val.length + b.2.val.length ≤ 2
    then mult (.inl a) (.inl b) (.inl (⟨a.1.row,b.1.col,h.2.1⟩,
      ⟨a.2.val ++ b.2.val,by rw [List.length_append]; exact h.2.2⟩))
    else []

theorem length_rel (i : Index A) : (rel i).length ≤ 5 := by
  rcases i with (a|_) | (⟨a,b⟩ | ⟨a,b⟩)
  · simp [rel]
  · simp [rel]
  · rw [rel]; split <;> simp [comm]
  · rw [rel]; split <;> simp [mult]

/-- Reading the displayed relations in a target group gives the short family. -/
def read (g : Name A → G) (ok : ∀ i, value g (rel i) = 1) :
    ShortFamily A G where
  x p w := g (.inl (p,w))
  square p u := by simpa [rel,value] using ok (.inl (.inl (p,u)))
  commute p q h₁ h₂ u v := by
    have e := ok (.inr (.inl ((p,u),(q,v))))
    rw [rel,if_pos ⟨h₁,h₂⟩,comm_ok] at e
    exact e
  prod i j k ij jk ik u v h := by
    have e := ok (.inr (.inr ((⟨i,j,ij⟩,u),(⟨j,k,jk⟩,v))))
    rw [rel,dif_pos ⟨rfl,ik,h⟩,mult_ok] at e
    exact e

def symbol : Name A → St 5 R
  | .inl (p,w) => (roots 5 R).x p (monomial w)
  | .inr _ => 1

private theorem double (a : R) : a + a = 0 := by
  have h := congrArg (algebraMap (ZMod 2) R) (show (1 : ZMod 2) + 1 = 0 by decide)
  rw [map_add,map_one,map_zero] at h
  rw [← one_mul a,← add_mul,h,zero_mul]

theorem valid (i : Index A) : value symbol (rel i) = 1 := by
  rcases i with (⟨p,u⟩|_) | (⟨⟨p,u⟩,⟨q,v⟩⟩ | ⟨⟨⟨i,j,ij⟩,u⟩,⟨⟨l,k,lk⟩,v⟩⟩)
  · simp only [rel,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      cond_true,mul_one,symbol]
    rw [← Family.add,double,Family.at_zero]
  · simp [rel,value,symbol]
  · rw [rel]
    split
    next h => exact (comm_ok _ _ _).mpr ((roots 5 R).commute p q h.1 h.2 _ _)
    · rfl
  · rw [rel]
    split
    next h =>
      have e : j = l := h.1
      subst l
      rw [mult_ok]
      simpa only [symbol,monomial,List.map_append,List.prod_append] using
        (roots 5 R).prod i j k ij lk h.2.1 (monomial u) (monomial v)
    · rfl

theorem present
    (extend : ∀ {D : Type} [Group D] (f : ShortFamily A D),
      ∃ g : Family 5 R D, ∀ p w, g.x p (monomial w) = f.x p w)
    (determine : ∀ {D : Type} [Group D] {φ ψ : St 5 R →* D},
      (∀ p w, φ ((roots 5 R).x p (monomial w)) = ψ ((roots 5 R).x p (monomial w))) →
      φ = ψ) : Sheet (symbol (A := A)) rel where
  valid := valid
  lift g ok := by
    obtain ⟨f,h⟩ := extend (read g ok)
    refine ⟨f.lift,?_⟩
    rintro (⟨p,w⟩|u)
    · rw [symbol,Family.lift_x]; exact h p w
    · cases u
      rw [symbol,map_one]
      simpa [rel,value] using (ok (.inl (.inr ()))).symm
  unique φ ψ h := determine (fun p w => h (.inl (p,w)))

def word : Unit ⊕ A ⊕ (A × A) → ShortWord A
  | .inl _ => ⟨[],by simp⟩
  | .inr (.inl a) => ⟨[a],by simp⟩
  | .inr (.inr (a,b)) => ⟨[a,b],by simp⟩

theorem word_onto : Function.Surjective (word (A := A)) := by
  rintro ⟨(_|⟨a,(_|⟨b,(_|⟨c,t⟩)⟩)⟩),h⟩
  · exact ⟨.inl (),rfl⟩
  · exact ⟨.inr (.inl a),rfl⟩
  · exact ⟨.inr (.inr (a,b)),rfl⟩
  · simp at h

private theorem numeric {d y : ℕ} (hy : y ≤ 20 * (1 + d)^2) :
    (y + 1 + (y * y + y * y)) * 5 ≤ 20000 * (1 + d)^4 := by
  have h₁ : 1 ≤ (1+d)^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (1+d)^2 ≤ (1+d)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : y * y ≤ 400 * (1+d)^4 :=
    (Nat.mul_le_mul hy hy).trans (by ring_nf; exact le_rfl)
  omega

variable [Fintype A]

theorem budget [Fintype (ShortWord A)] :
    Fits (rel (A := A)) (20000 * (1 + Fintype.card A)^4) := by
  have hw : Fintype.card (ShortWord A) ≤ (1 + Fintype.card A)^2 := by
    apply (Fintype.card_le_of_surjective word word_onto).trans
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod]
    ring_nf
    omega
  have hc : Fintype.card (Code A) ≤ 20 * (1 + Fintype.card A)^2 := by
    unfold Code
    rw [Fintype.card_prod,root_count]
    exact Nat.mul_le_mul_left 20 hw
  have hi : Fintype.card (Index A) * 5 ≤ 20000 * (1 + Fintype.card A)^4 := by
    simpa only [Index,Name,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod]
      using numeric hc
  constructor
  · have hn : Fintype.card (Name A) ≤ Fintype.card (Index A) := by
      simp only [Index,Name,Fintype.card_sum]
      exact Nat.le_add_right _ _
    omega
  · omega
  · apply le_trans (Finset.sum_le_card_nsmul _ _ 5 (fun i _ => length_rel i))
    simpa only [Finset.card_univ, smul_eq_mul] using hi

end Short

/-- All input roots have names in a bounded presentation of the free algebra's
Steinberg group, provided short families extend and determine homomorphisms. -/
theorem free [Fintype A]
    (extend : ∀ {D : Type} [Group D] (f : ShortFamily A D),
      ∃ g : Family 5 R D, ∀ p w, g.x p (monomial w) = f.x p w)
    (determine : ∀ {D : Type} [Group D] {φ ψ : St 5 R →* D},
      (∀ p w, φ ((roots 5 R).x p (monomial w)) = ψ ((roots 5 R).x p (monomial w))) →
      φ = ψ) :
    HasNames (20000 * (1 + Fintype.card A)^4)
      ((roots 5 R).wire '' ({0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2) (X := A)))) := by
  classical
  letI : Fintype (ShortWord A) := Fintype.ofSurjective Short.word Short.word_onto
  refine ⟨Short.Name A,Short.Index A,inferInstance,inferInstance,_,_,
    Short.present extend determine,Short.budget,?_⟩
  rintro _ ⟨x, hx, rfl⟩ p
  rcases hx with (hx|⟨a,rfl⟩)
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨.inr (),((roots 5 R).at_zero p).symm⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨.inl (p,⟨[],by simp⟩),rfl⟩
  · exact ⟨.inl (p,⟨[a],by simp⟩),by simp [Short.symbol,monomial,Family.wire]⟩

end
end ShortGroups.Paper
