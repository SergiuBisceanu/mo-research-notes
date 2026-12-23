import ShortGroups.Congruence
import ShortGroups.Balls

/-!
Two uses of the augmentation kernel. The transfer argument gives residual
finiteness and torsion. The size estimate in the halting case needs only
the positive-degree prefixes. The arithmetic work of printing the relators
and the transfer identities are explicit inputs to these results.
-/
namespace ShortGroups.Truncations
noncomputable section
open Steinberg.Congruence Search Search.Raw
open Nat.Partrec (Code)

/-- One augmented algebra and its finite quotients. -/
structure System where
  R : Type
  [ring : Ring R]
  [char : CharP R 2]
  f : R →+* ZMod 2
  Q : ℕ → Type
  [rings : ∀ i, Ring (Q i)]
  [fin : ∀ i, Finite (Q i)]
  π : ∀ i, R →+* Q i
  sep : ∀ a, (∀ i, π i a = 0) → a = 0
  nil : MatrixNil 12 f
  G : Type
  [group : Group G]
  laws : Transfers 12 f π G

attribute [instance] System.ring System.char System.rings System.fin System.group

namespace System

variable (S : System)
abbrev K := (change 12 S.f).ker

theorem finite_iff : Finite S.K ↔ Finite S.R := kernel_finite_iff S.f (by decide)
theorem two : IsPGroup 2 S.K := torsion S.laws S.nil
theorem rf : Balls.RF S.K := residual S.laws (by decide) S.sep

theorem quotient_power {H : Type} [Group H] [Finite H] (q : S.K →* H) (onto : Function.Surjective q) :
    ∃ k : ℕ, Nat.card H = 2^k := IsPGroup.iff_card.mp (S.two.of_surjective q onto)

theorem rf_two (x y : S.K) (h : x ≠ y) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (q : S.K →* H),
      (∃ k : ℕ, Nat.card H = 2^k) ∧ q x ≠ q y := by
  obtain ⟨H,gh,fh,q,hq⟩ := S.rf x y h
  refine ⟨q.range,inferInstance,inferInstance,q.rangeRestrict,?_,?_⟩
  · exact S.quotient_power _ q.rangeRestrict_surjective
  · exact fun he => hq (congrArg Subtype.val he)

theorem size {t n : ℕ} (p : SyntaxAt n) (hp : cost p ≤ n)
    (e : S.K ≃* groupOf p) (h : Finite S.R)
    (words : (Fin t → Bool) ↪ {a : S.R // S.f a = 0}) :
    2^t ≤ twoOrder n := by
  letI : Finite S.K := S.finite_iff.mpr h
  have b := kernel_bound (n := 12) ⟨0,1,by decide⟩ S.f words
  exact b.trans ((Nat.card_congr e.toEquiv).le.trans (two_le _ hp (S.two.of_equiv e)))

end System

/-- Only the finite relator list is required to vary computably. -/
def family (S : Code → System) (p : Code → Σ n, SyntaxAt n)
    (hp : Computable (fun c => view (p c).2))
    (iso : ∀ c, (S c).K ≃* groupOf (p c).2)
    (halt : ∀ c, Finite (S c).R ↔ (c.eval 0).Dom) : Balls.Family where
  pres := p
  print := hp
  residual := by
    intro c x y ne
    obtain ⟨H,g,f,q,hq⟩ := (S c).rf _ _ ((iso c).symm.injective.ne ne)
    exact ⟨H,g,f,q.comp (iso c).symm.toMonoidHom,hq⟩
  two c := (S c).two.of_equiv (iso c)
  switches c := by
    rw [← halt,← System.finite_iff]
    exact ⟨fun h => Finite.of_injective _ (iso c).injective,
           fun h => Finite.of_injective _ (iso c).symm.injective⟩

/-- The lower estimate is used only at lengths with a long halting program.
This avoids any cost assumption about short runs. -/
theorem lower (V : Machine) {m n h : ℕ} (long : h ≤ busy V m)
    (available : ∀ w : List Bool, w.length ≤ m → ∀ t ≥ h, V w = some t →
      ∃ (S : System) (p : SyntaxAt n), cost p ≤ n ∧ Nonempty (S.K ≃* groupOf p) ∧
        Finite S.R ∧ Nonempty ((Fin t → Bool) ↪ {a : S.R // S.f a = 0})) :
    2 ^ busy V m ≤ twoOrder n := by
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Tape m))
    Finset.univ_nonempty (fun p => (V (input p)).getD 0)
  rw [busy,hw] at long ⊢
  cases e : V (input w) with
  | none =>
    obtain ⟨k,hk⟩ := two_power n
    rw [hk]
    change 2^0 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) (Nat.zero_le k)
  | some t =>
    rw [e] at long
    have fit : (input w).length ≤ m := by simp [input]; omega
    obtain ⟨S,p,hp,⟨iso⟩,fin,⟨words⟩⟩ := available _ fit _ long e
    exact S.size p hp iso fin words

end
end ShortGroups.Truncations
