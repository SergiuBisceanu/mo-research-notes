import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Ring.Defs

/-!
Input to the algebraic step of the embedding argument. We only need
a machine recognizing *defining relators*. Its monoid need not solve
the word problem. One model with isolated initial words is enough.
-/

namespace ShortGroups.Higman

def tailWord {X A M : Type} [Monoid M] (g : A → M) (letter : X → A)
    (B : List A) (w : List X) : M :=
  (w.map (g ∘ letter)).prod * (B.map g).prod

structure Device (H X A : Type) [Group H] where
  eval : X → H
  bar : X → X
  inv : ∀ x, eval (bar x) = (eval x)⁻¹
  accept : List X → Prop
  L : List A
  B : List A
  letter : X → A
  rewrites : Set (List A × List A)
  zeros : Set (List A)
  frew : rewrites.Finite
  fzero : zeros.Finite
  /-- A finite derivation to zero for each recognized relator. -/
  complete : ∀ (D : Type) [Ring D] (g : A → D),
    (∀ u v, (u,v) ∈ rewrites → (u.map g).prod = (v.map g).prod) →
    (∀ u ∈ zeros, (u.map g).prod = 0) →
    ∀ w, accept w → (L.map g).prod * tailWord g letter B w = 0
  /-- A separating model of these same relations. -/
  M : Type
  [mon : MonoidWithZero M]
  gen : A → M
  rew : ∀ u v, (u,v) ∈ rewrites → (u.map gen).prod = (v.map gen).prod
  kill : ∀ u ∈ zeros, (u.map gen).prod = 0
  tail_ne : ∀ w, tailWord gen letter B w ≠ 0
  tail_inj : Function.Injective (tailWord gen letter B)
  peel : ∀ x m w, gen (letter x) * m = tailWord gen letter B w →
    ∃ u, w = x::u ∧ m = tailWord gen letter B u
  isolate : ∀ m w, (L.map gen).prod * m = (L.map gen).prod * tailWord gen letter B w →
    (L.map gen).prod * m ≠ 0 → m = tailWord gen letter B w
  sound : ∀ w, (L.map gen).prod * tailWord gen letter B w = 0 → (w.map eval).prod = 1

attribute [instance] Device.mon

end ShortGroups.Higman
