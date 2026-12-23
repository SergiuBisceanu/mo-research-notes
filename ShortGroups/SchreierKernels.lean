import ShortGroups.SchreierEffective
import ShortGroups.Truncations

/-!
Applying the same rewriting program throughout a family of presentations.
The generator images may use any fixed finite alphabet. For the augmentation
map they are elementary generators at 0 and 1.
-/

namespace ShortGroups
noncomputable section
open Search.Raw

namespace Schreier

variable {α β Q : Type} [Primcodable α] [Primcodable β] [Finite β] [Group Q] [Finite Q]

/-- Every coded collection of presentations with computable generator images
gives a computable collection of presentations for the kernels. -/
theorem compile (p : α → Σ n, SyntaxAt n) (hp : Computable (fun x => view (p x).2))
    (π : ∀ x, groupOf (p x).2 →* Q) (onto : ∀ x, Function.Surjective (π x))
    (decode : β → Q) (u : α → List β) (hu : Computable u)
    (correct : ∀ x, (u x).map decode = images (p x).2 (π x)) :
    ∃ k : α → Σ n, SyntaxAt n, Computable (fun x => view (k x).2) ∧
      ∀ x, Nonempty (groupOf (k x).2 ≃* (π x).ker) ∧
        cost (k x).2 ≤ (k x).1 ∧
        cost (k x).2 ≤ Nat.card Q * (cost (p x).2 + Nat.card Q - 1) ∧
        (k x).1 ≤ Nat.card Q * ((p x).2.1.val + (p x).2.2.1.val + cost (p x).2 + Nat.card Q) := by
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  have read : Primrec (List.map decode) := Primrec.list_map (g := fun _ => decode)
    Primrec.id ((Primrec.dom_finite decode).comp Primrec.snd)
  have out := Printer.rewrite_pr.to_comp.comp hp (read.to_comp.comp hu)
  choose m k hv hk using fun x => rewrite_spec (p x).2 (π x) (onto x)
  refine ⟨fun x => ⟨m x,k x⟩,out.of_eq ?_,?_⟩
  · intro x
    rw [correct]
    exact hv x
  · intro x
    simpa only [Nat.card_eq_fintype_card] using hk x

end Schreier

namespace Truncations
open Steinberg Steinberg.Congruence
open Nat.Partrec (Code)

theorem onto_scalars {R : Type} [Ring R] (f : R →+* ZMod 2) :
    Function.Surjective (change 12 f) := by
  intro g
  refine PresentedGroup.generated_by _ (change 12 f).range ?_ g
  rintro ⟨p,z⟩
  refine ⟨(roots 12 R).x p (z.val : R),?_⟩
  rw [change_x,map_natCast,ZMod.natCast_zmod_val]
  rfl

abbrev Scalars := St 12 (ZMod 2)

def reduction (S : System) {n : ℕ} (p : SyntaxAt n) (e : groupOf p ≃* St 12 S.R) :
    groupOf p →* Scalars :=
  (change 12 S.f).comp e.toMonoidHom

def identifies (S : System) {n : ℕ} (p : SyntaxAt n) (e : groupOf p ≃* St 12 S.R) :
    (reduction S p e).ker ≃* S.K where
  toFun x := ⟨e x.val,x.property⟩
  invFun x := ⟨e.symm x.val,by
    change change 12 S.f (e (e.symm x.val)) = 1
    rw [e.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (e.map_mul x.val y.val)

/-- It suffices to print the Steinberg presentations and the reductions
of their generators. No representatives in the kernel have to be supplied. -/
theorem kernel_family {β : Type} [Primcodable β] [Finite β]
    (S : Code → System) (p : Code → Σ n, SyntaxAt n)
    (hp : Computable (fun c => view (p c).2))
    (e : ∀ c, groupOf (p c).2 ≃* St 12 (S c).R)
    (decode : β → Scalars) (u : Code → List β) (hu : Computable u)
    (correct : ∀ c, (u c).map decode =
      Schreier.images (p c).2 (reduction (S c) (p c).2 (e c)))
    (halt : ∀ c, Finite (S c).R ↔ (c.eval 0).Dom) :
    ∃ A : Balls.Family, ∀ c, Nonempty ((S c).K ≃* groupOf (A.pres c).2) ∧
      A.length c ≤ (A.pres c).1 ∧
      A.length c ≤ Nat.card Scalars * (cost (p c).2 + Nat.card Scalars - 1) := by
  letI : Finite Scalars := finite_ring (by decide)
  let π := fun c => reduction (S c) (p c).2 (e c)
  have onto (c) : Function.Surjective (π c) :=
    (onto_scalars (S c).f).comp (e c).surjective
  obtain ⟨k,hk,h⟩ := Schreier.compile p hp π onto decode u hu correct
  let iso (c) := ((h c).1.some.trans (identifies (S c) (p c).2 (e c))).symm
  exact ⟨family S k hk iso halt,fun c => ⟨⟨iso c⟩,(h c).2.1,(h c).2.2.1⟩⟩

end Truncations
end
end ShortGroups
