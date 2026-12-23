import ShortGroups.RankTwelveCost

/-!
From a list of algebra equations to a presentation of the kernel of
reduction to the two-element field. The only compatibility to check
about the augmentation is that it kills the algebra generators.
-/

namespace ShortGroups.RankTwelve
noncomputable section
open Search.Raw Steinberg Steinberg.Congruence Truncations

variable {d n : ℕ} {s : Equations} {R : Type} [Ring R]

local instance : Fintype Scalars := by
  letI : Finite Scalars := finite_ring (by decide)
  exact Fintype.ofFinite _

def decode (a : Pair × Bool) : Scalars :=
  (roots 12 (ZMod 2)).x a.1 (if a.2 then 1 else 0)

def code (a : Pair × Bool) := (Fintype.equivFin Scalars (decode a)).val

def kernelOut (d : ℕ) (s : Equations) : Data :=
  Schreier.run Scalars (out d s) ((params d s).map code)

theorem kernelOut_pr : Primrec₂ kernelOut := by
  have hc : Primrec (List.map code) :=
    Primrec.list_map (g := fun _ => code) Primrec.id
      ((Primrec.dom_finite code).comp Primrec.snd)
  exact (Schreier.run_pr Scalars).comp out_pr (hc.comp params_pr)

/-- The map from the presented ring to R respects reduction to scalars. -/
def Augmented (e : RingOf d s ≃+* R) (f : R →+* ZMod 2) : Prop :=
  ∀ i : Fin d, f (e (proj d s (FreeAlgebra.ι (ZMod 2) i))) = 0

variable (e : RingOf d s ≃+* R) (f : R →+* ZMod 2) (ha : Augmented e f)

include ha in
theorem scalar_term (w : List ℕ) :
    f (e (proj d s (term d w))) = if w.length = 0 then 1 else 0 := by
  cases w with
  | nil => simp [term]
  | cons i w =>
    have h : f (e (proj d s (letter d i))) = 0 := by
      rw [letter]
      split
      next h => exact ha ⟨i,h⟩
      · simp
    simp [term,h]

theorem ringEquiv_x (p : Pair) (a : RingOf d s) :
    OrderProblem.steinbergEquiv 12 e ((roots 12 (RingOf d s)).x p a) =
      (roots 12 R).x p (e a) :=
  Family.lift_x ((roots 12 R).pull e.toRingHom) p a

include ha in
theorem marked (hs : Well d s) :
    ∃ a : groupOf (presentation d s) ≃* St 12 R,
      (params d s).map decode = Schreier.images (presentation d s)
        ((change 12 f).comp a.toMonoidHom) := by
  obtain ⟨b,hb⟩ := presentation_iso hs
  refine ⟨b.trans (OrderProblem.steinbergEquiv 12 e),?_⟩
  rw [params,List.map_map,Schreier.images]
  have aux {X Y : Type} (l : List X) (g : X → Y) : l.map g = List.ofFn (g ∘ l.get) := by
    rw [← List.map_ofFn,List.ofFn_get]
  rw [aux]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    MulEquiv.trans_apply,hb,readNames,symbols,ringEquiv_x,change_x,scalar_term e f ha,
    decode,decide_eq_true_eq]

def restrict (p : SyntaxAt n) (a : groupOf p ≃* St 12 R) :
    ((change 12 f).comp a.toMonoidHom).ker ≃* (change 12 f).ker where
  toFun x := ⟨a x.val,x.property⟩
  invFun x := ⟨a.symm x.val,by
    change change 12 f (a (a.symm x.val)) = 1
    rw [a.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (a.symm_apply_apply x.val)
  right_inv x := Subtype.ext (a.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (a.map_mul x.val y.val)

def ceiling (d : ℕ) (s : Equations) :=
  Nat.card Scalars * (3 * limit d s + Nat.card Scalars)

include ha in
/-- Uniform in the alphabet and the equations. The same polynomial
bound controls the number of generators, the number of relators and
the total length. -/
theorem kernelOut_spec (hs : Well d s) :
    ∃ (m : ℕ) (k : SyntaxAt m), kernelOut d s = view k ∧
      Nonempty ((change 12 f).ker ≃* groupOf k) ∧ cost k ≤ m ∧ m ≤ ceiling d s := by
  obtain ⟨a,ha'⟩ := marked e f ha hs
  let π := (change 12 f).comp a.toMonoidHom
  have onto : Function.Surjective π := (onto_scalars f).comp a.surjective
  obtain ⟨m,k,v,⟨b⟩,le,_,budget⟩ := Schreier.run_spec (presentation d s) π onto
  refine ⟨m,k,?_,⟨(b.trans (restrict f _ a)).symm⟩,le,budget.trans ?_⟩
  · have eq : (params d s).map code =
        ((params d s).map decode).map (fun q => (Fintype.equivFin Scalars q).val) := by
      rw [List.map_map]; rfl
    rw [kernelOut,eq,ha',out_eq hs]
    exact v
  · rw [ceiling,Nat.card_eq_fintype_card]
    apply Nat.mul_le_mul_left
    have E : Fintype.card (St 12 (ZMod 2)) = Fintype.card Scalars := rfl
    have d1 := (presentation d s).1.isLt
    have d2 := (presentation d s).2.1.isLt
    have L := bound d s
    have C := cost_bound d s
    omega

open Nat.Partrec (Code)

/-- The computable list of equations suffices for the one-query
reduction. Neither a presentation for the ambient group nor a word
problem algorithm is part of the input. -/
theorem family (S : Code → System) (a : Code → ℕ) (r : Code → Equations)
    (pa : Computable a) (pr : Computable r)
    (well : ∀ c, Well (a c) (r c))
    (iso : ∀ c, RingOf (a c) (r c) ≃+* (S c).R)
    (aug : ∀ c, Augmented (iso c) (S c).f)
    (halt : ∀ c, Finite (S c).R ↔ (c.eval 0).Dom) :
    ∃ A : Balls.Family, ∀ c, Nonempty ((S c).K ≃* groupOf (A.pres c).2) ∧
      A.length c ≤ (A.pres c).1 ∧ (A.pres c).1 ≤ ceiling (a c) (r c) := by
  choose m k hv hk using fun c => kernelOut_spec (iso c) (S c).f (aug c) (well c)
  let p : Code → Σ n, SyntaxAt n := fun c => ⟨m c,k c⟩
  have hp : Computable (fun c => view (p c).2) :=
    (kernelOut_pr.to_comp.comp pa pr).of_eq hv
  exact ⟨Truncations.family S p hp (fun c => (hk c).1.some) halt,hk⟩

end
end ShortGroups.RankTwelve
