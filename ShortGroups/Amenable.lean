import ShortGroups.ColoredFamily
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Finset.SymmDiff

/-!
Amenability in the Følner formulation. The square of the norm of the
indicator of F is |F|. Translating this vector by g gives a squared
displacement of |gF ∆ F|. The Kazhdan inequality for the left regular
representation rules out Følner sets in an infinite group.
-/

namespace ShortGroups
noncomputable section

open GroupApproximation
open scoped symmDiff

open Classical in
/-- A discrete group is amenable if it has finite nonempty Følner sets
for every finite set of translations and every positive tolerance. -/
def Amenable (G : Type) [Group G] : Prop :=
  ∀ (Q : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ Q, ((F.map (Equiv.mulLeft g).toEmbedding ∆ F).card : ℝ) < ε * F.card

namespace Amenable
variable {G : Type}

abbrev Space (G : Type) := lp (fun _ : G => ℝ) 2

theorem norm_sq (z : Space G) : ‖z‖ ^ 2 = ∑' i : G, ‖z i‖ ^ 2 := by
  rw [←real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp_rw [real_inner_self_eq_norm_sq]

theorem summable (z : Space G) : Summable (fun i : G => ‖z i‖ ^ 2) := by
  have h := Memℓp.summable (by norm_num) (lp.memℓp z)
  simpa using h

def perm (e : Equiv.Perm G) (z : Space G) : Space G :=
  ⟨fun i => z (e i), by
    apply (memℓp_gen_iff (by norm_num)).mpr
    simpa [Function.comp_def] using e.summable_iff.mpr (summable z)⟩

theorem perm_apply (e : Equiv.Perm G) (z : Space G) (i : G) : perm e z i = z (e i) := rfl

variable [Group G]

def translate (g : G) : Space G ≃ₗᵢ[ℝ] Space G where
  toFun := perm (Equiv.mulLeft g⁻¹)
  invFun := perm (Equiv.mulLeft g)
  left_inv z := by
    apply lp.ext
    funext i
    simp [perm_apply]
  right_inv z := by
    apply lp.ext
    funext i
    simp [perm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq,norm_sq]
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖z i‖ ^ 2)

def regular : G →* (Space G ≃ₗᵢ[ℝ] Space G) where
  toFun := translate
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro z
    apply lp.ext
    funext i
    change z ((1 : G)⁻¹ * i) = z i
    rw [inv_one,one_mul]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro z
    apply lp.ext
    funext i
    change z ((g*h)⁻¹ * i) = z (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev,mul_assoc]

theorem regular_apply (g : G) (z : Space G) (i : G) :
    regular g z i = z (g⁻¹ * i) := rfl

theorem no_fixed [Infinite G] : IsKazhdanPair.HasNoInvariantVectors G regular := by
  intro z hz
  have eq (g : G) : z g = z 1 := by
    have e := congrArg (fun y : Space G => y g) (hz g)
    dsimp only at e
    rw [regular_apply,inv_mul_cancel] at e
    exact e.symm
  have h : Summable (fun _ : G => ‖z 1‖ ^ 2) :=
    (summable z).congr (fun g => by rw [eq g])
  have zero : z 1 = 0 := by simpa using (summable_const_iff _).mp h
  exact lp.ext (funext fun g => (eq g).trans zero)

open Classical

def indicator (F : Finset G) : Space G :=
  ⟨fun i => if i ∈ F then 1 else 0, by
    apply (memℓp_gen_iff (by norm_num)).mpr
    apply summable_of_ne_finset_zero (s := F)
    intro i hi
    simp [hi]⟩

omit [Group G] in
theorem indicator_apply (F : Finset G) (i : G) :
    indicator F i = if i ∈ F then 1 else 0 := rfl

omit [Group G] in
theorem norm_indicator (F : Finset G) : ‖indicator F‖ ^ 2 = F.card := by
  rw [norm_sq,tsum_eq_sum (s := F) (by intro i hi; simp [indicator_apply,hi])]
  simp [indicator_apply]

theorem displacement (g : G) (F : Finset G) :
    ‖regular g (indicator F) - indicator F‖ ^ 2 =
      (F.map (Equiv.mulLeft g).toEmbedding ∆ F).card := by
  rw [← norm_indicator,norm_sq,norm_sq]
  apply tsum_congr
  intro i
  rw [lp.coeFn_sub,Pi.sub_apply,regular_apply]
  by_cases a : g⁻¹ * i ∈ F <;> by_cases b : i ∈ F <;>
    simp [indicator_apply,Finset.mem_symmDiff,Finset.mem_map_equiv,a,b]

theorem of_finite [Finite G] : Amenable G := by
  letI := Fintype.ofFinite G
  intro Q ε hε
  refine ⟨Finset.univ,Finset.univ_nonempty,?_⟩
  intro g _
  rw [Finset.map_univ_of_surjective (Equiv.mulLeft g).surjective]
  simp
  positivity

theorem finite (property : HasKazhdanPropertyT.{0,0} G) (h : Amenable G) : Finite G := by
  by_contra nf
  letI : Infinite G := ⟨nf⟩
  obtain ⟨Q,ε,hq⟩ := property
  obtain ⟨F,ne,hF⟩ := h Q (ε^2) (pow_pos hq.1 _)
  have nx : indicator F ≠ 0 := by
    obtain ⟨i,hi⟩ := ne
    intro bad
    have e := congrArg (fun z : Space G => z i) bad
    simp [indicator_apply,hi] at e
  obtain ⟨g,hg,moved⟩ :=
    hq.exists_moved_mul_norm_of_noInvariant regular no_fixed (indicator F) nx
  have E := hF g hg
  rw [←displacement,←norm_indicator,←mul_pow] at E
  exact (not_lt.mpr moved)
    ((sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hq.1.le (norm_nonneg _))).mp E)

theorem iff_finite (property : HasKazhdanPropertyT.{0,0} G) :
    Amenable G ↔ Finite G := ⟨finite property,fun _ => of_finite⟩

end Amenable

namespace Colored.Hierarchy
open Search.Raw
open Nat.Partrec (Code)
variable (H : Hierarchy)

theorem amenable_iff (p : List Bool) :
    Amenable (groupOf (H.pres p).2) ↔ Finite (groupOf (H.pres p).2) :=
  Amenable.iff_finite (H.property_T p)

theorem amenable_switches (p : List Bool) :
    Amenable (groupOf (H.pres p).2) ↔ Interpreter.U p ≠ none :=
  (H.amenable_iff p).trans (H.switches p)

theorem amenability_undecidable (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ c : Code, ∃ b : Bool, test (view (H.family.pres c).2) = Part.some b ∧
      (b = true ↔ Amenable (groupOf (H.family.pres c).2)) := by
  intro decide
  apply H.undecidable test ht
  intro c
  obtain ⟨b,hb,e⟩ := decide c
  exact ⟨b,hb,e.trans (Amenable.iff_finite (H.family_property_T c))⟩

end Colored.Hierarchy


end
end ShortGroups
