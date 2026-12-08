import MOResearchNotes.SixProducts
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The finite index of the reflection subgroup in the group of the five
coordinate substitutions. All groups here act on integral quadruples. -/

namespace MOResearchNotes.SixProducts.Groups

open Equiv
abbrev Indices := Equiv.Perm (Fin 4)
abbrev Maps := Equiv.Perm Point

def R (i : Fin 4) : Maps :=
  ⟨reflect i, reflect i, reflect_twice i, reflect_twice i⟩

def P : Indices →* Maps where
  toFun s := s.arrowCongr (Equiv.refl ℤ)
  map_one' := rfl
  map_mul' _ _ := rfl

private def cycle : Indices := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem cycle_pull (j : Fin 4) : cycle.symm j = ![2,0,1,3] j := by
  fin_cases j <;> rfl
private theorem cycle_push (j : Fin 4) : (cycle⁻¹).symm j = ![1,2,0,3] j := by
  fin_cases j <;> rfl

def generatorWord : Fin 5 → Maps
  | 0 => R 1
  | 1 => R 1 * P (Equiv.swap 2 3)
  | 2 => R 0 * P (Equiv.swap 0 1)
  | 3 => R 2 * R 1 * P cycle
  | 4 => R 2 * R 0 * P cycle⁻¹

/-- The images of (a,b,c,d) under conjugation and the four substitutions. -/
def coordinateMap (k : Fin 5) (x : Point) : Point :=
  let a := x 0; let b := x 1; let c := x 2; let d := x 3
  match k with
  | 0 => ![a+b,-b,b+c,b+d]
  | 1 => ![a+b,-b,b+d,b+c]
  | 2 => ![-b,a+b,b+c,b+d]
  | 3 => ![2*a+b+c,b,-a-b,2*a+b+d]
  | 4 => ![a,a+2*b+c,-a-b,a+2*b+d]

/-- Pairs of integers denote the coefficients of 1 and ω, with ω² = -1-ω. -/
abbrev Eisenstein := ℤ × ℤ
private def omegaMul (v : Eisenstein) : Eisenstein := (-v.2, v.1 - v.2)
private def conjugation (v : Eisenstein) : Eisenstein := (v.1 - v.2, -v.2)
private def normSq (v : Eisenstein) : ℤ := v.1^2 - v.1*v.2 + v.2^2

def hermitian (x : Point) (u v : Eisenstein) : ℤ :=
  x 0 * normSq (u+v) + x 1 * normSq (u-omegaMul v) + x 2 * normSq u + x 3 * normSq v

def substitute (k : Fin 5) (u v : Eisenstein) : Eisenstein × Eisenstein :=
  match k with
  | 0 => (conjugation u, conjugation v)
  | 1 => (v,u)
  | 2 => (u,-omegaMul v)
  | 3 => (u+v,v)
  | 4 => (u-omegaMul v,v)

/-- Each row of the coordinate table is the indicated substitution in the
Eisenstein Hermitian form, including complex conjugation in the first row. -/
theorem hermitian_substitution (k : Fin 5) (x : Point) (u v : Eisenstein) :
    hermitian (coordinateMap k x) u v =
      hermitian x (substitute k u v).1 (substitute k u v).2 := by
  fin_cases k <;> dsimp [hermitian,coordinateMap,substitute,normSq,omegaMul,conjugation,
    Fin.isValue] <;> ring

theorem generator_table (k : Fin 5) (x : Point) : generatorWord k x = coordinateMap k x := by
  funext j
  fin_cases k <;> fin_cases j <;> dsimp +decide [generatorWord, coordinateMap, cycle_pull, cycle_push, R, P, reflect,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.arrowCongr, Fin.isValue] <;>
    (try simp only [cycle_pull, cycle_push, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]) <;> ring

def generator (k : Fin 5) : Maps where
  toFun := coordinateMap k
  invFun := (generatorWord k).symm
  left_inv x := by rw [← generator_table]; exact (generatorWord k).symm_apply_apply x
  right_inv x := by rw [← generator_table]; exact (generatorWord k).apply_symm_apply x

private theorem generator_word (k : Fin 5) : generator k = generatorWord k :=
  Equiv.ext fun x => (generator_table k x).symm

def Gamma : Subgroup Maps := Subgroup.closure (Set.range generator)
def W : Subgroup Maps := Subgroup.closure (Set.range R)
def S : Subgroup Maps := P.range

private theorem gen_mem (k : Fin 5) : generator k ∈ Gamma := Subgroup.subset_closure ⟨k,rfl⟩
private theorem reflect_mem (i : Fin 4) : R i ∈ W := Subgroup.subset_closure ⟨i,rfl⟩
private theorem perm_mem (s : Indices) : P s ∈ S := ⟨s,rfl⟩

private theorem conjugate (s : Indices) (i : Fin 4) : P s * R i * (P s)⁻¹ = R (s i) := by
  ext x j
  change reflect i (fun k => x (s k)) (s.symm j) = reflect (s i) x j
  by_cases h : s i = j
  · subst j; simp [reflect]
  · have h' : i ≠ s.symm j := fun e => h (by simp [e])
    simp [reflect,h,h']

private theorem adjacent (i : Fin 3) : P (Equiv.swap i.castSucc i.succ) ∈ Gamma := by
  have ab : P (Equiv.swap 0 1) = generator 2 * generator 0 := by
    ext x j
    fin_cases j <;> dsimp +decide [generator, coordinateMap, P, Equiv.swap_apply_def,
      Equiv.arrowCongr, Equiv.Perm.mul_apply, Fin.isValue] <;> ring
  have bc : P (Equiv.swap 1 2) = generator 4 * generator 0 * generator 2 := by
    ext x j
    fin_cases j <;> dsimp +decide [generator, coordinateMap, P, Equiv.swap_apply_def,
      Equiv.arrowCongr, Equiv.Perm.mul_apply, Fin.isValue] <;> ring
  have cd : P (Equiv.swap 2 3) = generator 0 * generator 1 := by
    ext x j
    fin_cases j <;> dsimp +decide [generator, coordinateMap, P, Equiv.swap_apply_def,
      Equiv.arrowCongr, Equiv.Perm.mul_apply, Fin.isValue] <;> ring
  fin_cases i
  · exact ab.symm ▸ Gamma.mul_mem (gen_mem 2) (gen_mem 0)
  · exact bc.symm ▸ Gamma.mul_mem (Gamma.mul_mem (gen_mem 4) (gen_mem 0)) (gen_mem 2)
  · exact cd.symm ▸ Gamma.mul_mem (gen_mem 0) (gen_mem 1)

private theorem all_perms : S ≤ Gamma := by
  rintro _ ⟨s,rfl⟩
  have h : Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ)
      ≤ (Gamma.comap P).toSubmonoid := Submonoid.closure_le.mpr (by rintro _ ⟨i,rfl⟩; exact adjacent i)
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at h
  exact h (show s ∈ (⊤ : Submonoid Indices) from trivial)

private theorem all_reflections : W ≤ Gamma := by
  apply (Subgroup.closure_le (K := _)).mpr
  rintro _ ⟨i,rfl⟩
  let s : Indices := Equiv.swap 1 i
  have h := all_perms (perm_mem s)
  have he : s 1 = i := Equiv.swap_apply_left _ _
  rw [← he, ← conjugate s 1]
  have hb : R 1 ∈ Gamma := by simpa only [generator_word,generatorWord] using gen_mem 0
  exact Gamma.mul_mem (Gamma.mul_mem h hb) (Gamma.inv_mem h)

theorem gamma_eq : Gamma = S ⊔ W := by
  refine le_antisymm ((Subgroup.closure_le (K := _)).mpr ?_) (sup_le all_perms all_reflections)
  rintro _ ⟨k,rfl⟩
  rw [generator_word]
  have hr (i : Fin 4) : R i ∈ S ⊔ W := (show W ≤ S ⊔ W from le_sup_right) (reflect_mem i)
  have hp (s : Indices) : P s ∈ S ⊔ W := (show S ≤ S ⊔ W from le_sup_left) (perm_mem s)
  fin_cases k <;> dsimp only [generatorWord] <;> repeat first | apply Subgroup.mul_mem | apply hr | apply hp

theorem orbit_of_mem {g : Maps} (hg : g ∈ W) : ∀ x, OrbitPath x (g x) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    exact fun x => Relation.ReflTransGen.single ⟨i,rfl⟩
  | one => exact fun _ => .refl
  | mul g h _ _ ig ih => exact fun x => (ih x).trans (ig (h x))
  | inv g _ ih =>
    intro x
    have hs : Symmetric (fun x y : Point => ∃ i, y = reflect i x) := by
      rintro x _ ⟨i,rfl⟩; exact ⟨i,(reflect_twice i x).symm⟩
    simpa using Relation.ReflTransGen.symmetric hs (ih (g⁻¹ x))

private def testPoint (i : Fin 4) : ℤ := (i.val : ℤ) + 1

private theorem test_inj : Function.Injective testPoint := by
  intro i j h
  apply Fin.ext
  unfold testPoint at h
  omega

private theorem P_injective : Function.Injective P := by
  intro s t h
  suffices hh : s.symm = t.symm by simpa using congrArg Equiv.symm hh
  apply Equiv.ext; intro i
  exact test_inj (congrArg (fun (g : Maps) => g testPoint i) h)

/-- A relabeling lying in the reflection group fixes a chamber point whose
coordinates distinguish all four indices. -/
theorem disjoint : Disjoint W S := by
  apply Subgroup.disjoint_def.mpr
  rintro _ hg ⟨s,rfl⟩
  have hx : Forward testPoint := by unfold Forward height products testPoint; decide
  have hc : Chamber testPoint := fun i => by dsimp [testPoint]; omega
  have hc' : Chamber (P s testPoint) := fun j => hc (s.symm j)
  obtain ⟨y,_,hu⟩ := unique_orbit_representative testPoint hx
  have he := (hu _ ⟨orbit_of_mem hg _,hc'⟩).trans (hu _ ⟨.refl,hc⟩).symm
  have hs : s.symm = 1 := by
    apply Equiv.ext; intro j; exact test_inj (congrFun he j)
  have he' : s = 1 := by simpa using congrArg Equiv.symm hs
  rw [he', map_one]

private theorem conjugates_mem (s : Indices) {g : Maps} (hg : g ∈ W) :
    P s * g * (P s)⁻¹ ∈ W := by
  induction hg using Subgroup.closure_induction with
  | mem g h => obtain ⟨i,rfl⟩ := h; rw [conjugate]; exact reflect_mem _
  | one => simp
  | mul g h _ _ ig ih => simpa [mul_assoc] using W.mul_mem ig ih
  | inv g _ ih => simpa [mul_assoc] using W.inv_mem ih

theorem normalizes : S ≤ W.normalizer := by
  rintro _ ⟨s,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨conjugates_mem s, fun h => ?_⟩
  simpa [map_inv,mul_assoc] using conjugates_mem s⁻¹ h

/-- The subgroup generated by the walls has index 24 in the literal
coordinate substitution group. -/
theorem reflection_index : W.relIndex Gamma = 24 := by
  rw [gamma_eq]
  letI := Subgroup.normal_subgroupOf_of_le_normalizer normalizes
  letI := Subgroup.normal_subgroupOf_sup_of_le_normalizer normalizes
  have he := (QuotientGroup.quotientInfEquivProdNormalizerQuotient S W normalizes).toEquiv
  have hcard := (Nat.card_congr he).symm
  change W.relIndex (S ⊔ W) = W.relIndex S at hcard
  rw [hcard, ← Subgroup.inf_relIndex_right, disjoint_iff.mp disjoint, Subgroup.relIndex_bot_left]
  change Nat.card P.range = 24
  rw [← Nat.card_congr (MonoidHom.ofInjective P_injective).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end MOResearchNotes.SixProducts.Groups
