import ShortGroups.Gates
import ShortGroups.Bounds
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Write down a presentation with its actual signed lists of letters. Adjoin a
family of names by defining equations. Finally impose equations on named
elements, and renumber both lists to give the bounded syntax used by maxOrder.
-/

namespace ShortGroups.Paper
noncomputable section

variable {G H A I J B : Type} [Group G] [Group H]

abbrev Word (A : Type) := List (A × Bool)

def value (f : A → G) (w : Word A) := (w.map fun x => bif x.2 then f x.1 else (f x.1)⁻¹).prod

def rename (g : A → B) (w : Word A) : Word B := w.map fun x => (g x.1,x.2)

@[simp] theorem renamed (f : B → G) (g : A → B) (w : Word A) :
    value f (rename g w) = value (f ∘ g) w := by simp [value,rename,Function.comp_def]

@[simp] theorem length_rename (g : A → B) (w : Word A) :
    (rename g w).length = w.length := List.length_map _

theorem map_value (φ : G →* H) (f : A → G) (w : Word A) :
    φ (value f w) = value (φ ∘ f) w := by
  unfold value
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  cases b <;> simp

/-- Universal property on the displayed generators. -/
structure Sheet (f : A → G) (r : I → Word A) : Prop where
  valid : ∀ i, value f (r i) = 1
  lift : ∀ {D : Type} [Group D] (g : A → D), (∀ i, value g (r i) = 1) →
    ∃ φ : G →* D, ∀ a, φ (f a) = g a
  unique : ∀ {D : Type} [Group D] (φ ψ : G →* D), (∀ a, φ (f a) = ψ (f a)) → φ = ψ

namespace Sheet
variable {f : A → G} {r : I → Word A} (P : Sheet f r)
include P

theorem renumber (a : A ≃ B) (i : J ≃ I) :
    Sheet (f ∘ a.symm) (fun j => rename a (r (i j))) where
  valid j := by simpa [Function.comp_def] using P.valid (i j)
  lift g ok := by
    obtain ⟨φ,h⟩ := P.lift (g ∘ a) (fun t => by simpa using ok (i.symm t))
    exact ⟨φ,fun b => by simp [h]⟩
  unique φ ψ h := P.unique φ ψ (fun t => by simpa using h (a t))

theorem equiv :
    Nonempty (G ≃* PresentedGroup (Set.range fun i => FreeGroup.mk (r i))) := by
  let S := Set.range fun i => FreeGroup.mk (r i)
  let u := @PresentedGroup.of A S
  have v (i : I) : value u (r i) = 1 := by
    unfold value
    rw [← FreeGroup.lift_mk, ← FreeGroup.lift_unique (f := u) (PresentedGroup.mk S)
      (fun _ => rfl)]
    exact PresentedGroup.one_of_mem ⟨i,rfl⟩
  obtain ⟨φ,hφ⟩ := P.lift u v
  have sat : ∀ x ∈ S, FreeGroup.lift f x = 1 := by
    rintro _ ⟨i,rfl⟩
    rw [FreeGroup.lift_mk]
    exact P.valid i
  let ψ := PresentedGroup.toGroup sat
  have hψ (a : A) : ψ (u a) = f a := PresentedGroup.toGroup.of _
  have l : ψ.comp φ = MonoidHom.id G := P.unique _ _ (fun a => by
    rw [MonoidHom.comp_apply,hφ,hψ]; rfl)
  have d : φ.comp ψ = MonoidHom.id (PresentedGroup S) := PresentedGroup.ext (fun a => by
    change φ (ψ (u a)) = u a
    rw [hψ,hφ])
  exact ⟨⟨⟨φ,ψ,DFunLike.congr_fun l,DFunLike.congr_fun d⟩,φ.map_mul⟩⟩

omit P in
def define (r : I → Word A) (w : J → Word A) : I ⊕ J → Word (A ⊕ J)
  | .inl i => rename Sum.inl (r i)
  | .inr j => (.inr j,false) :: rename Sum.inl (w j)

omit P in
theorem definition_ok (w : J → Word A) (g : A ⊕ J → H) (j : J) :
    value g ((Sum.inr j,false) :: rename Sum.inl (w j)) = 1 ↔
      g (.inr j) = value (g ∘ Sum.inl) (w j) := by
  change (g (.inr j))⁻¹ * value g (rename Sum.inl (w j)) = 1 ↔ _
  rw [renamed, inv_mul_eq_one]

theorem extend (w : J → Word A) (x : J → G) (h : ∀ j, x j = value f (w j)) :
    Sheet (Sum.elim f x) (define r w) where
  valid
    | .inl i => by rw [define,renamed]; exact P.valid i
    | .inr j => (definition_ok w _ _).mpr (h j)
  lift g ok := by
    obtain ⟨φ,hφ⟩ := P.lift (g ∘ Sum.inl) (fun i => by simpa [define] using ok (.inl i))
    refine ⟨φ,?_⟩
    rintro (a|j)
    · exact hφ a
    · change φ (x j) = g (.inr j)
      rw [h,map_value,show φ ∘ f = g ∘ Sum.inl from funext hφ,
        (definition_ok w g j).mp (ok (.inr j))]
  unique φ ψ h := P.unique φ ψ (fun a => h (.inl a))

omit P in
def impose (r : I → Word A) (z : J → A) : I ⊕ J → Word A
  | .inl i => r i
  | .inr j => [(z j,true)]

theorem quotient (z : J → A) (π : G →* H) (onto : Function.Surjective π)
    (ker : π.ker = Subgroup.normalClosure (Set.range (f ∘ z))) :
    Sheet (π ∘ f) (impose r z) where
  valid
    | .inl i => by rw [impose,← map_value,P.valid,map_one]
    | .inr j => by
      have h : f (z j) ∈ π.ker := by rw [ker]; exact Subgroup.subset_normalClosure ⟨j,rfl⟩
      simpa [impose,value] using MonoidHom.mem_ker.mp h
  lift g ok := by
    obtain ⟨φ,hφ⟩ := P.lift g (fun i => ok (.inl i))
    have incl : π.ker ≤ φ.ker := by
      rw [ker]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨j,rfl⟩
      apply MonoidHom.mem_ker.mpr
      simpa [impose,value,hφ] using ok (.inr j)
    let e := QuotientGroup.quotientKerEquivOfSurjective π onto
    let ψ := QuotientGroup.lift π.ker φ incl
    refine ⟨ψ.comp e.symm.toMonoidHom,fun a => ?_⟩
    have hl : e.symm (π (f a)) = QuotientGroup.mk (f a) := e.symm_apply_eq.mpr rfl
    change ψ (e.symm (π (f a))) = g a
    rw [hl]
    exact hφ a
  unique φ ψ h := by
    have he := P.unique (φ.comp π) (ψ.comp π) h
    ext x
    obtain ⟨y,rfl⟩ := onto x
    exact DFunLike.congr_fun he y


end Sheet

structure Fits {A I : Type} [Fintype A] [Fintype I] (r : I → Word A) (n : ℕ) : Prop where
  names : Fintype.card A ≤ n
  count : Fintype.card I ≤ n
  letters : ∑ i, (r i).length ≤ n

variable {n m : ℕ} {f : A → G} {r : I → Word A}

theorem toSyntax [Fintype A] [Fintype I] (P : Sheet f r) (cap : Fits r n) :
    ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (G ≃* groupOf p) := by
  let a := Fintype.equivFin A
  let i := (Fintype.equivFin I).symm
  let w := fun j => rename a (r (i j))
  have total : ∑ j, (w j).length ≤ n := by
    simpa [w,i.sum_comp (fun j => (r j).length)] using
      (i.sum_comp (fun j => (r j).length)).le.trans cap.letters
  have cap' (j) : (w j).length ≤ n :=
    le_trans (Finset.single_le_sum (f := fun t => (w t).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) total
  let p : SyntaxAt n := ⟨⟨_,Nat.lt_succ_of_le cap.names⟩,⟨_,Nat.lt_succ_of_le cap.count⟩,
    fun j => ⟨_,Nat.lt_succ_of_le (cap' j)⟩,fun j => (w j).get⟩
  refine ⟨p,total,?_⟩
  change Nonempty (G ≃* PresentedGroup (Set.range fun j => FreeGroup.mk (List.ofFn (w j).get)))
  have he : (fun j => FreeGroup.mk (List.ofFn (w j).get)) = (fun j => FreeGroup.mk (w j)) :=
    funext fun j => congrArg FreeGroup.mk (List.ofFn_get _)
  rw [he]
  exact (P.renumber a i).equiv

theorem Fits.extend [Fintype A] [Fintype I] [Fintype J] (cap : Fits r n) (w : J → Word A) :
    Fits (Sheet.define r w) (n + ∑ j, ((w j).length + 1)) := by
  have le : Fintype.card J ≤ ∑ j, ((w j).length + 1) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : J => 1) (g := fun j => (w j).length + 1) (fun _ _ => Nat.le_add_left _ _))
  constructor
  · rw [Fintype.card_sum]; exact Nat.add_le_add cap.names le
  · rw [Fintype.card_sum]; exact Nat.add_le_add cap.count le
  · rw [Fintype.sum_sum_type]
    simpa only [Sheet.define,length_rename,List.length_cons] using
      Nat.add_le_add_right cap.letters (∑ j, ((w j).length + 1))

theorem Fits.impose [Fintype A] [Fintype I] [Fintype J] (cap : Fits r n) (z : J → A) :
    Fits (Sheet.impose r z) (n + Fintype.card J) where
  names := cap.names.trans (Nat.le_add_right _ _)
  count := by rw [Fintype.card_sum]; exact Nat.add_le_add_right cap.count _
  letters := by
    rw [Fintype.sum_sum_type]
    simp [Sheet.impose,cap.letters]

open Steinberg

/-- All the displayed roots have single-letter names in the presentation. -/
def HasNames (n : ℕ) (S : Set (Root 5 → G)) : Prop :=
  ∃ (A I : Type) (_ : Fintype A) (_ : Fintype I) (f : A → G) (r : I → Word A),
    Sheet f r ∧ Fits r n ∧ ∀ x ∈ S, ∀ p, ∃ a, f a = x p

theorem definitions {S T : Set (Root 5 → G)} (hs : HasNames n S) (d : Named S m T) :
    HasNames (n+m) T := by
  classical
  induction d with
  | start => exact hs
  | budget _ h ih =>
    obtain ⟨A,I,fa,fi,g,u,P,cap,key⟩ := ih
    refine ⟨A,I,fa,fi,g,u,P,?_,key⟩
    have le := Nat.add_le_add_left h n
    exact ⟨cap.names.trans le, cap.count.trans le, cap.letters.trans le⟩
  | @step l U prev x w h ih =>
    obtain ⟨A,I,fa,fi,g,u,P,cap,key⟩ := ih
    choose α hα using fun (x : U) p => key _ x.property p
    let y : Letter U → A × Bool := fun a => (α a.1 a.2.1, !a.2.2)
    let v : Root 5 → Word A := fun p => (w p).map y
    have ok (p) : x p = value g (v p) := by
      rw [← h]
      unfold value v
      rw [List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      rintro ⟨a,b,c⟩ _
      cases c <;> simp [y,Steinberg.read,hα]
    rw [← Nat.add_assoc]
    have hc : ∑ p, ((v p).length+1) = gateCost w := by simp [v,gateCost]
    rw [← hc]
    refine ⟨A ⊕ Root 5,I ⊕ Root 5,inferInstance,inferInstance,_,_,
      P.extend v x ok,cap.extend v,?_⟩
    intro z hz p
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨.inr p,rfl⟩
    · obtain ⟨a,ha⟩ := key z hz p
      exact ⟨.inl a,ha⟩

theorem finish {G H : Type} [Group G] [Group H] {S : Set (Root 5 → G)}
    (D : HasNames n S) (x : J → Root 5 → G) [Fintype J] (h : ∀ j, x j ∈ S)
    (π : G →* H) (onto : Function.Surjective π)
    (ker : π.ker = Subgroup.normalClosure (Set.range fun j : J × Root 5 => x j.1 j.2))
    {b : ℕ} (size : n + Fintype.card J * 20 ≤ b) :
    ∃ p : SyntaxAt b, cost p ≤ b ∧ Nonempty (H ≃* groupOf p) := by
  obtain ⟨A,I,fa,fi,g,u,P,cap,key⟩ := D
  choose z hz using fun j : J × Root 5 => key _ (h j.1) j.2
  have eq : g ∘ z = (fun j => x j.1 j.2) := funext hz
  have Q := P.quotient z π onto (by rw [eq]; exact ker)
  have C := cap.impose z
  have le : n + Fintype.card (J × Root 5) ≤ b := by
    rw [Fintype.card_prod,root_count]
    exact size
  exact toSyntax Q ⟨C.names.trans le,C.count.trans le,C.letters.trans le⟩


end
end ShortGroups.Paper
