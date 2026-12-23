import ShortGroups.Bounds

/-! The two certificates for a finite presentation. Proof trees for word
equalities are built in the free group. The opposite inequality comes
from a finite group table and the images of the generators. -/

namespace ShortGroups.Order

variable {A : Type} {S : Set (FreeGroup A)}

inductive Derives (S : Set (FreeGroup A)) : FreeGroup A → Prop
  | one : Derives S 1
  | rel {x} : x ∈ S → Derives S x
  | mul {x y} : Derives S x → Derives S y → Derives S (x * y)
  | inv {x} : Derives S x → Derives S x⁻¹
  | conj {x} (g : FreeGroup A) : Derives S x → Derives S (g * x * g⁻¹)

def consequences (S : Set (FreeGroup A)) : Subgroup (FreeGroup A) where
  carrier := {x | Derives S x}
  one_mem' := .one
  inv_mem' := .inv
  mul_mem' := .mul

instance (S : Set (FreeGroup A)) : (consequences S).Normal where
  conj_mem _ hx g := Derives.conj g hx

theorem derives_iff {x : FreeGroup A} :
    Derives S x ↔ PresentedGroup.mk S x = 1 := by
  constructor
  · intro hx
    induction hx with
    | one => exact map_one _
    | rel h => exact PresentedGroup.one_of_mem h
    | mul _ _ ih₁ ih₂ => rw [map_mul, ih₁, ih₂, one_mul]
    | inv _ ih => rw [map_inv, ih, inv_one]
    | conj _ _ ih => rw [map_mul, map_mul, map_inv, ih, mul_one, mul_inv_cancel]
  · intro hx
    exact (Subgroup.normalClosure_le_normal (N := consequences S)
      (fun _ h => Derives.rel h)) (PresentedGroup.mk_eq_one_iff.mp hx)

def signed (a : A) (b : Bool) : FreeGroup A :=
  if b then FreeGroup.of a else (FreeGroup.of a)⁻¹

/-- A list of representatives closed under right multiplication. -/
structure Cover (S : Set (FreeGroup A)) (n : ℕ) where
  words : Fin n → FreeGroup A
  start : Fin n
  first : Derives S (words start)
  next : Fin n → A → Bool → Fin n
  step : ∀ i a b, Derives S (words i * signed a b * (words (next i a b))⁻¹)

theorem covered {n : ℕ} (C : Cover S n) :
    Function.Surjective (fun i => PresentedGroup.mk S (C.words i)) := by
  let π := PresentedGroup.mk S
  have act (x : FreeGroup A) (i : Fin n) : ∃ j, π (C.words j) = π (C.words i) * π x := by
    induction x using FreeGroup.induction_on generalizing i with
    | C1 => exact ⟨i, by simp⟩
    | of a =>
      refine ⟨C.next i a true, ?_⟩
      have h := (derives_iff.mp (C.step i a true))
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at h
      exact h.symm
    | inv_of a _ =>
      refine ⟨C.next i a false, ?_⟩
      have h := (derives_iff.mp (C.step i a false))
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul] at h
      exact h.symm
    | mul x y hx hy =>
      obtain ⟨j,hj⟩ := hx i
      obtain ⟨l,hl⟩ := hy j
      exact ⟨l, by rw [hl,hj,mul_assoc,map_mul]⟩
  intro g
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective S g
  obtain ⟨j,hj⟩ := act x C.start
  have h : π (C.words C.start) = 1 := derives_iff.mp C.first
  exact ⟨j, by rwa [h,one_mul] at hj⟩

theorem cover_exists [Finite (PresentedGroup S)] :
    Nonempty (Cover S (Nat.card (PresentedGroup S))) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (PresentedGroup S)
  rw [Nat.card_congr e, Nat.card_fin]
  choose w hw using PresentedGroup.mk_surjective S
  let π := PresentedGroup.mk S
  refine ⟨⟨fun i => w (e.symm i),e 1,derives_iff.mpr (by simp [hw]),
    fun i a b => e (e.symm i * π (signed a b)), fun i a b => ?_⟩⟩
  apply derives_iff.mpr
  simp only [map_mul,map_inv,hw,Equiv.symm_apply_apply,π,mul_inv_cancel]

def Table (S : Set (FreeGroup A)) (n : ℕ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : A → H),
    Nat.card H = n ∧ (∀ r ∈ S, FreeGroup.lift f r = 1) ∧
    Subgroup.closure (Set.range f) = ⊤

theorem quotient_bound {n : ℕ} [Finite (PresentedGroup S)] (cert : Table S n) :
    n ≤ Nat.card (PresentedGroup S) := by
  obtain ⟨H,g,fin,f,rfl,h,gen⟩ := cert
  let φ := PresentedGroup.toGroup h
  have hs : Function.Surjective φ := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← gen, Subgroup.closure_le]
    rintro _ ⟨a,rfl⟩
    exact ⟨PresentedGroup.of a, PresentedGroup.toGroup.of h⟩
  exact Nat.card_le_card_of_surjective φ hs

theorem two_certificates (S : Set (FreeGroup A)) (n : ℕ) :
    Nonempty (Cover S n) ∧ Table S n ↔ Finite (PresentedGroup S) ∧
      Nat.card (PresentedGroup S) = n := by
  constructor
  · rintro ⟨⟨c⟩,cert⟩
    haveI := Finite.of_surjective _ (covered c)
    have h := Nat.card_le_card_of_surjective _ (covered c)
    rw [Nat.card_fin] at h
    exact ⟨inferInstance,le_antisymm h (quotient_bound cert)⟩
  · rintro ⟨h,rfl⟩
    refine ⟨cover_exists, PresentedGroup S, inferInstance, h, PresentedGroup.of,
      rfl, ?_, PresentedGroup.closure_range_of S⟩
    intro r hr
    rw [← FreeGroup.lift_unique (f := PresentedGroup.of) (PresentedGroup.mk S) (fun _ => rfl)]
    exact PresentedGroup.one_of_mem hr

end ShortGroups.Order
