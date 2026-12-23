import ShortGroups.FiniteRing
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.RingTheory.Nilpotent.Defs

/-!
The ordinary Steinberg group, reduction of coefficients and its congruence subgroup.
All ranks are allowed in the elementary identities. The two inputs about the stable
kernel in the last results are stated as hypotheses.
-/
namespace ShortGroups.Steinberg.Congruence
noncomputable section
open Matrix
variable {n : ℕ} {R B : Type} [Ring R] [Ring B]

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def elementary (p : Root n) (a : R) : (Mat n R)ˣ where
  val := 1 + single p.row p.col a
  inv := 1 - single p.row p.col a
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, single_mul_single_of_ne _ _ _ _ p.ne.symm]
    abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, single_mul_single_of_ne _ _ _ _ p.ne.symm]
    abel

theorem elementary_mul (p q : Root n) (h : p.col ≠ q.row) (a b : R) :
    (↑(elementary p a * elementary q b) : Mat n R) =
      1 + single p.row p.col a + single q.row q.col b := by
  change (1 + single p.row p.col a) * (1 + single q.row q.col b) = _
  rw [mul_add,mul_one,add_mul,one_mul,single_mul_single_of_ne _ _ _ _ h,add_zero]

/-- In coordinates (12,23,13), left multiplication by X adds u times the
second coordinate to the last. Reversing the two steps removes this term. -/
theorem heisenberg (i j k : Fin n) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a b : R) :
    elementary ⟨i,j,ij⟩ a * elementary ⟨j,k,jk⟩ b =
    elementary ⟨i,k,ik⟩ (a*b) * (elementary ⟨j,k,jk⟩ b * elementary ⟨i,j,ij⟩ a) := by
  apply Units.ext
  rw [Units.val_mul _ (_ * _), elementary_mul ⟨j,k,jk⟩ ⟨i,j,ij⟩ ik.symm]
  change (1 + single i j a) * (1 + single j k b) =
    (1 + single i k (a*b)) * (1 + single j k b + single i j a)
  rw [add_mul,one_mul,mul_add,mul_one,single_mul_single_same,
      add_mul,one_mul,mul_add,mul_add,mul_one,
      single_mul_single_of_ne _ _ _ _ jk.symm,single_mul_single_of_ne _ _ _ _ ik.symm]
  abel

def matrices (n : ℕ) (R : Type) [Ring R] : Family n R (Mat n R)ˣ where
  x := elementary
  add p a b := by
    apply Units.ext
    rw [elementary_mul _ _ p.ne.symm]
    change 1 + single p.row p.col (a+b) = _
    rw [single_add,add_assoc]
  commute p q h h' a b := by
    apply Units.ext
    rw [elementary_mul _ _ h,elementary_mul _ _ h'.symm]
    abel
  prod := heisenberg

def matrix (n : ℕ) (R : Type) [Ring R] : St n R →* Mat n R :=
  (Units.coeHom _).comp (matrices n R).lift

theorem matrix_x (p : Root n) (a : R) :
    matrix n R ((roots n R).x p a) = 1 + single p.row p.col a := by
  rw [matrix,MonoidHom.comp_apply,Family.lift_x]
  rfl

def change (n : ℕ) (f : R →+* B) : St n R →* St n B := ((roots n B).pull f).lift

theorem change_x (f : R →+* B) (p : Root n) (a : R) :
    change n f ((roots n R).x p a) = (roots n B).x p (f a) :=
  Family.lift_x _ _ _

theorem natural (f : R →+* B) (g : St n R) :
    f.mapMatrix (matrix n R g) = matrix n B (change n f g) := by
  have eq : (Units.map f.mapMatrix.toMonoidHom).comp (matrices n R).lift =
      (matrices n B).lift.comp (change n f) := by
    apply hom_ext
    intro p a
    apply Units.ext
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,change_x,Family.lift_x,Family.lift_x]
    change f.mapMatrix (1 + single p.row p.col a) = 1 + single p.row p.col (f a)
    rw [map_add,map_one]
    exact congrArg (1 + ·) (Matrix.map_single _ _ _ f)
  exact congrArg Units.val (DFunLike.congr_fun eq g)

theorem kernel_finite_iff [Finite B] (f : R →+* B) (hn : 3 ≤ n) :
    Finite (change n f).ker ↔ Finite R := by
  haveI : Finite (St n B) := finite_ring hn
  constructor
  · intro h
    haveI := (change n f).finite_iff_finite_ker_range.mpr ⟨h,inferInstance⟩
    exact finite_ring_of_finite_group (by omega : 2 ≤ n)
  · intro h
    haveI : Finite (St n R) := finite_ring hn
    infer_instance

/-- A root gives a copy of the augmentation ideal inside the subgroup. -/
def rootEmbedding (p : Root n) (f : R →+* B) :
    {a : R // f a = 0} ↪ (change n f).ker where
  toFun a := ⟨(roots n R).x p a,by
    rw [MonoidHom.mem_ker,change_x,a.property,Family.at_zero]⟩
  inj' := fun _ _ h => Subtype.ext (root_injective p (congrArg Subtype.val h))

theorem kernel_bound (p : Root n) (f : R →+* B) [Finite (change n f).ker]
    {t : ℕ} (e : (Fin t → Bool) ↪ {a : R // f a = 0}) :
    2^t ≤ Nat.card (change n f).ker := by
  have b := e.trans (rootEmbedding p f)
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective b b.injective

section Torsion
variable [CharP R 2] [NeZero n] (f : R →+* B)

/-- This is needed only for the size of matrix in use. -/
def MatrixNil (n : ℕ) {A C : Type} [Ring A] [Ring C] (π : A →+* C) :=
  ∀ X : Mat n A, (∀ i j, π (X i j) = 0) → IsNilpotent X

/-- Reduction of a word in root elements is entrywise reduction of its matrix.
In characteristic two a unipotent matrix with nilpotent difference from 1
has 2-power order. No common nilpotence bound is used. -/
theorem matrix_power (nil : MatrixNil n f) (g : (change n f).ker) :
    ∃ a : ℕ, matrix n R g.val ^ (2 ^ a) = 1 := by
  let X := matrix n R g.val - 1
  have eq : f.mapMatrix X = 0 := by
    rw [show X = _ from rfl, map_sub,natural,MonoidHom.mem_ker.mp g.property,
      map_one,map_one,sub_self]
  obtain ⟨k,hk⟩ := nil X (fun i j => congrArg (fun M => M i j) eq)
  refine ⟨k,?_⟩
  have h : X ^ (2^k) = 0 := pow_eq_zero_of_le Nat.lt_two_pow_self.le hk
  have form : matrix n R g.val = 1 + X := by unfold X; abel
  rw [form,add_pow_char_pow_of_commute 2 k (Commute.one_left _),h,add_zero,one_pow]

/-- The extra assertion about the kernel is essential. The matrix calculation
alone would prove this only in the elementary quotient. -/
theorem two_group (nil : MatrixNil n f)
    (central : ∀ z : St n R, change n f z = 1 → matrix n R z = 1 →
      ∃ b : ℕ, z ^ (2 ^ b) = 1) : IsPGroup 2 (change n f).ker := by
  intro g
  obtain ⟨a,ha⟩ := matrix_power f nil g
  have red : change n f (g.val ^ (2^a)) = 1 := by
    rw [map_pow,MonoidHom.mem_ker.mp g.property,one_pow]
  obtain ⟨b,hb⟩ := central _ red (by rw [map_pow,ha])
  refine ⟨a+b,Subtype.ext ?_⟩
  change g.val ^ (2 ^ (a+b)) = 1
  rw [pow_add,pow_mul,hb]

end Torsion

/-- The arithmetic of the two evaluations in [RF, §§4,6]. At dyadic lengths
the transfer is a power. A second evaluation at sufficiently large odd
lengths rules out any undetected element. -/
theorem transfer_two {G : Type*} [Group G] {z : G} {w : ℕ → G}
    (eventual : ∃ N, ∀ b ≥ N, w b = 1)
    (dyadic : ∀ k : ℕ, w (2^k) = z ^ (2^k)) :
    ∃ k : ℕ, z ^ (2^k) = 1 := by
  obtain ⟨N,hN⟩ := eventual
  exact ⟨N,(dyadic N).symm.trans (hN _ Nat.lt_two_pow_self.le)⟩

theorem transfer_detect {G : Type*} [Group G] {z : G} {w : ℕ → G}
    (eventual : ∃ N, ∀ b ≥ N, w b = 1)
    (dyadic : ∀ k : ℕ, w (2^k) = z ^ (2^k))
    (odd : ∀ N, ∃ L ≥ N, Odd L ∧ w L = z ^ L) : z = 1 := by
  obtain ⟨k,hk⟩ := transfer_two eventual dyadic
  obtain ⟨N,hN⟩ := eventual
  obtain ⟨L,hl,ho,he⟩ := odd N
  have hd : orderOf z ∣ L := orderOf_dvd_of_pow_eq_one (he.symm.trans (hN L hl))
  exact orderOf_eq_one_iff.mp (((Nat.coprime_two_right.mpr ho).pow_right k).coprime_dvd_left
    hd |>.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hk))

section Truncation
variable {Q : ℕ → Type} [∀ i, Ring (Q i)]
  (π : ∀ i, R →+* Q i)

/-- Separating coefficients separates every nonidentity matrix. -/
theorem invisible_matrix (sep : ∀ a : R, (∀ i, π i a = 0) → a = 0)
    (g : St n R) (miss : ∀ i, change n (π i) g = 1) : matrix n R g = 1 := by
  apply sub_eq_zero.mp
  ext i j
  apply sep
  intro d
  have eq : (π d).mapMatrix (matrix n R g - 1) = 0 := by
    rw [map_sub,natural,miss,map_one,map_one,sub_self]
  exact congrArg (fun M => M i j) eq

/-- This records the precise extra input about the stable group. The last
equality need only hold for elements missed by all finite truncations. -/
structure Transfers (n : ℕ) {A C : Type} [Ring A] [Ring C] (f : A →+* C)
    {D : ℕ → Type} [∀ i, Ring (D i)] (tr : ∀ i, A →+* D i) (G : Type) [Group G] where
  stab : St n A →* G
  injective : Function.Injective stab
  transfer : St n A → ℕ → G
  vanishes : ∀ z, change n f z = 1 → matrix n A z = 1 →
    ∃ N, ∀ b ≥ N, transfer z b = 1
  dyadic : ∀ z, change n f z = 1 → matrix n A z = 1 →
    ∀ k : ℕ, transfer z (2^k) = stab z ^ (2^k)
  byPhases : ∀ z, change n f z = 1 → matrix n A z = 1 →
    (∀ i, change n (tr i) z = 1) → ∀ N, ∃ L ≥ N, Odd L ∧ transfer z L = stab z ^ L

variable {G : Type} [Group G] {f : R →+* B} {π}
    (T : Transfers n f π G)

include T

theorem torsion [CharP R 2] [NeZero n] (nil : MatrixNil n f) :
    IsPGroup 2 (change n f).ker := by
  apply two_group f nil
  intro z hz hm
  obtain ⟨k,hk⟩ := transfer_two (T.vanishes z hz hm) (T.dyadic z hz hm)
  exact ⟨k,T.injective (by rw [map_pow,map_one,hk])⟩

theorem detect (sep : ∀ a : R, (∀ i, π i a = 0) → a = 0)
    (x y : (change n f).ker) (hxy : x ≠ y) :
    ∃ i, change n (π i) x.val ≠ change n (π i) y.val := by
  by_contra! h
  let z := x * y⁻¹
  have red := MonoidHom.mem_ker.mp z.property
  have miss (i : ℕ) : change n (π i) z.val = 1 := by
    change change n (π i) (x.val * y.val⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  have hm := invisible_matrix π sep _ miss
  have ht := transfer_detect (T.vanishes z.val red hm) (T.dyadic z.val red hm)
    (T.byPhases z.val red hm miss)
  exact hxy (mul_inv_eq_one.mp (Subtype.ext (T.injective (ht.trans (map_one T.stab).symm))))

theorem residual [∀ i, Finite (Q i)] (hn : 3 ≤ n)
    (sep : ∀ a : R, (∀ i, π i a = 0) → a = 0) :
    ∀ x y : (change n f).ker, x ≠ y →
      ∃ (H : Type) (_ : Group H) (_ : Finite H) (q : (change n f).ker →* H), q x ≠ q y := by
  intro x y h
  obtain ⟨i,hi⟩ := detect T sep x y h
  exact ⟨St n (Q i),inferInstance,finite_ring hn,(change n (π i)).comp
    (change n f).ker.subtype,hi⟩

end Truncation

end
end ShortGroups.Steinberg.Congruence
