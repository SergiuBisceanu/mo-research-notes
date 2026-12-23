/- Adapted from openai/math, PeriodicGroups/Steinberg/PresentationModel (Apache-2.0),
revision 25d68c071b4859f800ddbe07a3d51f37830104d2. Uses the ShortGroups
Steinberg presentation and the Lean 4.24 API. See ../LICENSE. -/
import ShortGroups.Congruence

namespace OAI
section
universe u v
namespace SourceBurnside
open ShortGroups.Steinberg

abbrev Root := ShortGroups.Steinberg.Root
abbrev Steinberg := ShortGroups.Steinberg.St

abbrev Generator (n : ℕ) (R : Type u) := Root n × R

def bracket {G : Type u} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

@[simp] theorem map_bracket {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) (a b : G) : f (bracket a b) = bracket (f a) (f b) := by
  simp [bracket]

theorem bracket_eq_one_iff {G : Type u} [Group G] (a b : G) :
    bracket a b = 1 ↔ Commute a b := by
  simp only [bracket, mul_inv_eq_iff_eq_mul, one_mul]
  rfl

namespace Steinberg

variable {n : ℕ} {R : Type u} [Ring R]

def x (p : Root n) (a : R) : Steinberg n R := (roots n R).x p a

@[simp] theorem x_add (p : Root n) (a b : R) : x p (a + b) = x p a * x p b := by
  exact (roots n R).add p a b

@[simp] theorem x_zero (p : Root n) : x p (0 : R) = 1 := by
  have h := x_add p (0 : R) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

@[simp] theorem x_neg (p : Root n) (a : R) : x p (-a) = (x p a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← x_add, add_neg_cancel, x_zero]

theorem x_commute (p q : Root n) (h₁ : p.col ≠ q.row) (h₂ : p.row ≠ q.col)
    (a b : R) : Commute (x p a) (x q b) := by
  exact (roots n R).commute p q h₁ h₂ a b
theorem x_mul (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : R) :
    bracket (x ⟨i, j, hij⟩ a) (x ⟨j, k, hjk⟩ b) = x ⟨i, k, hik⟩ (a * b) := by
  exact (roots n R).bracket i j k hij hjk hik a b

def lift {G : Type v} [Group G] (f : Root n → R → G)
    (ha : ∀ p a b, f p (a + b) = f p a * f p b)
    (hc : ∀ p q, p.col ≠ q.row → p.row ≠ q.col → ∀ a b, Commute (f p a) (f q b))
    (hm : ∀ i j k hij hjk hik a b,
      bracket (f ⟨i, j, hij⟩ a) (f ⟨j, k, hjk⟩ b) = f ⟨i, k, hik⟩ (a * b)) :
    Steinberg n R →* G :=
  Family.lift { x := f, add := ha, commute := fun p q h g a b => (hc p q h g a b).eq
                prod := by
                  intro i j k ij jk ik a b
                  have h := hm i j k ij jk ik a b
                  rw [bracket, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at h
                  rw [h, mul_assoc] }

@[simp] theorem lift_x {G : Type v} [Group G] (f : Root n → R → G) ha hc hm
    (p : Root n) (a : R) : lift f ha hc hm (x p a) = f p a :=
  by unfold lift x; rw [Family.lift_x]

@[ext] theorem hom_ext {G : Type v} [Group G] {f g : Steinberg n R →* G}
    (h : ∀ p a, f (x p a) = g (x p a)) : f = g := by
  apply PresentedGroup.ext
  rintro ⟨p, a⟩
  exact h p a

theorem closure_range_x : Subgroup.closure (Set.range (fun g : Generator n R => x g.1 g.2)) = ⊤ :=
  PresentedGroup.closure_range_of _

def map {S : Type v} [Ring S] (f : R →+* S) : Steinberg n R →* Steinberg n S :=
  ((roots n S).pull f).lift

@[simp] theorem map_x {S : Type v} [Ring S] (f : R →+* S) (p : Root n) (a : R) :
    map f (x p a) = x p (f a) := by
  unfold map x; rw [Family.lift_x]; rfl

end Steinberg
theorem single_apply {m n : Type*} [DecidableEq m] [DecidableEq n] {A : Type*} [Zero A]
    (i : m) (j : n) (a : A) (s : m) (t : n) :
    Matrix.single i j a s t = if i = s ∧ j = t then a else 0 := by
  by_cases h : i = s ∧ j = t
  · obtain ⟨rfl,rfl⟩ := h; simp
  · rw [if_neg h]
    apply Matrix.single_apply_of_ne
    exact h

namespace Elementary

variable {n : ℕ} {R : Type u} [Ring R]

theorem single_neg (i j : Fin n) (a : R) :
    Matrix.single i j (-a) = -Matrix.single i j a := by
  exact map_neg (Matrix.singleAddMonoidHom i j) a

def e (p : Root n) (a : R) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := 1 + Matrix.single p.row p.col a
  inv := 1 + Matrix.single p.row p.col (-a)
  val_inv := by simp [add_mul, mul_add, p.ne.symm, single_neg, add_assoc]
  inv_val := by simp [add_mul, mul_add, p.ne.symm, single_neg, add_assoc]

@[simp] theorem coe_e (p : Root n) (a : R) :
    ↑(e p a) = 1 + Matrix.single p.row p.col a := rfl

@[simp] theorem e_add (p : Root n) (a b : R) : e p (a + b) = e p a * e p b := by
  apply Units.ext
  simp [coe_e, add_mul, mul_add, p.ne.symm, Matrix.single_add, add_assoc]

@[simp] theorem e_zero (p : Root n) : e p (0 : R) = 1 := by
  apply Units.ext
  simp

@[simp] theorem e_inv (p : Root n) (a : R) : (e p a)⁻¹ = e p (-a) := by
  apply Units.ext
  rfl

theorem e_commute (p q : Root n) (h₁ : p.col ≠ q.row) (h₂ : p.row ≠ q.col)
    (a b : R) : Commute (e p a) (e q b) := by
  change e p a * e q b = e q b * e p a
  apply Units.ext
  simp only [Units.val_mul, coe_e, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ h₁,
    Matrix.single_mul_single_of_ne _ _ _ _ h₂.symm]
  abel

theorem e_mul (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : R) :
    bracket (e ⟨i, j, hij⟩ a) (e ⟨j, k, hjk⟩ b) = e ⟨i, k, hik⟩ (a * b) := by
  apply Units.ext
  simp only [bracket, e_inv, Units.val_mul, coe_e]
  simp only [add_mul, mul_add, one_mul, mul_one]
  simp [hij.symm, hjk.symm, hik.symm, single_neg]
  abel

def representation : Steinberg n R →* (Matrix (Fin n) (Fin n) R)ˣ :=
  Steinberg.lift e e_add e_commute e_mul

@[simp] theorem representation_x (p : Root n) (a : R) :
    representation (Steinberg.x p a) = e p a := Steinberg.lift_x _ _ _ _ _ _



theorem to_matrix {R : Type} [Ring R] (g : Steinberg n R) : (representation g).val = Congruence.matrix n R g := by
  have e : (representation (n:=n) (R:=R)) = (Congruence.matrices n R).lift := by
    apply Steinberg.hom_ext
    intro p a
    rw [representation_x, Steinberg.x, Family.lift_x]
    exact Units.ext rfl
  rw [e]; rfl

end Elementary
end SourceBurnside
end
end OAI
