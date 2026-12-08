import Mathlib.Algebra.Quaternion
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-! The diagonal Lorentz form and the sum of five squares have the same
representation counts modulo every q ≥ 2. Multiplication by a quaternion of
norm −1 reverses the sign of the last four squares simultaneously. -/

namespace MOResearchNotes.SixProductsFive

/-- Four squares representing q−1 give a quaternion of norm −1 modulo q. -/
theorem exists_negative_norm (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : Quaternion (ZMod q), Quaternion.normSq u = -1 := by
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares (q-1)
  refine ⟨⟨a,b,c,d⟩, ?_⟩
  rw [Quaternion.normSq_def']
  have hc := congrArg (Nat.cast : ℕ → ZMod q) he
  push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at hc
  simpa using hc

section
variable {R : Type*} [CommRing R]

/-- The inverse of left multiplication by u is left multiplication by −u̅. -/
def twist (u : Quaternion R) (hu : Quaternion.normSq u = -1) :
    Quaternion R ≃ Quaternion R where
  toFun x := u*x
  invFun x := (-star u)*x
  left_inv x := by
    change -star u * (u*x) = x
    rw [← mul_assoc,neg_mul,Quaternion.star_mul_self,hu]; simp
  right_inv x := by
    change u * (-star u*x) = x
    rw [← mul_assoc,mul_neg,Quaternion.self_mul_star,hu]; simp

/-- Split the first coordinate off and regard the others as a quaternion. -/
def coordinates : (Fin 5 → R) ≃ R × Quaternion R where
  toFun x := (x 0,⟨x 1,x 2,x 3,x 4⟩)
  invFun x := ![x.1,x.2.re,x.2.imI,x.2.imJ,x.2.imK]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,⟨b,c,d,e⟩⟩; rfl

def lorentz (x : Fin 5 → R) := x 0^2 - (x 1^2 + x 2^2 + x 3^2 + x 4^2)
def fiveSquares (x : Fin 5 → R) := x 0^2 + (x 1^2 + x 2^2 + x 3^2 + x 4^2)

def changeCoordinates (u : Quaternion R) (hu : Quaternion.normSq u = -1) :
    (Fin 5 → R) ≃ (Fin 5 → R) :=
  coordinates.trans (((Equiv.refl R).prodCongr (twist u hu)).trans coordinates.symm)

theorem changes_sign (u : Quaternion R) (hu : Quaternion.normSq u = -1) (x : Fin 5 → R) :
    fiveSquares (changeCoordinates u hu x) = lorentz x := by
  let z : Quaternion R := ⟨x 1, x 2, x 3, x 4⟩
  change x 0^2 + ((u*z).re^2 + (u*z).imI^2 + (u*z).imJ^2 + (u*z).imK^2) = _
  rw [← Quaternion.normSq_def', map_mul, hu, Quaternion.normSq_def']
  simp [lorentz,z,sub_eq_add_neg]

end

/-- The integral coordinate change from products to the Lorentz form. -/
def toLorentz (x : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3 + 2*x 4, x 0+x 4, x 1+x 4, x 2+x 4, x 3+x 4]

def tenProducts (x : Fin 5 → ℤ) :=
  x 0*(x 1+x 2+x 3+x 4) + x 1*(x 2+x 3+x 4) + x 2*(x 3+x 4) + x 3*x 4

theorem lorentz_products (x : Fin 5 → ℤ) : lorentz (toLorentz x) = 2*tenProducts x := by
  dsimp [toLorentz, lorentz, tenProducts]; ring

def coordinateSum (y : Fin 5 → ℤ) := y 0+y 1+y 2+y 3+y 4

def fromLorentz (y : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let t := (y 1+y 2+y 3+y 4-y 0)/2
  ![y 1-t,y 2-t,y 3-t,y 4-t,t]

/-- All integral points of even coordinate sum arise, with a unique preimage. -/
def evenLatticeEquiv : (Fin 5 → ℤ) ≃ {y : Fin 5 → ℤ // Even (coordinateSum y)} where
  toFun x := ⟨toLorentz x, x 0+x 1+x 2+x 3+3*x 4, by dsimp [coordinateSum,toLorentz]; ring⟩
  invFun y := fromLorentz y.1
  left_inv x := by
    change fromLorentz (toLorentz x) = x
    funext j
    fin_cases j <;> dsimp [toLorentz,fromLorentz] <;> omega
  right_inv y := by
    obtain ⟨y,k,hk⟩ := y
    apply Subtype.ext; funext j
    unfold coordinateSum at hk
    fin_cases j <;> dsimp [toLorentz,fromLorentz] <;> omega

/-- An equivalence on each fiber, including imprimitive residue vectors. -/
noncomputable def congruenceEquiv (q : ℕ) (hq : 2 ≤ q) (n : ZMod q) :
    {x : Fin 5 → ZMod q // lorentz x = n} ≃ {y : Fin 5 → ZMod q // fiveSquares y = n} := by
  classical
  let u := (exists_negative_norm q hq).choose
  have hu : Quaternion.normSq u = -1 := (exists_negative_norm q hq).choose_spec
  exact (changeCoordinates u hu).subtypeEquiv (fun x => by rw [changes_sign u hu x])

theorem equal_local_counts (q : ℕ) (hq : 2 ≤ q) (n : ZMod q) :
    Nat.card {x : Fin 5 → ZMod q // lorentz x = n} =
      Nat.card {y : Fin 5 → ZMod q // fiveSquares y = n} :=
  Nat.card_congr (congruenceEquiv q hq n)

end MOResearchNotes.SixProductsFive
