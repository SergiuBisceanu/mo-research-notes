import ShortGroups.Query
import ShortGroups.FieldTests
import ShortGroups.Vendor.Formulas.ClauseEncoding

/-!
Parallel copies of the same tableau. The first row of guesses is shared.
Each remaining row is the private transcript of one copy. Every input
wire either names a physical bit or supplies a known bit of the copy number.
-/
namespace ShortGroups.Raw.Standard.Wiring
open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open Label Block Arithmetic
noncomputable section

abbrev Wire (g : ℕ) := Bool ⊕ Addr g

variable {g h q : ℕ}

/-- The first four fields are sign tracks, then the four mutable words,
a common witness, the copy number, and two flags. -/
def source (g j i : ℕ) : Wire g :=
  if h0 : i < g then .inr (.sign false ⟨i,h0⟩ false)
  else if h1 : i < 2*g then .inr (.sign false ⟨i-g,by omega⟩ true)
  else if h2 : i < 3*g then .inr (.sign true ⟨i-2*g,by omega⟩ false)
  else if h3 : i < 4*g then .inr (.sign true ⟨i-3*g,by omega⟩ true)
  else if h4 : i < 104*g then .inr (.slot false false ⟨i-4*g,by omega⟩)
  else if h5 : i < 204*g then .inr (.slot false true ⟨i-104*g,by omega⟩)
  else if h6 : i < 304*g then .inr (.slot true false ⟨i-204*g,by omega⟩)
  else if h7 : i < 404*g then .inr (.slot true true ⟨i-304*g,by omega⟩)
  else if i < 414*g then .inr (.guess (i-404*g))
  else if i < 415*g then .inl (decide (j / 2^(i-414*g) % 2 = 1))
  else if i = 415*g then .inr .mode
  else if i = 415*g+1 then .inr .arity
  else .inl false

def route (g j : ℕ) : Address q → Wire g
  | .data _ _ p => source g j p.val
  | .certificate p => .inr (.guess ((j+1)*q+p.val))

def read : Wire g → Addr g
  | .inl _ => .mode
  | .inr a => a

def supply : Wire g → Bool → Bool
  | .inl b, _ => b
  | .inr _, b => b

def convert (g j : ℕ) (c : FiniteTable.Clause q) : Standard.Clause g where
  read i := read (route g j (c.address i))
  test r := c.truth (fun i => Addressable.bit (supply (route g j (c.address i)) (r i)))

def blank (g : ℕ) : Standard.Clause g := ⟨fun _ => .mode,fun _ => true⟩

abbrev count (h : ℕ) := 2^(h/2)
abbrev Base (h : ℕ) := Fin (count h) → FiniteTable.Clause (count h)
def array (c : Base h) : TestsAt h (2*h) := fun i =>
  if i.val / count h + 1 < count h then
    convert (2*h) (i.val / count h) (c ⟨i.val % count h,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  else blank (2*h)

structure Simple {X : Type} (E : Env X) {h : X → ℕ} (c : ∀ x, Base (h x)) : Prop where
  address : ∀ (i : ∀ x, Fin (count (h x))), (E.Num fun x => (i x).val) →
    ∀ j k, E.Num fun x => AddressFormula.record ((c x (i x)).address j) k
  test : ∀ (i : ∀ x, Fin (count (h x))), (E.Num fun x => (i x).val) →
    ∀ r, E.Bit fun x => (c x (i x)).truth r

end
end ShortGroups.Raw.Standard.Wiring
