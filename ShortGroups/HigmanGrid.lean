import ShortGroups.Tietze
import Mathlib.Algebra.Group.End
import Mathlib.Data.Int.Basic

/-!
Three permutations suffice to recover countably many prescribed group
elements by explicitly given words.

A column i carries the element pᵢ on its upper half, and acts trivially
on the lower half. After moving that column to the origin, the commutator
with a vertical shift restricted to the central column acts by pᵢ at
the origin and nowhere else.
-/
namespace ShortGroups.Higman.Grid
noncomputable section

open Equiv Paper

abbrev X := Fin 3 × Bool
def bar (x : X) : X := (x.1,!x.2)
abbrev Point (G : Type) := ℤ × ℤ × G
abbrev Acting (G : Type) := Perm (Point G)

variable {G : Type} [Group G]

def point (g : G) : Acting G where
  toFun := fun (i,j,x) => (i,j,if i = 0 ∧ j = 0 then g*x else x)
  invFun := fun (i,j,x) => (i,j,if i = 0 ∧ j = 0 then g⁻¹*x else x)
  left_inv := by
    rintro ⟨i,j,x⟩
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  right_inv := by
    rintro ⟨i,j,x⟩
    by_cases h : i = 0 ∧ j = 0 <;> simp [h]

theorem point_apply (g : G) (i j : ℤ) (x : G) :
    point g (i,j,x) = (i,j,if i = 0 ∧ j = 0 then g*x else x) := rfl

def embed : G →* Acting G where
  toFun := point
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,j,x⟩
    simp [point_apply]
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,j,x⟩
    by_cases e : i = 0 ∧ j = 0 <;> simp [point_apply,e,mul_assoc]

theorem injective : Function.Injective (embed : G →* Acting G) := by
  intro g h e
  have t := congrArg (fun f : Acting G => f (0,0,1)) e
  change point g (0,0,1) = point h (0,0,1) at t
  simpa [point_apply] using t

variable (G) in
omit [Group G] in
def horiz : Acting G where
  toFun := fun (i,j,x) => (i+1,j,x)
  invFun := fun (i,j,x) => (i-1,j,x)
  left_inv := by rintro ⟨i,j,x⟩; simp
  right_inv := by rintro ⟨i,j,x⟩; simp

variable (G) in
omit [Group G] in
def vert : Acting G where
  toFun := fun (i,j,x) => (i,if i = 0 then j+1 else j,x)
  invFun := fun (i,j,x) => (i,if i = 0 then j-1 else j,x)
  left_inv := by rintro ⟨i,j,x⟩; by_cases e : i = 0 <;> simp [e]
  right_inv := by rintro ⟨i,j,x⟩; by_cases e : i = 0 <;> simp [e]

variable (p : ℕ → G)

def stripe : Acting G where
  toFun := fun (i,j,x) => (i,j,if 0 ≤ j then p i.toNat*x else x)
  invFun := fun (i,j,x) => (i,j,if 0 ≤ j then (p i.toNat)⁻¹*x else x)
  left_inv := by rintro ⟨i,j,x⟩; by_cases e : 0 ≤ j <;> simp [e]
  right_inv := by rintro ⟨i,j,x⟩; by_cases e : 0 ≤ j <;> simp [e]

omit [Group G] in
theorem horiz_pow (n : ℕ) (i j : ℤ) (x : G) :
    (horiz G ^ n) (i,j,x) = (i+n,j,x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih]
    change (i+↑n+1,j,x) = (i+↑(n+1),j,x)
    simp [add_assoc]

omit [Group G] in
theorem horiz_inv (n : ℕ) (i j : ℤ) (x : G) :
    ((horiz G)⁻¹ ^ n) (i,j,x) = (i-n,j,x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih]
    change (i-↑n-1,j,x) = (i-↑(n+1),j,x)
    simp [sub_sub]

omit [Group G] in
theorem vert_apply (i j : ℤ) (x : G) :
    vert G (i,j,x) = (i,if i = 0 then j+1 else j,x) := rfl

def selected (n : ℕ) := (horiz G)⁻¹ ^ n * stripe p * horiz G ^ n

theorem selected_apply (n : ℕ) (i j : ℤ) (x : G) :
    selected p n (i,j,x) = (i,j,if 0 ≤ j then p (i+n).toNat*x else x) := by
  have f (i j : ℤ) (x : G) :
      stripe p (i,j,x) = (i,j,if 0 ≤ j then p i.toNat*x else x) := rfl
  simp only [selected,Perm.mul_apply,horiz_pow,f,horiz_inv,add_sub_cancel_right]

/-- At height -1 the vertical shift crosses the boundary of the stripe.
This is the only point where the two actions fail to commute. -/
theorem square (n : ℕ) :
    selected p n * vert G = embed (p n) * (vert G * selected p n) := by
  apply Equiv.ext
  rintro ⟨i,j,x⟩
  change _ = (point (p n) * (vert G * selected p n)) (i,j,x)
  by_cases e : i = 0
  · subst i
    by_cases f : 0 ≤ j
    · simp [selected_apply,vert_apply,point_apply,f,
        show 0 ≤ j+1 by omega,show j+1 ≠ 0 by omega]
    · by_cases d : j+1 = 0
      · simp [selected_apply,vert_apply,point_apply,f,d]
      · simp [selected_apply,vert_apply,point_apply,f,d,show ¬ 0 ≤ j+1 by omega]
  · simp [selected_apply,vert_apply,point_apply,e]

def eval (x : X) : Acting G :=
  let v := if x.1 = 0 then horiz G else if x.1 = 1 then vert G else stripe p
  if x.2 then v else v⁻¹

theorem inverse (x : X) : eval p (bar x) = (eval p x)⁻¹ := by
  rcases x with ⟨i,_|_⟩ <;> simp [eval,bar]

def column (n : ℕ) : List X :=
  List.replicate n (0,false) ++ [(2,true)] ++ List.replicate n (0,true)

def flip (u : List X) : List X := u.reverse.map bar

def name (n : ℕ) : List X :=
  column n ++ [(1,true)] ++ flip (column n) ++ [(1,false)]

def spell (e : ℕ → ℕ) (x : ℕ × Bool) :=
  if x.2 then name (e x.1) else flip (name (e x.1))

def expand (e : ℕ → ℕ) (w : Word ℕ) := w.flatMap (spell e)

theorem column_value (n : ℕ) : ((column n).map (eval p)).prod = selected p n := by
  simp only [column,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    List.prod_append,List.prod_replicate,List.prod_cons,List.prod_nil,mul_one]
  rfl

variable {K : Type} [Group K] (g : X → K) (eg : ∀ x, g (bar x) = (g x)⁻¹)

include eg in
theorem flip_value (u : List X) :
    ((flip u).map g).prod = (u.map g).prod⁻¹ := by
  simp [flip,Function.comp_def,eg,List.prod_inv_reverse]

theorem name_value (n : ℕ) : ((name n).map (eval p)).prod = embed (p n) := by
  simp only [name,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
    List.prod_nil,mul_one,column_value,flip_value _ (inverse p)]
  change selected p n * vert G * (selected p n)⁻¹ * (vert G)⁻¹ = _
  rw [square,←mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]

include eg in
theorem expand_value (e : ℕ → ℕ) (w : Word ℕ) :
    ((expand e w).map g).prod = value (fun i => ((name (e i)).map g).prod) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨i,_|_⟩ <;>
      simp only [expand,List.flatMap_cons,List.map_append,List.prod_append,spell,flip_value _ eg,
        Bool.false_eq_true,if_false,if_true,value,List.map_cons,List.prod_cons] at ih ⊢ <;>
      rw [ih] <;> rfl

theorem expand_eval (e : ℕ → ℕ) (w : Word ℕ) :
    ((expand e w).map (eval p)).prod = embed (value (p ∘ e) w) := by
  rw [expand_value _ (inverse p),map_value]
  apply congrArg (fun f => value f w)
  exact funext fun _ => name_value p _


end
end ShortGroups.Higman.Grid
