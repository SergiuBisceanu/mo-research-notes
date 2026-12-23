import ShortGroups.StabilityAction

/-!
The action on lifted columns restricts over the distinguished column
to the left regular action of the smaller Steinberg group. In particular
stabilization is injective.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

namespace Data
variable (D : Data n R) [CharP R 2]

def step (p : Root (n+1)) (a : R) : Equiv.Perm D.State where
  toFun := D.move p a
  invFun := D.move p (-a)
  left_inv y := by rw [←move_add,neg_add_cancel,move_zero]
  right_inv y := by rw [←move_add,add_neg_cancel,move_zero]

def roots : ShortGroups.Steinberg.Family (n+1) R (Equiv.Perm D.State) where
  x := D.step
  add p a b := Equiv.ext (D.move_add p a b)
  commute p q h k a b := Equiv.ext (D.move_commute p q h k a b)
  prod i j k ij jk ik a b := Equiv.ext (D.move_mul i j k ij jk ik a b)

def action : St (n+1) R →* Equiv.Perm D.State := D.roots.lift

theorem action_root (p : Root (n+1)) (a : R) (y : D.State) :
    D.action (x p a) y = D.move p a y :=
  DFunLike.congr_fun (D.roots.lift_x p a) y

def old (p : Root n) := p.map (coordinateIndex n) (coordinateIndex_injective n)

omit [CharP R 2] in
theorem old_origin (p : Root n) (a : R) :
    D.go (x (old p) a) D.origin = D.origin := by
  apply Subtype.ext
  funext i
  rw [go_root]
  simp [origin,old,OAI.SourceBurnside.Root.map,coordinateIndex_ne_spare]

omit [CharP R 2] in
theorem part_origin (s : Fin n) (p : Root n) (a : R) :
    D.part s (old p) a D.origin = x p a := by
  rw [part,old_origin,section_origin,inv_one,one_mul,mul_one]
  change elem (put s (index p.row)) (put s (index p.col)) a = _
  rw [put_index,put_index,elem_eq p.ne]

theorem lift_origin (p : Root n) (a : R) :
    D.lift (old p) a D.origin = x p a := by
  obtain ⟨s,t,hs,ht,st⟩ := D.two (old p) a D.origin
  have E := D.lift_agree hs
  have F := D.lift_agree ht
  rw [part_origin] at E F
  exact Agree.unique st E F

theorem on_fiber (g : St n R) (z : St n R) :
    D.action (padSteinberg g) (D.origin,z) = (D.origin,g*z) := by
  have hg : g ∈ Subgroup.closure (Set.range fun t : Root n × R => x t.1 t.2) := by
    rw [closure_range_x]; trivial
  induction hg using Subgroup.closure_induction generalizing z with
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul,map_mul,Equiv.Perm.mul_apply,hb,ha,mul_assoc]
  | inv a _ ha =>
    rw [map_inv,map_inv]
    apply (D.action (padSteinberg a)).injective
    rw [Equiv.Perm.apply_inv_self,ha,mul_inv_cancel_left]
  | mem _ h =>
    obtain ⟨⟨p,a⟩,rfl⟩ := h
    change D.action (padSteinberg (x p a)) _ = _
    rw [padSteinberg,coordinateMap_x,action_root]
    change (D.go (x (old p) a) D.origin,D.lift (old p) a D.origin * z) = _
    rw [old_origin,lift_origin]

include D in
theorem faithful : Function.Injective (padSteinberg (n := n) (R := R)) := by
  intro g h e
  have f := D.on_fiber g 1
  rw [e,D.on_fiber,mul_one,mul_one] at f
  exact (congrArg Prod.snd f).symm

end Data

theorem pad_injective [CharP R 2] (hn : 12 ≤ n) (e : R →+* ZMod 2)
    (unit : ∀ a, e a = 1 → IsUnit a) :
    Function.Injective (padSteinberg (n := n) (R := R)) :=
  (Data.mk hn e unit).faithful


end
end ShortGroups.Stability
