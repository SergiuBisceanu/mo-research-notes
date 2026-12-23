import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
A finite family of relations turns a nilpotence question about the product
X_w into a zero question about a single word. The converse uses the left
shift on a tree of strings. Only the path of suffixes of w is visited.
-/
namespace ShortGroups.Reader
noncomputable section

variable {L D : Type} [Ring D]

structure Data (L D : Type) [Ring D] where
  X : L → D
  s : L → D
  left : D
  right : D
  P : D
  Q : D

structure Laws (d : Data L D) : Prop where
  start : d.left * d.P = d.left * d.Q
  finish : d.P * d.right = d.Q * d.right
  forward : ∀ a, d.P * d.s a = d.X a * d.s a * d.P
  back : ∀ a, d.Q * d.s a = d.s a * d.Q
  pass : ∀ a b, Commute (d.s a) (d.X b)
  exit : ∀ b, Commute d.left (d.X b)

variable (d : Data L D)

def run (w : List L) := d.left * d.Q * (w.map d.s).prod * d.right

theorem commute_prod (x : D) (A : L → D) (hx : ∀ a, Commute x (A a)) (w : List L) :
    Commute x (w.map A).prod := by
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih => exact (hx a).mul_right ih

theorem pass (h : Laws d) (w : List L) :
    d.P * (w.map d.s).prod = (w.map d.X).prod * (w.map d.s).prod * d.P := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← mul_assoc,h.forward,mul_assoc,ih]
    simp only [← mul_assoc]
    rw [mul_assoc (d.X a) (d.s a), (commute_prod _ _ (h.pass a) w).eq]
    simp only [mul_assoc]

theorem loop (h : Laws d) (w : List L) :
    run d w = (w.map d.X).prod * run d w := by
  let x := (w.map d.X).prod
  let s := (w.map d.s).prod
  have hQ : Commute d.Q s := commute_prod d.Q d.s (fun a => h.back a) w
  have hL : Commute d.left x := commute_prod d.left d.X h.exit w
  change d.left * d.Q * s * d.right = x * (d.left * d.Q * s * d.right)
  conv_lhs =>
    rw [← h.start,mul_assoc d.left d.P,show d.P * s = x * s * d.P from pass d h w,
      ← mul_assoc _ _ d.P,mul_assoc _ d.P,h.finish,← mul_assoc d.left x,hL.eq]
  simp only [mul_assoc]
  rw [← mul_assoc s,hQ.symm.eq]
  simp only [mul_assoc]

theorem stops (h : Laws d) (w : List L) (nil : IsNilpotent (w.map d.X).prod) :
    run d w = 0 := by
  obtain ⟨k,hk⟩ := nil
  suffices ∀ j : ℕ, (w.map d.X).prod ^ j * run d w = run d w by
    simpa [hk] using (this k).symm
  intro j
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_assoc,ih,← loop d h]

section Path
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [DecidableEq L]
abbrev End (k V : Type) [Field k] [AddCommGroup V] [Module k V] := Module.End k V
abbrev Space (L V : Type) := List L → V

def diag (f : List L → End k V) : End k (Space L V) where
  toFun v u := f u (v u)
  map_add' v x := by ext u; exact map_add (f u) _ _
  map_smul' r v := by ext u; exact map_smul (f u) _ _

def put (a : L) : End k (Space L V) where
  toFun v
    | [] => 0
    | b::u => if a = b then v u else 0
  map_add' v x := by
    ext t
    cases t with
    | nil => exact (zero_add _).symm
    | cons b u => by_cases h : a = b <;> simp [h]
  map_smul' r v := by
    ext t
    cases t with
    | nil => exact (smul_zero r).symm
    | cons b u => by_cases h : a = b <;> simp [h]

def project (w : List L) : End k (Space L V) :=
  diag fun u => if w = u then 1 else 0

def path (Y : L → End k V) (q : End k V) (w : List L) : Data L (End k (Space L V)) where
  X a := diag fun _ => Y a
  s := put
  left := project w
  right := project []
  P := diag fun u => (u.map Y).prod * q
  Q := diag fun _ => q

variable {Y : L → End k V} {q : End k V} {w : List L}

omit [DecidableEq L] in
@[simp] theorem diag_apply (f : List L → End k V) (v : Space L V) (u : List L) :
    diag f v u = f u (v u) := rfl
@[simp] theorem put_nil (v : Space L V) (a : L) : put (k := k) (V := V) a v [] = 0 := rfl
@[simp] theorem put_cons (v : Space L V) (a b : L) (u : List L) :
    put (k := k) (V := V) a v (b::u) = if a = b then v u else 0 := rfl

theorem path_laws (fixed : (w.map Y).prod * q = q) : Laws (path Y q w) := by
  constructor
  · ext v t
    by_cases h : w = t
    · subst t
      simp [path,project,fixed]
    · simp [path,project,h]
  · ext v t
    cases t <;> simp [path,project]
  · intro a
    ext v t
    cases t with
    | nil => simp [path]
    | cons b t => by_cases h : a = b <;> simp [path,h]
  · intro a
    ext v t
    cases t with
    | nil => simp [path]
    | cons b t => by_cases h : a = b <;> simp [path,h]
  · intro a b
    change _ * _ = _ * _
    ext v t
    cases t with
    | nil => simp [path]
    | cons c t => by_cases h : a = c <;> simp [path,h]
  · intro b
    change _ * _ = _ * _
    ext v t
    by_cases h : w = t <;> simp [path,project,h]

theorem put_all (u : List L) (v : Space L V) :
    ((u.map (put (k := k) (V := V))).prod v) u = v [] := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

theorem path_ne (Y : L → End k V) (hq : q ≠ 0) (w : List L) : run (path Y q w) w ≠ 0 := by
  intro h
  apply hq
  ext x
  have e := congrArg (fun T : End k (Space L V) => T (fun _ => x) w) h
  simpa [run,path,project,put_all] using e

end Path
end
end ShortGroups.Reader
