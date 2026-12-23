import ShortGroups.Vendor.Syntax
import Mathlib.Tactic.Tauto

/-!
Arithmetic expressions in the seven registers of the fixed interpreter.
The domain may already contain the side conditions of a branch. Pullback
changes the domain without changing the expression or its storage bound.
-/
namespace ShortGroups.Arithmetic
open OAI.SourceBurnside.Structured.Device
noncomputable section

structure Env (X : Type) where
  input : X → Fin 7 → ℕ
  cap : X → ℕ

namespace Env
variable {X Y : Type} (E : Env X)

def pull (f : Y → X) : Env Y := ⟨E.input ∘ f,E.cap ∘ f⟩
abbrev restrict (p : X → Prop) := E.pull (Subtype.val (p := p))
def Num (f : X → ℕ) := ∃ a : Formula (Fin 7), ∀ x,
  a.Exponents (E.cap x) (E.input x) ∧ a.eval (E.input x) = f x

open scoped Classical in
def Test (p : X → Prop) := E.Num fun x => if p x then 1 else 0
def Bit (b : X → Bool) := E.Test fun x => b x = true

theorem const (n : ℕ) : E.Num fun _ => n := ⟨.constant n,fun _ => ⟨trivial,rfl⟩⟩
theorem read (i : Fin 7) : E.Num fun x => E.input x i := ⟨.read i,fun _ => ⟨trivial,rfl⟩⟩
theorem fixed (p : Prop) : E.Test fun _ => p := by
  classical
  exact E.const (if p then 1 else 0)

variable {E} {f g : X → ℕ} {p q : X → Prop} {b c : X → Bool}

theorem Num.comp (h : E.Num f) (u : Y → X) : (E.pull u).Num fun x => f (u x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun x => ha (u x)⟩
theorem Test.comp (h : E.Test p) (u : Y → X) : (E.pull u).Test fun x => p (u x) := Num.comp h u
theorem Bit.comp (h : E.Bit b) (u : Y → X) : (E.pull u).Bit fun x => b (u x) := Test.comp h u

theorem Num.restrict (h : E.Num f) (p : X → Prop) : (E.restrict p).Num fun x => f x.val :=
  h.comp _
theorem Test.restrict (h : E.Test q) (p : X → Prop) : (E.restrict p).Test fun x => q x.val :=
  h.comp _
theorem Bit.restrict (h : E.Bit b) (p : X → Prop) : (E.restrict p).Bit fun x => b x.val :=
  h.comp _

theorem Num.congr (h : E.Num f) (e : ∀ x, f x = g x) : E.Num g := funext e ▸ h
theorem Test.congr (h : E.Test p) (e : ∀ x, p x ↔ q x) : E.Test q :=
  (show p = q from funext fun x => propext (e x)) ▸ h
theorem Bit.congr (h : E.Bit b) (e : ∀ x, b x = c x) : E.Bit c := funext e ▸ h

theorem Num.add (hf : E.Num f) (hg : E.Num g) : E.Num fun x => f x + g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.add a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]⟩⟩
theorem Num.sub (hf : E.Num f) (hg : E.Num g) : E.Num fun x => f x - g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.sub a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]⟩⟩
theorem Num.mul (hf : E.Num f) (hg : E.Num g) : E.Num fun x => f x * g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.mul a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]⟩⟩
theorem Num.div (hf : E.Num f) (hg : E.Num g) : E.Num fun x => f x / g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.div a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]⟩⟩
theorem Num.mod (hf : E.Num f) (hg : E.Num g) : E.Num fun x => f x % g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.mod a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]⟩⟩
theorem Num.pow (h : E.Num f) (m : ∀ x, f x ≤ E.cap x) : E.Num fun x => 2^f x := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.powTwo a,fun x => ⟨⟨(ha x).1,by rw [(ha x).2]; exact m x⟩,?_⟩⟩
  simp only [Formula.eval,(ha x).2]

theorem Num.le (hf : E.Num f) (hg : E.Num g) : E.Test fun x => f x ≤ g x := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.le a b,fun x => ⟨⟨(ha x).1,(hb x).1⟩,by simp only [Formula.eval,(ha x).2,(hb x).2]; split <;> simp_all⟩⟩

theorem Test.splitNum (h : E.Test p) (yes : (E.restrict p).Num fun x => f x.val)
    (no : (E.restrict (fun x => ¬p x)).Num fun x => f x.val) : E.Num f := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨y,hy⟩ := yes
  obtain ⟨n,hn⟩ := no
  refine ⟨.branch a y n,fun x => ?_⟩
  by_cases e : p x
  · have H := hy ⟨x,e⟩
    change y.Exponents (E.cap x) (E.input x) ∧ y.eval (E.input x) = f x at H
    simpa only [Formula.Exponents,Formula.eval,(ha x).2,if_pos e,Nat.one_ne_zero,if_false] using
      (show (a.Exponents (E.cap x) (E.input x) ∧ y.Exponents (E.cap x) (E.input x)) ∧
        y.eval (E.input x) = f x from ⟨⟨(ha x).1,H.1⟩,H.2⟩)
  · have H := hn ⟨x,e⟩
    change n.Exponents (E.cap x) (E.input x) ∧ n.eval (E.input x) = f x at H
    simpa only [Formula.Exponents,Formula.eval,(ha x).2,if_neg e,if_true] using
      (show (a.Exponents (E.cap x) (E.input x) ∧ n.Exponents (E.cap x) (E.input x)) ∧
        n.eval (E.input x) = f x from ⟨⟨(ha x).1,H.1⟩,H.2⟩)

theorem Test.splitTest (h : E.Test p) (yes : (E.restrict p).Test fun x => q x.val)
    (no : (E.restrict (fun x => ¬p x)).Test fun x => q x.val) : E.Test q :=
  h.splitNum yes no

theorem Test.ite [DecidablePred p] (h : E.Test p) (hf : E.Num f) (hg : E.Num g) :
    E.Num fun x => if p x then f x else g x :=
  h.splitNum ((hf.restrict p).congr fun x => (if_pos x.property).symm)
    ((hg.restrict _).congr fun x => (if_neg x.property).symm)

theorem Test.not (h : E.Test p) : E.Test fun x => ¬p x := by
  classical
  exact (h.ite (E.const 0) (E.const 1)).congr fun x => by by_cases hp : p x <;> simp [hp]

theorem Test.and (h : E.Test p) (k : E.Test q) : E.Test fun x => p x ∧ q x := by
  classical
  exact (h.ite k (E.const 0)).congr fun x => by by_cases hp : p x <;> simp [hp]

theorem Test.or (h : E.Test p) (k : E.Test q) : E.Test fun x => p x ∨ q x :=
  (h.not.and k.not).not.congr fun x => by tauto
theorem Test.imp (h : E.Test p) (k : E.Test q) : E.Test fun x => p x → q x :=
  (h.not.or k).congr fun x => by tauto
theorem Test.iff (h : E.Test p) (k : E.Test q) : E.Test fun x => p x ↔ q x :=
  ((h.imp k).and (k.imp h)).congr fun x => by tauto
theorem Num.lt (hf : E.Num f) (hg : E.Num g) : E.Test fun x => f x < g x :=
  ((hg.le hf).not).congr fun _ => not_le
theorem Num.eq (hf : E.Num f) (hg : E.Num g) : E.Test fun x => f x = g x :=
  ((hf.le hg).and (hg.le hf)).congr fun _ => le_antisymm_iff.symm

theorem Bit.toTest (h : E.Bit b) : E.Test fun x => b x = true := h
theorem Bit.toNum (h : E.Bit b) : E.Num fun x => (b x).toNat :=
  (h.toTest.ite (E.const 1) (E.const 0)).congr fun x => by cases b x <;> rfl
theorem Bit.eq (h : E.Bit b) (k : E.Bit c) : E.Test fun x => b x = c x :=
  (h.toTest.iff k.toTest).congr fun x => by cases b x <;> cases c x <;> decide

end Env
end
end ShortGroups.Arithmetic
