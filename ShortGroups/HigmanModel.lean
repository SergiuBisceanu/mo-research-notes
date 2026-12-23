import ShortGroups.Device
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
The separating representation. Coordinates of the free vector space are
(m, stack, h), with m a nonzero monoid element and h a group element.
The operator b saves m on the stack and starts with monoid coordinate 1.
The extra stack avoids any countability assumptions.
-/

namespace ShortGroups.Higman.Device
noncomputable section
open Classical

variable {H X A : Type} [Group H] (S : Device H X A)
local notation "𝕜" => ZMod 2

abbrev Cell := { m : S.M // m ≠ 0 }
abbrev Index := S.Cell × List S.Cell × H
abbrev V := S.Index →₀ 𝕜
abbrev Op := Module.End 𝕜 S.V

def tail := tailWord S.gen S.letter S.B
def mark := (S.L.map S.gen).prod
def read (w : List X) : H := (w.map S.eval).prod

theorem tail_cons (x : X) (w : List X) :
    S.tail (x :: w) = S.gen (S.letter x) * S.tail w := by
  simp [tail, tailWord, mul_assoc]

theorem one_ne : (1 : S.M) ≠ 0 := by
  intro h
  apply S.tail_ne []
  rw [← one_mul (tailWord _ _ _ _),h,zero_mul]

def vec (m : S.M) (l : List S.Cell) (h : H) : S.V :=
  if hm : m ≠ 0 then Finsupp.single (⟨m,hm⟩,l,h) 1 else 0

@[simp] theorem vec_zero (l : List S.Cell) (h : H) : S.vec 0 l h = 0 := by
  simp [vec]

theorem ext {f g : S.Op} (e : ∀ m l h, f (S.vec m l h) = g (S.vec m l h)) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨⟨m,hm⟩,l,h⟩ t
  have E := e m l h
  rw [vec,dif_pos hm] at E
  have eq := congrArg (fun v => t • v) E
  simpa only [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using eq

def build (f : S.Cell → List S.Cell → H → S.V) : S.Op :=
  Finsupp.linearCombination 𝕜 (fun p : S.Index => f p.1 p.2.1 p.2.2)

theorem build_vec (f : S.Cell → List S.Cell → H → S.V)
    {m : S.M} (hm : m ≠ 0) (l : List S.Cell) (h : H) :
    S.build f (S.vec m l h) = f ⟨m,hm⟩ l h := by
  simp only [build,vec,dif_pos hm,Finsupp.linearCombination_single,one_smul]

def act (m : S.M) := S.build (fun n l h => S.vec (m*n.val) l h)

@[simp] theorem act_vec (m n : S.M) (l : List S.Cell) (h : H) :
    S.act m (S.vec n l h) = S.vec (m*n) l h := by
  by_cases hn : n = 0
  · simp [hn]
  · exact S.build_vec _ hn l h

def left : S.M →* S.Op where
  toFun := S.act
  map_one' := S.ext fun m l h => by simp
  map_mul' m n := S.ext fun a l h => by simp [Module.End.mul_apply,mul_assoc]

@[simp] theorem left_vec (m n : S.M) (l : List S.Cell) (h : H) :
    S.left m (S.vec n l h) = S.vec (m*n) l h := S.act_vec m n l h

@[simp] theorem left_zero : S.left 0 = 0 :=
  S.ext fun m l h => by simp

def move (a : H) := S.build (fun n l h => S.vec n.val l (a*h))

@[simp] theorem move_vec (a : H) (n : S.M) (l : List S.Cell) (h : H) :
    S.move a (S.vec n l h) = S.vec n l (a*h) := by
  by_cases hn : n = 0
  · simp [hn]
  · exact S.build_vec _ hn l h

def translate : H →* S.Op where
  toFun := S.move
  map_one' := S.ext fun m l h => by simp
  map_mul' x y := S.ext fun m l h => by simp [Module.End.mul_apply,mul_assoc]

@[simp] theorem translate_vec (a : H) (n : S.M) (l : List S.Cell) (h : H) :
    S.translate a (S.vec n l h) = S.vec n l (a*h) := S.move_vec a n l h

theorem faithful : Function.Injective S.translate := by
  intro a b eq
  have e := congrArg (fun f : S.Op => f (S.vec 1 [] 1)) eq
  simp only [S.translate_vec, mul_one] at e
  simp only [vec, dif_pos S.one_ne] at e
  have p := Finsupp.single_left_injective (one_ne_zero : (1 : 𝕜) ≠ 0) e
  exact congrArg (fun j : S.Index => j.2.2) p

/-- The extra list records the old monoid index so b can be undone. -/
def store : S.Op := S.build (fun m l h => S.vec 1 (m::l) h)

def pop (l : List S.Cell) (h : H) : S.V :=
  match l with
  | [] => 0
  | m::rest => S.vec m.val rest h

@[simp] theorem translate_pop (a : H) (l : List S.Cell) (h : H) :
    S.translate a (S.pop l h) = S.pop l (a*h) := by
  cases l <;> simp [pop]

def observe (χ : List X → H) := S.build fun m l h =>
  if hw : ∃ w, m.val = S.tail w then S.pop l (χ hw.choose * h) else 0

theorem observe_at (χ : List X → H) (w : List X) (l : List S.Cell) (h : H) :
    S.observe χ (S.vec (S.tail w) l h) = S.pop l (χ w * h) := by
  have hw : ∃ u, S.tail w = S.tail u := ⟨w,rfl⟩
  have eq : w = hw.choose := S.tail_inj hw.choose_spec
  unfold observe
  have hn : S.tail w ≠ 0 := S.tail_ne w
  rw [S.build_vec _ hn,dif_pos hw,←eq]

theorem observe_bad (χ : List X → H) {m : S.M} (bad : ¬ ∃ w, m = S.tail w)
    (l : List S.Cell) (h : H) : S.observe χ (S.vec m l h) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · unfold observe
    rw [S.build_vec _ hm,dif_neg bad]

theorem observe_prefix (χ : List X → H) (x : X) (a : H)
    (e : ∀ w, χ (x::w) = a * χ w) :
    S.observe χ * S.left (S.gen (S.letter x)) = S.translate a * S.observe χ := by
  apply S.ext
  intro m l h
  by_cases hm : ∃ w, m = S.tail w
  · obtain ⟨w,rfl⟩ := hm
    simp only [Module.End.mul_apply, left_vec, ← tail_cons, observe_at, translate_pop,
      mul_assoc, e]
  · have hs : ¬ ∃ u, S.gen (S.letter x) * m = S.tail u := by
      rintro ⟨u,hu⟩
      obtain ⟨w,_,hw⟩ := S.peel x m u hu
      exact hm ⟨w,hw⟩
    rw [Module.End.mul_apply,Module.End.mul_apply,left_vec,S.observe_bad χ hs,
      S.observe_bad χ hm,map_zero]

theorem observe_bottom (χ : List X → H) (e : χ [] = 1) :
    S.observe χ * S.left (S.B.map S.gen).prod * S.store = 1 := by
  apply S.ext
  intro m l h
  by_cases hm : m = 0
  · simp [hm]
  have bt : (S.B.map S.gen).prod = S.tail [] := by simp [tail,tailWord]
  unfold store
  rw [Module.End.mul_apply,Module.End.mul_apply,S.build_vec _ hm,left_vec,
    mul_one,bt,observe_at,e,one_mul]
  rfl

def emit := S.observe S.read
def echo := S.observe (fun _ => 1)

def record := S.build fun m l h =>
  if hw : ∃ w, m.val = S.mark * S.tail w then
    S.pop l (S.read hw.choose * h) - S.pop l h
  else 0

theorem record_at (w : List X) (l : List S.Cell) (h : H) :
    S.record (S.vec (S.mark * S.tail w) l h) =
      S.pop l (S.read w * h) - S.pop l h := by
  by_cases hm : S.mark * S.tail w = 0
  · have he : S.read w = 1 := S.sound w hm
    simp [hm,he]
  have hw : ∃ u, S.mark * S.tail w = S.mark * S.tail u := ⟨w,rfl⟩
  have eq : w = hw.choose := S.tail_inj (S.isolate _ _ hw.choose_spec hm)
  unfold record
  rw [S.build_vec _ hm,dif_pos hw,←eq]

theorem record_bad {m : S.M} (bad : ¬ ∃ w, m = S.tail w)
    (l : List S.Cell) (h : H) : S.record (S.vec (S.mark * m) l h) = 0 := by
  by_cases hm : S.mark * m = 0
  · simp [hm]
  · have hw : ¬ ∃ w, S.mark * m = S.mark * S.tail w := by
      rintro ⟨w,hw⟩
      exact bad ⟨w,S.isolate m w hw hm⟩
    unfold record
    rw [S.build_vec _ hm,dif_neg hw]

theorem record_mark : S.record * S.left S.mark = S.emit - S.echo := by
  apply S.ext
  intro m l h
  rw [Module.End.mul_apply,left_vec,LinearMap.sub_apply,emit,echo]
  by_cases hm : ∃ w, m = S.tail w
  · obtain ⟨w,rfl⟩ := hm
    rw [record_at,observe_at,observe_at,one_mul]
  · rw [S.record_bad hm,S.observe_bad _ hm,S.observe_bad _ hm,sub_zero]


end
end ShortGroups.Higman.Device
