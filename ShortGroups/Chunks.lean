import ShortGroups.LabelCode
import ShortGroups.Arithmetic
import Mathlib.Tactic.Ring

/-! Little-endian numbers, concatenation and slices of raw label words. -/

namespace ShortGroups.Label.Encoding.Codec

open Arithmetic
variable {m n : ℕ}

theorem value_lt (b : Vec n) : value b < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [next_value,Nat.bit_val,pow_succ]
    have := ih (Fin.tail b)
    cases b 0 <;> simp <;> omega

theorem value_inj : Function.Injective (value (n := n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro b c e
    rw [next_value,next_value,Nat.bit_val,Nat.bit_val] at e
    have pair : b 0 = c 0 ∧ value (Fin.tail b) = value (Fin.tail c) := by
      cases hb : b 0 <;> cases hc : c 0 <;> simp [hb,hc] at * <;> omega
    funext j
    refine Fin.cases pair.1 (fun i => ?_) j
    exact congrFun (ih pair.2) i

theorem cat (x : Vec m) (y : Vec n) :
    value (Fin.append x y) = value x + 2^m * value y := by
  induction m with
  | zero =>
    have e : Fin.append x y = y ∘ (Fin.cast (Nat.zero_add n)) := by
      funext i
      have u := Fin.append_right x y (Fin.cast (Nat.zero_add n) i)
      rw [show Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) = i by ext; simp] at u
      exact u
    have H {t : ℕ} (a : t = n) : value (y ∘ Fin.cast a) = value y := by subst t; rfl
    rw [e,H,pow_zero,one_mul,show value x = 0 from rfl,Nat.zero_add (value y)]
  | succ m ih =>
    have eq (k : ℕ) (e : k = m+1+n) :
        value ((Fin.append x y) ∘ Fin.cast e) = value x + 2^(m+1) * value y := by
      have v : k = (m+n)+1 := by omega
      cases v
      let z := Fin.append x y ∘ Fin.cast e
      have hz : z 0 = x 0 := (Fin.append_left x y 0)
      have ht : Fin.tail z = Fin.append (Fin.tail x) y := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact Fin.append_left x y j.succ
        · rw [Fin.append_right]
          change Fin.append x y (Fin.cast e (Fin.natAdd m j).succ) = _
          rw [show Fin.cast e (Fin.natAdd m j).succ = Fin.natAdd (m+1) j by ext; simp; omega]
          exact Fin.append_right _ _ _
      change value z = _
      rw [next_value,hz,ht,ih,next_value (n:=m) x,Nat.bit_val,Nat.bit_val,pow_succ]
      ring
    exact eq _ rfl

theorem split (x : Vec (m+n)) :
    value x = value (fun i : Fin m => x (Fin.castAdd n i)) +
      2^m * value (fun i : Fin n => x (Fin.natAdd m i)) := by
  rw [←cat]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

theorem val_left (x : Vec (m+n)) :
    value (fun i : Fin m => x (Fin.castAdd n i)) = value x % 2^m := by
  conv => rhs; rw [split (m:=m) (n:=n) x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (value_lt _)]

theorem val_right (x : Vec (m+n)) :
    value (fun i : Fin n => x (Fin.natAdd m i)) = value x / 2^m := by
  conv => rhs; rw [split (m:=m) (n:=n) x, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (value_lt _),zero_add]

theorem val_ext (a : Vec m) (b : Vec n) (le : m ≤ n)
    (he : ∀ i, b (Fin.castLE le i) = a i)
    (hp : ∀ i, m ≤ i.val → b i = false) : value b = value a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have z : value (fun i : Fin k => b (Fin.natAdd m i)) = 0 := by
    have e : (fun i : Fin k => b (Fin.natAdd m i)) = binary k 0 := by
      have hh (t : ℕ) : binary t 0 = fun _ => false := by
        induction t with
        | zero => exact Subsingleton.elim _ _
        | succ t ih =>
          rw [next_binary,show Nat.div2 0 = 0 by rfl,ih]
          funext j
          exact Fin.cases rfl (fun _ => by simp) j
      rw [hh]
      exact funext fun _ => hp _ (by simp)
    rw [e,value_binary _ _ (Nat.two_pow_pos k)]
  rw [split (m:=m) (n:=k) b,z,mul_zero,add_zero]
  exact congrArg value (funext he)

theorem val_slice (b : Vec n) (le : m ≤ n) :
    value (fun i : Fin m => b (Fin.castLE le i)) = value b % 2^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact val_left (m:=m) (n:=k) b

end ShortGroups.Label.Encoding.Codec
