import ShortGroups.Clock
import ShortGroups.Vendor.Machines.ProgramAssembly

/-! A bounded simulation in the language compiled by the tableau.
A stack containing one symbol x ends in a delimiter followed by as
many ones as the index of x. The alphabet and hence the cost of a
stack operation are fixed. -/
namespace ShortGroups.Stop
noncomputable section
open OAI.SourceBurnside.Structured

variable {K : Type} [DecidableEq K]

def Within (p : Program K) (r s : Store K) (c : ℕ) := ∃ n ≤ c, Run p r n s

namespace Within
variable {p q : Program K} {r s u : Store K} {c d : ℕ}

theorem mono (h : Within p r s c) (le : c ≤ d) : Within p r s d :=
  let ⟨n,ln,H⟩ := h
  ⟨n,ln.trans le,H⟩

theorem seq (h : Within p r s c) (k : Within q s u d) :
    Within (.seq p q) r u (c+d) := by
  obtain ⟨n,hn,hr⟩ := h
  obtain ⟨m,hm,hs⟩ := k
  exact ⟨_,Nat.add_le_add hn hm,Run.seq _ _ _ _ _ _ _ hr hs⟩

theorem pop {i : K} {f : Option Bool → Program K} {l : List Bool} {a : Bool}
    (hi : r i = l ++ [a]) (h : Within (f (some a)) (Function.update r i l) s c) :
    Within (.pop i f) r s (1+c) := by
  obtain ⟨n,hn,hr⟩ := h
  refine ⟨_,Nat.add_le_add_left hn 1,Run.pop r i f n _ ?_⟩
  simpa only [hi,List.getLast?_concat,List.dropLast_concat] using hr

end Within

def ones (i : K) (n : ℕ) : Program K :=
  Nat.rec (motive := fun _ => Program K) (.push i false)
    (fun _ prev => .seq prev (.push i true)) n

def code (n : ℕ) := false :: List.replicate n true

theorem ones_run (r : Store K) (i : K) (n : ℕ) :
    Within (ones i n) r (Function.update r i (r i ++ code n)) (n+1) := by
  induction n with
  | zero => exact ⟨1,le_rfl,Run.push ..⟩
  | succ n ih =>
    have e : code (n+1) = code n ++ [true] := by simp [code,List.replicate_succ']
    let s := Function.update r i (r i ++ code n)
    have h : Within (.push i true) s (Function.update r i (r i ++ code (n+1))) 1 := by
      exact ⟨1,le_rfl,by simpa [s,e] using (Run.push s i true)⟩
    exact ih.seq h

def take (i : K) (m : ℕ) (f : Option ℕ → Program K) : Program K :=
  Nat.rec (motive := fun _ => (Option ℕ → Program K) → Program K)
    (fun g => .pop i fun b => g (b.map (fun _ => 0)))
    (fun _ prev g => .pop i fun b => match b with
      | none => g none
      | some false => g (some 0)
      | some true => prev (fun k => g (k.map Nat.succ))) m f

theorem take_run {r s : Store K} (i : K) (m n : ℕ) (f : Option ℕ → Program K)
    {l : List Bool} {c : ℕ} (hm : n ≤ m) (hi : r i = l ++ code n)
    (h : Within (f (some n)) (Function.update r i l) s c) :
    Within (take i m f) r s (m+1+c) := by
  induction n generalizing m f r with
  | zero =>
    cases m <;> change Within (.pop i _) r s _ <;>
      refine Within.mono (c := 1+c) ?_ (by omega) <;> apply Within.pop hi <;> exact h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e : r i = (l ++ code n) ++ [true] := by
        simp [hi,code,List.replicate_succ']
      change Within (.pop i _) r s _
      apply Within.mono (c := 1+(m+1+c)) _ (by omega)
      apply Within.pop e
      exact ih m (fun k => f (k.map Nat.succ)) (by omega) (by simp) (by simpa using h)

theorem take_nil {r s : Store K} (i : K) (m : ℕ) (f : Option ℕ → Program K)
    {c : ℕ} (hi : r i = []) (h : Within (f none) r s c) :
    Within (take i m f) r s (m+1+c) := by
  obtain ⟨n,hn,hr⟩ := h
  have E : Function.update r i [] = r := hi ▸ Function.update_eq_self _ _
  cases m <;> refine ⟨1+n,by omega,Run.pop r i _ n _ ?_⟩ <;>
    rw [hi, List.getLast?_nil, List.dropLast_nil,E] <;> exact hr

variable {X : Type} [Fintype X] [Inhabited X]

def enc (x : X) := (Fintype.equivFin X x).val

def dec (X : Type) [Fintype X] [Inhabited X] (n : Option ℕ) : X :=
  match n with
  | none => default
  | some a => if h : a < Fintype.card X then (Fintype.equivFin X).symm ⟨a,h⟩ else default

theorem read_back (x : X) : dec X (some (enc x)) = x := by
  simp [enc,dec]

def stack (l : List X) := l.foldr (fun x z => z ++ code (enc x)) []

def push (i : K) (x : X) := ones i (enc x)

def pop (i : K) (f : X → Program K) := take i (Fintype.card X) (fun n => f (dec X n))

omit [Inhabited X] in
theorem push_run {r s : Store K} (i : K) (x : X) {l : List X} (hi : r i = stack l)
    (hs : Function.update r i (stack (x::l)) = s) :
    Within (push i x) r s (Fintype.card X) := by
  have := ones_run r i (enc x)
  rw [hi] at this
  rw [←hs]
  exact this.mono (Fintype.equivFin X x).isLt

theorem pop_run {r s : Store K} (i : K) (f : X → Program K) {l : List X} {c : ℕ}
    (hi : r i = stack l)
    (h : Within (f l.headI) (Function.update r i (stack l.tail)) s c) :
    Within (pop i f) r s (Fintype.card X+1+c) := by
  cases l with
  | nil =>
    have e : Function.update r i (stack ([] : List X)) = r := hi ▸ Function.update_eq_self _ _
    apply take_nil _ _ _ hi
    rw [←e]
    exact h
  | cons x l =>
    apply take_run _ _ (enc x) _ (Fintype.equivFin X x).isLt.le (l := stack l) hi
    rw [read_back]
    exact h

end
end ShortGroups.Stop
