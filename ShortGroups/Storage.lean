import ShortGroups.Wiring
import ShortGroups.WatchOps

namespace ShortGroups.Raw.Standard
open Arithmetic Label.Encoding

noncomputable section

variable {g : ℕ}

def Query.norm (q : Query g) : Query g where
  mode := q.mode
  arity := q.arity
  signs b i := if b && !q.arity then none else q.signs b i
  slots b s i := if b && !q.arity then false else q.slots b (if q.mode then false else s) i

namespace Wiring

structure Record (g : ℕ) where
  q : Query g
  w : Fin (10*g) → Bool
  j : ℕ

namespace Record
variable (r : Record g)

def eval : Wire g → Bool
  | .inl b => b
  | .inr .mode => r.q.mode
  | .inr .arity => r.q.arity
  | .inr (.sign b i t) => if t then (r.q.norm.signs b i).getD false else (r.q.norm.signs b i).isSome
  | .inr (.slot b s i) => r.q.norm.slots b s i
  | .inr (.guess i) => Env.readBit r.w i

def bit (i : ℕ) := r.eval (source g r.j i)

def packed : Vec (10000*g) := fun i => r.bit i.val

def data (n : ℕ) : OAI.SourceBurnside.Addressable.DataAddress n → Bool :=
  fun p => r.bit p.2.2.val

end Record
end Wiring
end
end ShortGroups.Raw.Standard
