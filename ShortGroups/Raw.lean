import ShortGroups.Idle
import ShortGroups.Modes

namespace ShortGroups.Raw
open Block Input Label Transfer Readout Control
noncomputable section

abbrev Window (h : ℕ) := Fin h → Sign
abbrev Rest (h : ℕ) := Window h × Place h × Bool
abbrev Datum (h : ℕ) := Window h × Payload h
abbrev Letter (h : ℕ) := Symbol (Rest h) (Datum h) (Index h)
abbrev Scheme (h : ℕ) := Setup (Rest h) (Datum h) (Index h)

variable {h g : ℕ} (hh : 16 ≤ h)

def putIdle (a : Rest h) : Block.Cell h := (a.1,(alphabet hh).tag a.2.1 a.2.2)

def spell (q : List (Rest h)) (b : Block.Cell g) :=
  spells (alphabet hh).tag (q.map (putIdle hh)) b

def read (s : Bool) (a : Datum h) : Rest h :=
  (a.1,a.2.pos,a.2.bits s)

def rank (a : Datum h) := (if a.2.block then 2^h+1 else 0) + a.2.pos.val

structure Positional (Q : Scheme h) : Prop where
  read_eq : Q.read = read
  first : ∀ a, Q.K.plan.first a → a.2.block = false ∧ a.2.pos.val = 0
  last : ∀ a, Q.K.plan.last a → a.2.pos.val = 2^h ∧ a.2.block = a.2.arity
  rise : ∀ a b, Q.join a b → rank b = rank a + 1
  terminal : ∀ a b, Q.join a b → ¬Q.K.plan.last a

def put : Letter h → Block.Cell h
  | .idle a => putIdle hh a
  | .cursor a s => (a.1,(alphabet hh).pack (.cursor a.2 s))
  | .lock (.left a) => (a.1,(alphabet hh).pack (.left a.2))
  | .lock (.right a) => (a.1,(alphabet hh).pack (.right a.2))
  | .lock (.head a s q r) => (a.1,(alphabet hh).pack (.head a.2 s q r))

end
end ShortGroups.Raw
