import ShortGroups.Clock

/-!
A Boolean space-time table for a bounded run. Each interior update
reads three cells of one row and a single cell of the next. The two
outermost columns need only be initialised. During h steps their later
values cannot affect the head, which stays within h of the centre.
-/

noncomputable section

namespace ShortGroups.Clock.Finite

open Turing

variable (M : Finite)

abbrev Cell := M.Γ × Option M.Λ

/-- A cell is unoccupied or carries the state of the scanning head. -/
def cell (c : M.Config) (u z : ℤ) : M.Cell :=
  (c.Tape.nth (z-u), if z = u then some c.q else none)

private def offset (x : M.Λ × M.Γ) : ℤ :=
  match M.tm x.1 x.2 with
  | some (_, .move .left) => -1
  | some (_, .move .right) => 1
  | _ => 0

def shift (c : M.Config) := M.offset (c.q,c.Tape.head)

theorem shift_bound (c : M.Config) : -1 ≤ M.shift c ∧ M.shift c ≤ 1 := by
  unfold shift offset
  split <;> omega

/-- Where a move carries no write the scanned symbol is preserved. -/
def paint (x : M.Cell) : M.Γ :=
  match x.2 with
  | none => x.1
  | some q =>
    match M.tm q x.1 with
    | some (_, .write b) => b
    | _ => x.1

def send (x : M.Cell) (d : ℤ) : Option M.Λ :=
  match x.2 with
  | none => none
  | some q =>
    if M.offset (q,x.1) = d then some (((M.tm q x.1).map Prod.fst).getD q)
    else none

/-- On genuine rows at most one neighbour sends a state. -/
def rule (l m r : M.Cell) : M.Cell :=
  (M.paint m, (M.send m 0).or ((M.send l 1).or (M.send r (-1))))

private theorem send_cell (c : M.Config) (u z d : ℤ) :
    M.send (M.cell c u z) d =
      if z = u ∧ M.shift c = d then some (M.advance c).q else none := by
  by_cases e : z = u
  · subst z
    simp only [send,cell,sub_self,Turing.Tape.nth_zero,if_pos,shift,true_and,advance,TM0.step]
    cases M.tm c.q c.Tape.head <;> rfl
  · simp [send,cell,e]

private theorem paint_cell (c : M.Config) (u z : ℤ) :
    M.paint (M.cell c u z) = (M.advance c).Tape.nth (z - (u + M.shift c)) := by
  by_cases e : z = u
  · subst z
    simp only [paint,cell,sub_self,Turing.Tape.nth_zero,if_pos,shift,offset,advance,TM0.step]
    cases h : M.tm c.q c.Tape.head with
    | none => simp
    | some v => rcases v with ⟨_,(d|b)⟩ <;> [cases d; skip] <;> simp; rfl
  · simp only [paint,cell,if_neg e,shift,offset,advance,TM0.step]
    cases h : M.tm c.q c.Tape.head with
    | none => simp
    | some v =>
      rcases v with ⟨_,(d|b)⟩
      · cases d <;> simp <;> congr 1 <;> omega
      · simp [sub_ne_zero.mpr e]

theorem transition (c : M.Config) (u z : ℤ) :
    M.rule (M.cell c u (z-1)) (M.cell c u z) (M.cell c u (z+1)) =
      M.cell (M.advance c) (u + M.shift c) z := by
  rw [rule,paint_cell,send_cell,send_cell,send_cell]
  unfold cell
  congr 1
  have bound := M.shift_bound c
  split_ifs <;> first | rfl | omega

def position (p : List Bool) (t : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun k u => u + M.shift (M.orbit p k)) t

theorem position_succ (p : List Bool) (k : ℕ) :
    M.position p (k+1) = M.position p k + M.shift (M.orbit p k) := rfl

theorem position_bounds (p : List Bool) (t : ℕ) :
    -(t : ℤ) ≤ M.position p t ∧ M.position p t ≤ t := by
  induction t with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    rw [position_succ]
    have := M.shift_bound (M.orbit p k)
    omega

def actual (p : List Bool) (t : ℕ) (z : ℤ) : M.Cell :=
  M.cell (M.orbit p t) (M.position p t) z

theorem actual_succ (p : List Bool) (t : ℕ) (z : ℤ) :
    M.actual p (t+1) z =
      M.rule (M.actual p t (z-1)) (M.actual p t z) (M.actual p t (z+1)) := by
  rw [actual,orbit_succ,position_succ,← transition]
  rfl

def accept (x : M.Cell) : Bool :=
  match x.2 with
  | none => true
  | some q => (M.tm q x.1).isNone

theorem head_check (p : List Bool) (t : ℕ) :
    M.accept (M.actual p t (M.position p t)) = M.stopped p t := by
  simp [accept,actual,cell,stopped,done]

theorem head_off (p : List Bool) (t : ℕ) {z : ℤ} (e : z ≠ M.position p t) :
    M.accept (M.actual p t z) = true := by
  simp [accept,actual,cell,e]

/-- Initial tests require only the header, one literal bit or a blank. -/
def seed (p : List Bool) (z : ℤ) : M.Cell :=
  match z with
  | .negSucc _ => (default,none)
  | .ofNat 0 => (M.a,some default)
  | .ofNat 1 => (M.b,none)
  | .ofNat (i+2) => ((p[i]?.map M.digit).iget,none)

theorem initial (p : List Bool) (z : ℤ) : M.actual p 0 z = M.seed p z := by
  change M.cell (TM0.init (M.input p)) 0 z = _
  rw [cell, sub_zero, TM0.init]
  cases z with
  | negSucc i =>
    change ((ListBlank.mk ([] : List M.Γ)).nth i,none) = (default,none)
    rw [ListBlank.nth_mk, List.getI_eq_default _ (by simp)]
  | ofNat i =>
    change ((Turing.Tape.mk₁ (M.input p)).nth i,
      if (i : ℤ) = 0 then some (default : M.Λ) else none) = _
    rw [Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,ListBlank.nth_mk]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getI_eq_iget_getElem?,input,List.getElem?_cons_succ,List.getElem?_cons_succ,
          List.getElem?_map]
        rfl

/-- The number of bits associated with a square is independent of h. -/
abbrev width := Fintype.card M.Cell

abbrev Bits := Fin M.width → Bool

open Classical in
def encode (x : M.Cell) : M.Bits :=
  fun i => decide (i = Fintype.equivFin M.Cell x)

theorem encode_injective : Function.Injective M.encode := by
  intro x y h
  have he := congrFun h (Fintype.equivFin M.Cell x)
  simpa [encode] using he

def decode : M.Bits → M.Cell := Function.invFun M.encode

theorem decode_encode (x : M.Cell) : M.decode (M.encode x) = x :=
  Function.leftInverse_invFun M.encode_injective x

/-- A fixed Boolean relation on four adjacent squares. -/
def window (l m r out : M.Bits) : Prop :=
  out = M.encode (M.rule (M.decode l) (M.decode m) (M.decode r))

def final (x : M.Bits) := M.accept (M.decode x) = true

abbrev Grid (h : ℕ) := Fin (h+1) → Fin (4*h+3) → M.Bits

def coord (h j : ℕ) : ℤ := (j : ℤ) - (2*h + 1 : ℤ)

variable {h : ℕ}

def left (i : Fin (4*h+1)) : Fin (4*h+3) := ⟨i.val,by omega⟩
def middle (i : Fin (4*h+1)) : Fin (4*h+3) := ⟨i.val+1,by omega⟩
def right (i : Fin (4*h+1)) : Fin (4*h+3) := ⟨i.val+2,by omega⟩

structure Trace (p : List Bool) (h : ℕ) (g : M.Grid h) : Prop where
  init : ∀ i, g 0 i = M.encode (M.seed p (coord h i.val))
  update : ∀ t : Fin h, ∀ i : Fin (4*h+1),
    M.window (g t.castSucc (left i)) (g t.castSucc (middle i)) (g t.castSucc (right i))
      (g t.succ (middle i))
  halt : ∀ i, M.final (g (Fin.last h) i)

structure Check (p : List Bool) (h : ℕ) (g : M.Grid h) : Prop extends M.Trace p h g where
  fits : p.length ≤ h

def genuine (p : List Bool) (h : ℕ) : M.Grid h :=
  fun t i => M.encode (M.actual p t.val (coord h i.val))

private theorem step_at (p : List Bool) (t : Fin h) (i : Fin (4*h+1)) :
    M.window (M.genuine p h t.castSucc (left i)) (M.genuine p h t.castSucc (middle i))
      (M.genuine p h t.castSucc (right i)) (M.genuine p h t.succ (middle i)) := by
  have lo : coord h (left i).val = coord h (middle i).val - 1 := by
    unfold coord left middle; simp; omega
  have hi : coord h (right i).val = coord h (middle i).val + 1 := by
    unfold coord right middle; simp; omega
  simp only [window,genuine,decode_encode,Fin.coe_castSucc,Fin.val_succ,actual_succ,lo,hi]

theorem trace {p : List Bool} (halt : M.stopped p h = true) :
    M.Trace p h (M.genuine p h) where
  init i := by simp only [genuine,Fin.val_zero,initial]
  update := M.step_at p
  halt i := by
    simp only [final,genuine,decode_encode,Fin.val_last]
    by_cases e : coord h i.val = M.position p h
    · rwa [e,M.head_check]
    · exact M.head_off _ _ e

theorem complete {p : List Bool} (fit : p.length ≤ h) (halt : M.stopped p h = true) :
    M.Check p h (M.genuine p h) := ⟨M.trace halt, fit⟩

/-- Later choices at the two ends of the interval cannot propagate more
than one column per time step. -/
theorem faithful {p : List Bool} {g : M.Grid h} (ok : M.Trace p h g)
    (t : Fin (h+1)) (i : Fin (4*h+3)) (lo : t.val ≤ i.val) (hi : i.val+t.val < 4*h+3) :
    g t i = M.genuine p h t i := by
  induction t using Fin.induction generalizing i with
  | zero => simp only [ok.init,genuine,Fin.val_zero,initial]
  | succ t ih =>
    simp only [Fin.val_succ] at lo hi
    let j : Fin (4*h+1) := ⟨i.val-1,by omega⟩
    have mid : i = middle j := Fin.ext (by simp only [middle,j]; omega)
    have l := ih (left j) (by simp only [left,j,Fin.coe_castSucc]; omega)
      (by simp only [left,j,Fin.coe_castSucc]; omega)
    have m := ih (middle j) (by simp only [middle,j,Fin.coe_castSucc]; omega)
      (by simp only [middle,j,Fin.coe_castSucc]; omega)
    have r := ih (right j) (by simp only [right,j,Fin.coe_castSucc]; omega)
      (by simp only [right,j,Fin.coe_castSucc]; omega)
    have upd := ok.update t j
    rw [l,m,r] at upd
    rw [mid]
    exact Eq.trans upd (M.step_at p t j).symm

theorem sound {p : List Bool} {g : M.Grid h} (ok : M.Trace p h g) :
    M.stopped p h = true := by
  have b := M.position_bounds p h
  let i : Fin (4*h+3) := ⟨(M.position p h + 2*h + 1).toNat,by omega⟩
  have pos : coord h i.val = M.position p h := by dsimp [coord,i]; omega
  have eq := M.faithful ok (Fin.last h) i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have last := ok.halt i
  rw [eq,final,genuine,decode_encode,Fin.val_last,pos,head_check] at last
  exact last

theorem check_exists_iff (p : List Bool) (h : ℕ) :
    (∃ g, M.Check p h g) ↔ p.length ≤ h ∧ ∃ k ≤ h, M.value p = some k := by
  rw [← M.byTime]
  exact ⟨fun ⟨_,ok⟩ => ⟨ok.fits,M.sound ok.toTrace⟩,fun ⟨fit,halt⟩ => ⟨_,M.complete fit halt⟩⟩

end ShortGroups.Clock.Finite
