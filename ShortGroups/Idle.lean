import ShortGroups.Boundary
import ShortGroups.LabelCode

/-!
Static recovery of an idle block. Only the canonical encoding, a single
padding test, and the positional grammar are used. In particular any
idle piece of an arbitrary survivor between cuts actually spells an
upper letter, even when it came with no designated origin.
-/

namespace ShortGroups.Block
open Transfer Ownership Label Input
noncomputable section

def alphabet {h : ℕ} (hh : 16 ≤ h) : Alphabet h where
  pack := Label.encode (by omega)
  unpack := Label.decode (by omega)
  back := Label.decode_encode _

variable {h g : ℕ} (hh : 16 ≤ h)

def padded (A : Alphabet h) (d : Tests h) : Tests h where
  move := d.move
  bad x := d.bad x ∨ ∃ (i : Place h) (w : Fin h → Sign),
    200*h ≤ i.val ∧ x = [(w,A.tag i true)]

variable {M : Machine} {d : Tests h} {monitor : Prop}

def checked (M : Machine) (hh : 16 ≤ h) (d : Tests h) (monitor : Prop) :=
  let A := alphabet hh
  table M A.tag (A.enforce (padded A d)) monitor

theorem bad_pad (i : Place h) (w : Fin h → Sign) (hi : 200*h ≤ i.val) :
    (checked M hh d monitor).zero [(w,(alphabet hh).tag i true)] := by
  refine Or.inl ⟨Or.inl (Or.inr ⟨i,w,hi,rfl⟩),?_,by simp⟩
  rintro (⟨j,v,he⟩|⟨_,_,_,_,_,he⟩)
  · have eq := congrArg Prod.snd (List.cons.inj he).1
    have := ((alphabet hh).pack.injective eq)
    cases this
  · simp at he

theorem decode_idle {a : Cell h} (m : (alphabet hh).mark a = .idle)
    (ok : ¬ (checked M hh d monitor).zero [a]) :
    ∃ b, a.2 = (alphabet hh).tag ((alphabet hh).layout.pos a) b ∧
      (200*h ≤ ((alphabet hh).layout.pos a).val → b = false) := by
  let A := alphabet hh
  obtain ⟨i,b,e⟩ := (Mutable.mark_idle_iff (A.label a)).mp m
  have good : A.unaryOK a := by
    by_contra no
    exact ok (A.unary _ _ _ no)
  have val : A.unpack a.2 = some (.idle i b) := by
    unfold Alphabet.label at e
    have t := good.1
    cases he : A.unpack a.2 with
    | none => simp [he] at t
    | some x => simp [he] at e; rw [e]
  have code : a.2 = A.tag i b := ((Label.decode_eq_some_iff _ _ _).mp val).symm
  have pos : A.layout.pos a = i := congrArg Mutable.pos e
  change ∃ b, a.2 = A.tag (A.layout.pos a) b ∧ (200*h ≤ (A.layout.pos a).val → b = false)
  rw [pos]
  refine ⟨b,code,fun hi => ?_⟩
  cases b with
  | false => rfl
  | true =>
    have eq : a = (a.1,A.tag i true) := Prod.ext rfl code
    exact (ok (eq.symm ▸ bad_pad hh i a.1 hi)).elim

theorem idle_interval {a : Cell h} {p : List (Cell h)}
    (start : (alphabet hh).layout.cut a)
    (mid : Uncut (alphabet hh).layout.cut p)
    (clear : ¬ (checked M hh d monitor).Exposed (a :: p))
    (allIdle : ∀ b ∈ a :: p, (alphabet hh).mark b = .idle)
    (len : (a :: p).length = 2^h+1 ∨ (a :: p).length = 2 * (2^h+1)) (gg : g = 2*h) :
    ∃ b : Cell g, spells (alphabet hh).tag (a :: p) b := by
  let A := alphabet hh
  let x := a :: p
  have chain : x.IsChain A.layout.Fits := by
    apply (List.isChain_isInfix x).imp
    rintro u v ⟨l,r,he⟩
    by_contra hf
    exact clear ⟨l,[u,v],r,he.symm,A.pair _ _ _ (fun h => hf h.1)⟩
  have pos (i : ℕ) (hi : i < x.length) : (A.layout.pos x[i]).val = i := by
    induction i with
    | zero => exact start.1
    | succ i ih =>
      rcases chain.getElem i hi with ⟨e,_⟩ | ⟨_,e,_⟩
      · exact e.trans (congrArg (· + 1) (ih (by omega)))
      · have mem : x[i+1] ∈ p := by
          simp only [x,List.getElem_cons_succ]
          exact List.getElem_mem _
        obtain ⟨j,b,lab⟩ := (Mutable.mark_idle_iff (A.label x[i+1])).mp
          (allIdle _ (List.getElem_mem _))
        have partIdle : A.layout.part x[i+1] = .idle := by
          change part (A.label x[i+1]) = .idle
          rw [lab]
          rfl
        exact (mid _ mem ⟨e,by rw [partIdle]; decide⟩).elim
  have size : x.length = 2^h+1 := by
    change x.length = _ ∨ x.length = _ at len
    rcases len with e|e
    · exact e
    have lt : 2^h+1 < x.length := by rw [e]; exact lt_mul_of_one_lt_left (Nat.succ_pos _) (by decide)
    exact (Nat.ne_of_lt (A.layout.pos x[2^h+1]).isLt (pos _ lt)).elim
  let data : Data h := fun i => x[i.val]'(by rw [size]; exact i.isLt) |>.1
  have byte (i : Place h) : ∃ b,
      (x[i.val]'(by rw [size]; exact i.isLt)).2 = A.tag i b ∧ (200*h ≤ i.val → b = false) := by
    have hi : i.val < x.length := by rw [size]; exact i.isLt
    have one : ¬ (checked M hh d monitor).zero [x[i.val]] := by
      intro bad
      obtain ⟨l,r,he⟩ := List.mem_iff_append.mp (List.getElem_mem (l := x) hi)
      exact clear ⟨l,[x[i.val]],r,by simpa [x] using he,bad⟩
    have t := decode_idle hh (allIdle _ (List.getElem_mem _)) one
    have e : (alphabet hh).layout.pos x[i.val] = i := Fin.ext (pos i.val hi)
    rwa [e] at t
  choose bits hb using byte
  have room := space hh
  let b : Cell g :=
    (fun i => view (x[i.val]'(by rw [size]; omega)) 0,fun i => bits ⟨i.val,by omega⟩)
  have eq : x = List.ofFn (idle A.tag b data) := by
    apply List.ext_getElem (by simpa using size)
    intro i hi _
    rw [List.getElem_ofFn]
    let j : Place h := ⟨i,by omega⟩
    have bit : slot b i = bits j := by
      unfold slot
      split
      · rfl
      · exact ((hb j).2 (by dsimp [j]; omega)).symm
    exact Prod.ext rfl ((hb j).1.trans (congrArg (A.tag j) bit.symm))
  refine ⟨b,data,eq,fun i hi => ⟨by omega,?_⟩⟩
  have read : view b i = view (x[i]'(by omega)) 0 := by simp [view,hi,b]
  rw [read,List.getElem_of_eq eq,List.getElem_ofFn]
end
end ShortGroups.Block
