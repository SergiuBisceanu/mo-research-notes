import ShortGroups.QueryFrame

/-!
Each of the three parallel XOR scans probes exactly one cell, or
none for a missing block or an out-of-range guess. The two stop
positions contribute zero.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Transfer Label

variable {h g : ℕ} {d : Fields h} {m r : Bool} {q : Query g}
  {f : Index h → Bool} {c : TestsAt h g}

namespace Addr

def total (a : Addr g) (w : List (Datum h)) :=
  w.foldr (fun x z => z ^^ a.tap x) false

theorem total_append (a : Addr g) (x y : List (Datum h)) :
    a.total (x ++ y) = (a.total x ^^ a.total y) := by
  induction x with
  | nil => simp [total]
  | cons u v ih =>
    change (a.total (v ++ y) ^^ a.tap u) = ((a.total v ^^ a.tap u) ^^ a.total y)
    rw [ih,Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (a.total y)]

theorem scan (w : List (Datum h)) (i : Index h) (j : Fin 3) :
    Verifier.scan (w.reverse.map ((program c).mask i)) Verifier.blank j =
      ((c i).read j).total w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,List.map_append, Verifier.scan_append, List.map_singleton,
        Verifier.scan,Verifier.scan]
    unfold Verifier.toggle
    rw [ih]
    rfl

theorem scan_region (R : (plan (program c)).Region) (i : Index h) (j : Fin 3) :
    (R.clause i).bits j = ((c i).read j).total (R.body ++ [R.last]) := by
  have stop : Last R.last := R.finish
  have off : ((c i).read j).tap R.last = false := by
    apply if_neg
    rw [stop.2.1]
    omega
  rw [total_append]
  change Verifier.scan (R.body.reverse.map ((program c).mask i)) _ j =
    (_ ^^ (false ^^ ((c i).read j).tap R.last))
  rw [scan,off,Bool.xor_false,Bool.xor_false]

private theorem total_zero (a : Addr g) (v : Place h → Datum h) (off : ∀ i, a.tap (v i) = false)
    (u : List (Place h)) : a.total (u.map v) = false := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (a.total (u.map v) ^^ a.tap (v i)) = false
    rw [ih,off]
    rfl

private theorem total_once (a : Addr g) (v : Place h → Datum h) (i : Place h)
    (on : ∀ k, a.tap (v k) = if i = k then a.bit (v i) else false)
    (u : List (Place h)) (nd : u.Nodup) :
    a.total (u.map v) = if i ∈ u then a.bit (v i) else false := by
  induction u with
  | nil => simp [total]
  | cons k u ih =>
    rw [List.nodup_cons] at nd
    change (a.total (u.map v) ^^ a.tap (v k)) = _
    rw [ih nd.2,on]
    by_cases e : i = k
    · simp [e,nd.1]
    · simp [e]

def probe (a : Addr g) (d : Fields h) :=
  if hi : a.pos < 2^h then a.bit (d a.block (place _ hi)) else false

theorem total_block (a : Addr g) (H : Frame d m r) (b : Bool) (hb : Present r b) :
    a.total (List.ofFn (d b)) = if a.block = b then a.probe d else false := by
  rw [List.ofFn_eq_map]
  by_cases e : a.block = b
  · subst b
    rw [if_pos rfl,probe]
    split
    · next hi =>
      let i : Place h := place a.pos hi
      have on (k : Place h) : a.tap (d a.block k) =
          if i = k then a.bit (d a.block i) else false := by
        have hfit := H a.block hb k
        by_cases eq : i = k
        · subst k
          rw [tap,hfit.block,hfit.pos,if_pos ⟨rfl,rfl,hi⟩,if_pos rfl]
        · have neq : a.pos ≠ k.val := fun h => eq (Fin.ext h)
          simp [tap,hfit.pos,neq,eq]
      simpa using total_once a _ i on _ (List.nodup_finRange _)
    · next hi =>
      apply total_zero
      intro i
      simp [tap,hi]
  · rw [if_neg e]
    apply total_zero
    intro i
    simp [tap,(H b hb i).block,e]

end Addr


private theorem present {r b : Bool} (hb : Present r b) : (b && !r) = false := by
  rcases hb with rfl | rfl <;> simp

private theorem missing (a : Addr g) (ha : ¬Present q.arity a.block) :
    q.lookup f a = false := by
  cases a <;> simp [Present,Addr.block] at ha
  · simp [Query.lookup,ha.1,ha.2]
  · simp [Query.lookup,ha.1,ha.2]

variable (hh : 16 ≤ h) (gg : g = 2*h)

include hh gg in
theorem Stores.probe (H : Stores d q f) (a : Addr g) (ha : Present q.arity a.block) :
    a.probe d = q.lookup f a := by
  have cap := Block.space hh
  have pos := Nat.two_pow_pos h
  cases a with
  | mode =>
    exact (by simpa [Addr.probe,Addr.pos,Addr.bit,Addr.block,Query.lookup,pos] using
      (H.form false (Or.inl rfl) (place _ pos)).mode)
  | arity =>
    exact (by simpa [Addr.probe,Addr.pos,Addr.bit,Addr.block,Query.lookup,pos] using
      (H.form false (Or.inl rfl) (place _ pos)).arity)
  | guess i =>
    simp only [Addr.probe,Addr.pos,Addr.block,Addr.bit,Query.lookup]
    split
    · next hi => exact H.guess ⟨i,hi⟩
    · rfl
  | sign b i t =>
    have hi : i.val < 2^h := by omega
    change Present q.arity b at ha
    have e := H.signs b ha i hi
    unfold front at e
    simp [Addr.probe,Addr.pos,Addr.block,Addr.bit,Query.lookup,present ha,hi,e]
  | slot b s i =>
    have hi : i.val < 2^h := by omega
    change Present q.arity b at ha
    simp only [Addr.probe,Addr.pos,Addr.block,Addr.bit,Query.lookup,present ha,hi,
      dif_pos,Bool.false_eq_true,if_false]
    cases hm : q.mode
    · exact H.slots b ha s i hi
    · have fit := H.form b ha (place _ hi)
      cases s
      · exact H.slots b ha false i hi
      · exact (fit.good.equal (fit.mode.trans hm)).symm.trans (H.slots b ha false i hi)

include hh gg in
theorem Stores.total (H : Stores d q f) (a : Addr g) :
    a.total (cells d q.arity) = q.lookup f a := by
  rw [cells,Addr.total_append,Addr.total_block _ H.form false (Or.inl rfl)]
  cases hr : q.arity
  · rw [if_neg Bool.false_ne_true,show a.total ([] : List (Datum h)) = false from rfl,Bool.xor_false]
    by_cases he : a.block = false
    · rw [if_pos he,H.probe hh gg a (Or.inl he)]
    · rw [if_neg he,missing a (by simp [Present,he,hr])]
  · rw [if_pos rfl,Addr.total_block _ H.form true (Or.inr hr),H.probe hh gg a (Or.inr hr)]
    cases a.block <;> simp

include hh gg in
theorem Stores.valid (H : Stores d q f) (R : (plan (program c)).Region)
    (e : R.body ++ [R.last] = cells d q.arity) :
    Verifier.Valid ((schedule h).map R.clause) ↔ Pass c q f := by
  have bits (i : Index h) : (R.clause i).bits = fun j => q.lookup f ((c i).read j) := by
    funext j
    rw [Addr.scan_region,e,H.total hh gg]
  simp [Verifier.Valid,Verifier.Clause.trueOnData,schedule,bits]
  rfl

end ShortGroups.Raw.Standard
