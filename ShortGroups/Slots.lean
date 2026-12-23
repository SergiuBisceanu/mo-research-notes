import ShortGroups.Geometry

/-!
Switching the selected slot rewrites the mutable bits of each upper cell
while keeping all its signs. The only possible obstruction is an extra one
outside the upper cell's bit vector. The padding test excludes this in both
slots, including regions whose verification will eventually fail.
-/

namespace ShortGroups.Raw
open Block Label Transfer Readout Modes
noncomputable section

variable {h g : ℕ} (hh : 16 ≤ h) {s : Bool} {p : List (Datum h)}

/-- Both slots are zero beyond the last stored bit of an upper cell. -/
def Padded (g : ℕ) (p : List (Datum h)) : Prop :=
  ∀ a ∈ p, 100*g ≤ a.2.pos.val → ∀ t, a.2.bits t = false

/-- The window and the cuts come from the original spelling. Recover the
new mutable field from the same positions, now reading slot t. -/
theorem spell_switch {b : Cell g} (e : spell hh (p.map (read s)) b)
    (pad : Padded g p) (t : Bool) :
    ∃ c : Cell g, c.1 = b.1 ∧ spell hh (p.map (read t)) c := by
  have len : p.length = 2^h+1 := by simpa using spell_size hh e
  obtain ⟨d,eq,seen⟩ := e
  let c : Cell g := (b.1,fun i => if hi : i.val < p.length then p[i.val].2.bits t else false)
  refine ⟨c,rfl,d,?_,?_⟩
  case refine_2 =>
    intro i hi
    obtain ⟨hj,hr⟩ := seen i hi
    exact ⟨hj,by simpa only [view,c,idle] using hr⟩
  apply List.ext_getElem (by simp [len])
  intro i hi _
  have small : i < p.length := by simpa using hi
  let j : Place h := ⟨i,by omega⟩
  have field := List.getElem_of_eq (i := i) eq (by simpa using small)
  rw [List.getElem_map,List.getElem_map,List.getElem_ofFn] at field ⊢
  have pos : p[i].2.pos = j :=
    (Mutable.idle.inj ((alphabet hh).pack.injective (congrArg Prod.snd field))).1
  have bit : slot c i = p[i].2.bits t := by
    unfold slot
    split
    · exact dif_pos small
    · exact (pad _ (List.getElem_mem small) (by rw [pos]; exact Nat.le_of_not_gt (by assumption)) t).symm
  have raw := congrArg Prod.fst field
  change p[i].1 = d j at raw
  apply Prod.ext
  · exact raw
  change (alphabet hh).tag p[i].2.pos (p[i].2.bits t) = (alphabet hh).tag j (slot c i)
  rw [pos,bit]

theorem blocks_switch {u : List (Cell g)} (e : Blocks (spell hh) (p.map (read s)) u)
    (pad : Padded g p) (t : Bool) :
    ∃ v, v.map Prod.fst = u.map Prod.fst ∧ Blocks (spell hh) (p.map (read t)) v := by
  generalize eq : p.map (read s) = x at e
  induction e generalizing p with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp eq
    exact ⟨[],rfl,.nil⟩
  | cons h _ ih =>
    obtain ⟨q,r,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
    have left : Padded g q := fun a ha => pad a (List.mem_append_left _ ha)
    have right : Padded g r := fun a ha => pad a (List.mem_append_right _ ha)
    obtain ⟨c,hc,sc⟩ := spell_switch hh h left t
    obtain ⟨v,hv,sv⟩ := ih right rfl
    rw [List.map_append]
    exact ⟨c :: v,by simp [hc,hv],.cons sc sv⟩

variable {Q : Scheme h} {U : Table (Cell g)} {zero : Datum h → Prop}

/-- What the format checks and successful verifier runs have to guarantee.
A zero check is read on slot false. Equality of the slots then handles a
head that has changed sides. -/
structure Slots (hh : 16 ≤ h) (Q : Scheme h) (U : Table (Cell g))
    (zero : Datum h → Prop) : Prop where
  switches : Q.K.replace
  stop : ∀ a, zero a → Q.K.plan.last a
  equal : ∀ (R : Q.K.plan.Region), (R.body ++ [R.last]).IsChain Q.join → zero R.last →
    ∀ a ∈ R.body ++ [R.last], a.2.bits false = a.2.bits true
  pad : ∀ (R : Q.K.plan.Region), (R.body ++ [R.last]).IsChain Q.join →
    Padded g (R.body ++ [R.last])
  move : ∀ (R : Q.K.plan.Region) u v, (R.body ++ [R.last]).IsChain Q.join →
    Verifier.Valid (Q.K.order.map R.clause) → ¬zero R.last →
    region (spell hh) (data Q R false) u → region (spell hh) (data Q R true) v → U.replace u v
  kill : ∀ (R : Q.K.plan.Region) u, (R.body ++ [R.last]).IsChain Q.join →
    Verifier.Valid (Q.K.order.map R.clause) → zero R.last →
    region (spell hh) (data Q R false) u → U.zero u

namespace Slots

variable {hh : 16 ≤ h} (spec : Positional Q) (checks : Slots hh Q U zero)

include spec checks

theorem agree (R : Q.K.plan.Region) (joined : (R.body ++ [R.last]).IsChain Q.join)
    (hz : zero R.last) : data Q R false = data Q R true := by
  unfold data
  rw [spec.read_eq]
  exact List.map_congr_left fun a ha => by simp [read,checks.equal R joined hz a ha]

theorem total (R : Q.K.plan.Region) (s : Bool) (u : List (Cell g))
    (joined : (R.body ++ [R.last]).IsChain Q.join)
    (e : region (spell hh) (data Q R s) u) :
    ∃ v : List (Cell g), region (spell hh) (data Q R (!s)) v := by
  unfold data at e ⊢
  rw [spec.read_eq] at e ⊢
  obtain ⟨v,eq,hv⟩ := blocks_switch hh e.1 (checks.pad R joined) (!s)
  have length : v.length = u.length := by simpa using congrArg List.length eq
  exact ⟨v,hv,by rw [length]; exact e.2⟩

theorem semantics : Modes.Semantics Q U (region (spell hh)) zero where
  switches := checks.switches
  stop := checks.stop
  agree := checks.agree spec
  total := checks.total spec
  move := checks.move
  kill := by
    intro R s u joined ok hz e
    apply checks.kill R u joined ok hz
    cases s with
    | false => exact e
    | true => rwa [checks.agree spec R joined hz]

end Slots

end
end ShortGroups.Raw
