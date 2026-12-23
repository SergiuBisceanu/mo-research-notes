import ShortGroups.QueryScan

/-!
Recognition by the clause schedule and realization by complete regions.
On the reverse implication the supplied rest word fixes every lower
window, including windows that the higher cell ignores.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Transfer Label

variable {h g : ℕ} {c : TestsAt h g} {U : Table (Cell g)}
  {q : Query g} {w : List (Rest h)} {u v : List (Cell g)}
  (hh : 16 ≤ h) (gg : g = 2*h)

include gg in
theorem Recognizes.readback (H : Recognizes c U) (R : (plan (program c)).Region)
    (chain : (R.body ++ [R.last]).IsChain Join)
    (valid : Verifier.Valid ((schedule h).map R.clause)) :
    ∃ q : Query g, q.mode = R.last.2.mode ∧ q.accepts U ∧
      ∀ s u, Blocks (spell hh) (Modes.data (scheme (program c)) R s) u → q.word s = u := by
  obtain ⟨d,hd,eq⟩ := decompose R chain
  obtain ⟨q,f,mode,arity,stores⟩ := hd.unpack hh gg
  rw [← arity] at eq
  refine ⟨q,mode,(H q).mp ⟨f,(stores.valid hh gg R eq).mp valid⟩,?_⟩
  intro s u hu
  apply words_unique hh gg _ hu
  change Blocks (spell hh) ((R.body ++ [R.last]).map (Raw.read s)) _
  rw [eq]
  exact stores.word hh gg s

include gg in
theorem Recognizes.sound (H : Recognizes c U) : Sound hh (program c) U where
  move R u v chain valid live a b := by
    obtain ⟨q,hm,test,decode⟩ := H.readback hh gg R chain valid
    have e : q.mode ≠ true := fun e => live ⟨R.finish,hm.symm.trans e⟩
    rwa [Query.accepts,if_neg e,decode false u a.1,decode true v b.1] at test
  kill R u chain valid dead a := by
    obtain ⟨q,hm,test,decode⟩ := H.readback hh gg R chain valid
    rwa [Query.accepts,if_pos (hm.trans dead.2),decode false u a.1] at test

private theorem combine (m : Bool) (lo : 1 ≤ u.length) (hi : u.length ≤ 2)
    (same : u.map Prod.fst = v.map Prod.fst) (eq : m = true → u = v) :
    ∃ q : Query g, q.mode = m ∧ q.word false = u ∧ q.word true = v ∧
      (q.mode = true → ∀ b, q.slots b false = q.slots b true) := by
  have n : u.length = v.length := by simpa using congrArg List.length same
  rcases show u.length = 1 ∨ u.length = 2 by omega with len | len
  · obtain ⟨⟨a,x⟩,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨⟨b,y⟩,rfl⟩ := List.length_eq_one_iff.mp (n.symm.trans len)
    have : a = b := by simpa using same
    subst b
    refine ⟨⟨m,false,fun _ => a,fun _ s => if s then y else x⟩,rfl,rfl,rfl,?_⟩
    intro hm _
    simpa using eq hm
  · obtain ⟨⟨a,x⟩,⟨b,y⟩,rfl⟩ := List.length_eq_two.mp len
    obtain ⟨⟨a',x'⟩,⟨b',y'⟩,rfl⟩ := List.length_eq_two.mp (n.symm.trans len)
    obtain ⟨rfl,rfl⟩ : a = a' ∧ b = b' := by simpa using same
    refine ⟨⟨m,true,fun z => if z then b else a,
      fun z s => if z then (if s then y' else y) else (if s then x' else x)⟩,rfl,rfl,rfl,?_⟩
    intro hm z
    have eq' : x = x' ∧ y = y' := by simpa using eq hm
    cases z
    · exact eq'.1
    · exact eq'.2


namespace Query

def fill (q : Query g) (f : Index h → Bool) (win : Data h) (b : Bool) (i : Place h) : Datum h :=
  (win i, ⟨i,q.arity,q.mode,b,fun s => slot (q.cell b s) i.val,
    if b then false else if hi : i.val < 2^h then f ⟨i.val,hi⟩ else false⟩)

private theorem unpack (f : Index h → Bool) (b : Bool)
    (e : spell hh w (q.cell b false)) :
    ∃ win : Data h, w = (List.ofFn (q.fill f win b)).map (Raw.read false) ∧
      ∀ i : Fin g, ∀ hi : i.val < 2^h,
        front (q.fill f win b (place _ hi)) = q.signs b i := by
  obtain ⟨win,ew,hw⟩ := e
  refine ⟨win,?_,?_⟩
  · have inj : Function.Injective (putIdle hh) := by
      intro a b eq
      exact Readout.Symbol.idle.inj (put_injective hh (a₁ := .idle a) (a₂ := .idle b) eq)
    apply List.map_injective_iff.mpr inj
    rw [ew,List.map_ofFn,List.map_ofFn]
    rfl
  · intro i hi
    obtain ⟨_,eq⟩ := hw _ i.isLt
    rw [Block.view,dif_pos i.isLt] at eq
    exact eq.symm

private theorem one {y : Cell g} (e : Blocks (spell hh) w [y]) : spell hh w y := by
  cases e with
  | cons a b =>
    cases b
    simpa

private theorem two {x y : Cell g} (e : Blocks (spell hh) w [x,y]) :
    ∃ p t, w = p ++ t ∧ spell hh p x ∧ spell hh t y := by
  cases e with
  | cons a b => exact ⟨_,_,rfl,a,one hh b⟩

private theorem pair (f : Index h → Bool) (input : Blocks (spell hh) w (q.word false)) :
    ∃ win : Bool → Data h, w =
      (cells (fun b => q.fill f (win b) b) q.arity).map (Raw.read false) ∧
      ∀ b, Present q.arity b → ∀ i : Fin g, ∀ hi : i.val < 2^h,
        front (q.fill f (win b) b (place _ hi)) = q.signs b i := by
  cases e : q.arity
  · rw [word,if_neg (by simp [e])] at input
    obtain ⟨d,rfl,h⟩ := unpack hh f false (one hh input)
    refine ⟨fun _ => d,by simp [cells],?_⟩
    intro b hb
    obtain rfl : b = false := by simpa [Present] using hb
    exact h
  · rw [word,if_pos e] at input
    obtain ⟨p,t,rfl,a,b⟩ := two hh input
    obtain ⟨d,rfl,hd⟩ := unpack hh f false a
    obtain ⟨d',rfl,hd'⟩ := unpack hh f true b
    refine ⟨fun b => if b then d' else d,by simp [cells],?_⟩
    intro z _
    cases z
    · exact hd
    · exact hd'

include gg in
theorem realize (f : Index h → Bool) (input : Blocks (spell hh) w (q.word false))
    (dup : q.mode = true → ∀ b, q.slots b false = q.slots b true) :
    ∃ d : Fields h, Stores d q f ∧ w = (cells d q.arity).map (Raw.read false) := by
  obtain ⟨win,hw,signs⟩ := pair hh f input
  refine ⟨fun b => q.fill f (win b) b,⟨?_,signs,?_,?_⟩,hw⟩
  · intro b hb i
    refine ⟨⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · intro hi s
      change 200*h ≤ i.val at hi
      exact dif_neg (by omega)
    · intro hm
      change slot (q.cell b false) i.val = slot (q.cell b true) i.val
      rw [cell,cell,dup hm b]
    · intro he
      rcases hb with no | yes
      · exact False.elim (Bool.false_ne_true (no.symm.trans he))
      · exact yes
    · intro no
      change i.val = 2^h ∨ b = true at no
      rcases no with e | e <;> simp [fill,e]
  · intro b _ s i _
    simp [fill,place,slot,i.isLt,cell]
  · intro i
    simp [fill,place,i.isLt]

end Query


include gg in
theorem Recognizes.witness (H : Recognizes c U) (test : q.accepts U)
    (input : Blocks (spell hh) w (q.word false))
    (dup : q.mode = true → ∀ b, q.slots b false = q.slots b true) :
    ∃ R : (plan (program c)).Region, (R.body ++ [R.last]).IsChain Join ∧
      Verifier.Valid ((schedule h).map R.clause) ∧
      w = Modes.data (scheme (program c)) R false ∧
      Blocks (spell hh) (Modes.data (scheme (program c)) R true) (q.word true) ∧
      R.last.2.mode = q.mode := by
  obtain ⟨f,pass⟩ := (H q).mpr test
  obtain ⟨d,hd,hw⟩ := q.realize hh gg f input dup
  obtain ⟨R,eq,last⟩ := hd.form.region (program c)
  refine ⟨R,by rw [eq]; exact hd.form.joined,(hd.valid hh gg R eq).mpr pass,?_,?_,last⟩
  · change w = (R.body ++ [R.last]).map (Raw.read false)
    rwa [eq]
  · change Blocks (spell hh) ((R.body ++ [R.last]).map (Raw.read true)) _
    rw [eq]
    exact hd.word hh gg true

include gg in
/-- All assignments of the observed windows of the input are preserved.
The table supplies the immutable-window property of a replacement. -/
theorem Recognizes.complete (H : Recognizes c U)
    (static : ∀ {u v}, U.replace u v → u.map Prod.fst = v.map Prod.fst) :
    Modes.Complete (scheme (program c)) U (spell hh) zero where
  move := by
    intro w u v input mv
    obtain ⟨lo,hi,_⟩ := U.size mv
    obtain ⟨q,mode,left,right,dup⟩ := combine false lo hi (static mv) (by simp)
    have test : q.accepts U := by simpa [Query.accepts,mode,left,right] using mv
    rw [← left] at input
    obtain ⟨R,chain,valid,x,y,_⟩ := H.witness hh gg test input dup
    rw [right] at y
    exact ⟨R,chain,valid,x,y⟩
  kill := by
    intro w u input kill
    obtain ⟨lo,hi⟩ := U.zero_size kill
    obtain ⟨q,mode,left,_,dup⟩ := combine true lo hi (v := u) rfl (fun _ => rfl)
    have test : q.accepts U := by simpa [Query.accepts,mode,left] using kill
    rw [← left] at input
    obtain ⟨R,chain,valid,x,_,last⟩ := H.witness hh gg test input dup
    exact ⟨R,chain,valid,x,R.finish,last.trans mode⟩

include gg in
theorem Recognizes.localChecks (H : Recognizes c U)
    (static : ∀ {u v}, U.replace u v → u.map Prod.fst = v.map Prod.fst) :
    Design.Local hh (design hh (program c)) U :=
  Standard.localChecks gg (H.sound hh gg) (H.complete hh gg static)


/-- The window invariant required above is automatic for every checked
table, even if the supplied extra predicates are arbitrary. -/
theorem immutable {M : Machine} {tag : Place g → Bool → Block.Bits g}
    {d : Tests g} {monitor : Prop} (e : (table M tag d monitor).replace u v) :
    u.map Prod.fst = v.map Prod.fst := by
  let window : (ℕ → Input.Sign) → Window g := fun t i => t i.val
  have inv : window ∘ view = (Prod.fst : Cell g → Window g) := by
    funext a i
    simp [window,view,i.isLt]
  simpa only [List.map_map,inv] using congrArg (List.map window) e.2.1

include gg in
theorem Recognizes.checked {M : Machine} {hg : 16 ≤ g} {d : Tests g} {monitor : Prop}
    (H : Recognizes c (Block.checked M hg d monitor)) :
    Design.Local hh (design hh (program c)) (Block.checked M hg d monitor) :=
  H.localChecks hh gg immutable

end ShortGroups.Raw.Standard
