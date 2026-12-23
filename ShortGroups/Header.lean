import ShortGroups.WordOps
/-! Evaluating a decoded header by arithmetic on a packed word. -/
namespace ShortGroups.Raw.Standard.Fields
open Arithmetic Label Label.Encoding Control Block
noncomputable section

variable {X : Type} {E : Env X} {h : X → ℕ} {a : ∀ x, Mutable (h x)}

structure Visible (E : Env X) {h : X → ℕ} (a : ∀ x, Mutable (h x)) : Prop where
  tag : E.Num fun x => Fields.tag (a x)
  pos : E.Num fun x => (base (a x)).pos.val
  arity : E.Bit fun x => (base (a x)).arity
  mode : E.Bit fun x => (base (a x)).mode
  block : E.Bit fun x => (base (a x)).block
  bits : ∀ s, E.Bit fun x => (base (a x)).bits s
  guess : E.Bit fun x => (base (a x)).guess
  side : E.Bit fun x => Fields.side (a x)
  phaseTag : E.Num fun x => Fields.phaseTag (a x)
  index : E.Num fun x => (Fields.index (a x)).val
  reg : ∀ j, E.Bit fun x => Fields.reg (a x) j

lemma frame_eq (a : Mutable n) :
    (fields a).1.val = tag a ∧
    (fields a).2 = (base a,side a,Fields.phase a,reg a) := by cases a <;> exact ⟨rfl,rfl⟩

lemma field_phase_eq (v : Phase (Index n)) :
    (phaseFields v).1.val = number v ∧ (phaseFields v).2 = idx v := by
  cases v with
  | joint i => cases i <;> exact ⟨rfl,rfl⟩
  | travel i l => cases l <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

lemma Visible.encode (ha : Visible E a) (hh : ∀ x, 4 ≤ h x)
    (pow : E.Num fun x => 2^h x) :
    E.Word fun x => (Label.encode (hh x)) (a x) := by
  let f x := fields (a x)
  have ht := Env.Word.number (m := fun _ => 5) (n := fun _ => 3)
    (i := fun x => (f x).1) (ha.tag.congr fun x => (frame_eq _).1.symm)
    (fun _ => by dsimp only; decide) (fun _ => by dsimp only; decide)
  have hp := Env.Word.number (m := fun x => 2^h x+1) (n := fun x => h x + 1)
    (i := fun x => (base (a x)).pos) ha.pos (fun _ => Nat.succ_pos _)
    (fun x => by dsimp only; rw [pow_succ]; have := Nat.two_pow_pos (h x); omega)
  have two := E.const 2
  have b := Env.Word.single ha.guess
  have c := (Env.Word.single (ha.bits true)).join b two
  have d := (Env.Word.single (ha.bits false)).join c two
  have e := (Env.Word.single ha.block).join d two
  have k := (Env.Word.single ha.mode).join e two
  have l := (Env.Word.single ha.arity).join k two
  have pay : E.Word fun x => (payload _).put (base (a x)) :=
    hp.join l ((pow.mul two).congr fun x => (pow_succ _ _).symm)
  have hn := Env.Word.number (m := fun _ => 9) (n := fun _ => 4)
    (i := fun x => (phaseFields (Fields.phase (a x))).1)
    (ha.phaseTag.congr fun x => (field_phase_eq _).1.symm)
    (fun _ => by dsimp only; decide) (fun _ => by dsimp only; decide)
  have hi := Env.Word.number (m := fun x => 2^h x) (n := h)
    (i := fun x => (phaseFields (Fields.phase (a x))).2)
    (ha.index.congr fun x => congrArg Fin.val (field_phase_eq _).2.symm)
    (fun _ => Nat.two_pow_pos _) (fun _ => le_rfl)
  have ph : E.Word fun x => (Encoding.phase _).put (Fields.phase (a x)) :=
    hn.join hi (E.const (2^4))
  have pv := ph.join (Env.Word.of_triple ha.reg)
    (((E.const (2^4)).mul pow).congr fun x => (pow_add _ _ _).symm)
  have pv' := (Env.Word.single ha.side).join pv two
  have w := ht.join (pay.join pv' (((pow.mul two).mul (E.const (2^6))).congr
    fun x => by simp only [pow_add,pow_one])) (E.const (2^3))
  apply Env.Word.pad (fun x => Encoding.label (h x)) (i:=a) _ (fun x => by have := hh x; omega)
  refine Env.Num.congr w fun x => ?_
  dsimp only [Encoding.label,Codec.via,Codec.pair,f]
  rw [(frame_eq (a x)).2]
  rfl

private theorem pn (q : Fin 9 × Index n) : number (unphase q) = q.1.val := by
  obtain ⟨u,i⟩ := q
  fin_cases u <;> rfl
private theorem pi' (q : Fin 9 × Index n) :
    (idx (unphase q)).val = if q.1.val = 0 then 0 else q.2.val := by
  obtain ⟨u,i⟩ := q
  fin_cases u <;> rfl

theorem readFrame {t : X → Fin 5} {d : ∀ x, Payload (h x)} {s : X → Bool}
    {v : ∀ x, Phase (Index (h x))} {r : X → Verifier.Bits}
    (ht : E.Num fun x => (t x).val)
    (hp : E.Num fun x => (d x).pos.val) (hr : E.Bit fun x => (d x).arity)
    (hm : E.Bit fun x => (d x).mode) (hb : E.Bit fun x => (d x).block)
    (hs : ∀ b, E.Bit fun x => (d x).bits b) (hg : E.Bit fun x => (d x).guess)
    (hw : E.Bit s) (hn : E.Num fun x => number (v x))
    (hi : E.Num fun x => (idx (v x)).val) (hu : ∀ j, E.Bit fun x => r x j) :
    Visible E fun x => Encoding.unpack (t x,d x,s x,v x,r x) := by
  have off := E.bool false
  have idle := ht.eq (E.const 0)
  have head := ht.eq (E.const 3)
  have both := (ht.eq (E.const 2)).or head
  constructor
  · exact ht.congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact hp.congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (Env.Bit.choice idle off hr).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (Env.Bit.choice idle off hm).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (Env.Bit.choice idle off hb).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · intro j
    exact (Env.Bit.choice idle (hs false) (hs j)).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (Env.Bit.choice idle off hg).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (Env.Bit.choice both hw off).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (head.ite hn (E.const 0)).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · exact (head.ite hi (E.const 0)).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl
  · intro j
    exact (Env.Bit.choice head (hu j) off).congr fun x => by
      try dsimp only
      generalize t x = i; fin_cases i <;> rfl


open Env.Word in
theorem readPacked {b : ∀ x, Block.Bits (h x)} (hh : ∀ x, 4 ≤ h x)
    (u : E.Word b) (pow : E.Num fun x => 2^h x) :
    Visible E fun x => (Encoding.packed (hh x)).get (b x) := by
  let m := fun x => 3+(h x+1+6+(1+(4+h x+3)))
  have two := E.const 2
  have pow' : E.Num fun x => 2^(h x+1) :=
    (pow.mul two).congr fun x => (pow_succ _ _).symm
  have pow'' : E.Num fun x => 2^(h x+1+6) :=
    (pow'.mul (E.const (2^6))).congr fun x => (pow_add _ _ _).symm
  have ph : E.Num fun x => 2^(4+h x) :=
    ((E.const (2^4)).mul pow).congr fun x => (pow_add _ _ _).symm
  have tailPow : E.Num fun x => 2^(1+(4+h x+3)) :=
    (two.mul (ph.mul (E.const (2^3)))).congr fun x => by simp only [pow_add,pow_one]
  have allPow : E.Num fun x => 2^m x :=
    ((E.const (2^3)).mul (pow''.mul tailPow)).congr fun x => by simp only [m,pow_add]
  have z := u.unpad (m:=m) (fun x => by unfold m; have := hh x; omega) allPow
  have tagWord := z.lo (m:=fun _ => 3) (n:=fun x => h x+1+6+(1+(4+h x+3))) (E.const 8)
  have pay := z.hi (m:=fun _ => 3) (n:=fun x => h x+1+6+(1+(4+h x+3))) (E.const 8)
  have dat := pay.lo (m:=fun x => h x+1+6) (n:=fun x => 1+(4+h x+3)) pow''
  have rest := pay.hi (m:=fun x => h x+1+6) (n:=fun x => 1+(4+h x+3)) pow''
  have pos := dat.lo (m:=fun x => h x+1) (n:=fun _ => 6) pow'
  have six := dat.hi (m:=fun x => h x+1) (n:=fun _ => 6) pow'
  have bit0 := (six.lo (m:=fun _ => 1) (n:=fun _ => 5) two).bit
  have five := six.hi (m:=fun _ => 1) (n:=fun _ => 5) two
  have bit1 := (five.lo (m:=fun _ => 1) (n:=fun _ => 4) two).bit
  have four := five.hi (m:=fun _ => 1) (n:=fun _ => 4) two
  have bit2 := (four.lo (m:=fun _ => 1) (n:=fun _ => 3) two).bit
  have three := four.hi (m:=fun _ => 1) (n:=fun _ => 3) two
  have bit3 := (three.lo (m:=fun _ => 1) (n:=fun _ => 2) two).bit
  have twoBits := three.hi (m:=fun _ => 1) (n:=fun _ => 2) two
  have bit4 := (twoBits.lo (m:=fun _ => 1) (n:=fun _ => 1) two).bit
  have one := twoBits.hi (m:=fun _ => 1) (n:=fun _ => 1) two
  have s := (rest.lo (m:=fun _ => 1) (n:=fun x => 4+h x+3) two).bit
  have qr := rest.hi (m:=fun _ => 1) (n:=fun x => 4+h x+3) two
  have q := qr.lo (m:=fun x => 4+h x) (n:=fun _ => 3) ph
  have r := qr.hi (m:=fun x => 4+h x) (n:=fun _ => 3) ph
  have b1 := q.lo (m:=fun _ => 4) (n:=h) (E.const 16)
  have b2 := q.hi (m:=fun _ => 4) (n:=h) (E.const 16)
  have t := tagWord.index (m:=fun _ => 5) (fun _ => by exact Nat.succ_pos _)
    (fun _ => by dsimp only; decide) (E.const 5)
  have p := pos.index (m:=fun x => 2^h x+1) (fun _ => Nat.succ_pos _)
    (fun x => by dsimp only; rw [pow_succ]; have := Nat.two_pow_pos (h x); omega)
    (pow.add (E.const 1))
  have nq := b1.index (m:=fun _ => 9) (fun _ => Nat.succ_pos _)
    (fun _ => by dsimp only; decide) (E.const 9)
  have iq := b2.index (m:=fun x => 2^h x) (fun _ => Nat.two_pow_pos _) (fun _ => le_rfl) pow
  let raw (x : X) := ((payload (h x)).pair (Codec.single.pair
    ((Encoding.phase (h x)).pair (Codec.vector 3)))).get
    fun i => b x (Fin.castLE (show m x ≤ 100*h x by unfold m; have := hh x; omega)
      (Fin.natAdd 3 i))
  apply readFrame (d:=fun x => (raw x).1) (s:=fun x => (raw x).2.1)
    (v:=fun x => (raw x).2.2.1) (r:=fun x => (raw x).2.2.2) t
  · exact p
  · exact bit0
  · exact bit1
  · exact bit2
  · intro j
    cases j
    · exact bit3
    · exact bit4
  · exact one.bit
  · exact s
  · refine nq.congr fun x => ?_
    dsimp only [raw,Encoding.phase,Codec.via,Codec.pair]
    rw [pn]
  · refine ((nq.eq (E.const 0)).ite (E.const 0) iq).congr fun x => ?_
    dsimp only [raw,Encoding.phase,Codec.via,Codec.pair]
    rw [pi']
  · exact r.triple

theorem decoded {c : ∀ x, Cell (h x)} (hh : ∀ x, 16 ≤ h x)
    (u : E.Word fun x => (c x).2) (pow : E.Num fun x => 2^h x) :
    Access E h hh c := by
  let h4 (x : X) : 4 ≤ h x := by have := hh x; omega
  let t (x : X) := (Encoding.packed (h4 x)).get (c x).2
  let p (x : X) := Label.encode (h4 x) (t x) = (c x).2
  let d (x : X) := (alphabet (hh x)).label (c x)
  have ht : Visible E t := readPacked h4 u pow
  have good : E.Test p := (ht.encode h4 pow).eq u
  have same (x : X) : d x = if p x then t x else .idle ⟨0,Nat.succ_pos _⟩ false := by
    change (Label.decode (h4 x) (c x).2).getD _ = _
    unfold Label.decode
    dsimp only
    split <;> rfl
  have ok : E.Test fun x => canonical (hh x) (c x) := by
    refine good.congr fun x => ?_
    change p x ↔ Label.encode (h4 x) (d x) = (c x).2
    constructor
    · exact fun y => by rw [same,if_pos y]; exact y
    · intro he
      have e : t x = d x := by
        unfold t
        rw [←he]
        exact (Encoding.packed (h4 x)).recover _
      unfold p
      rw [e,he]
  refine ⟨ok,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (good.ite ht.tag (E.const 0)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (good.ite ht.pos (E.const 0)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (Env.Bit.choice good ht.arity (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (Env.Bit.choice good ht.mode (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (Env.Bit.choice good ht.block (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · intro j
    refine (Env.Bit.choice good (ht.bits j) (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (Env.Bit.choice good ht.guess (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (Env.Bit.choice good ht.side (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (good.ite ht.phaseTag (E.const 0)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · refine (good.ite ht.index (E.const 0)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl
  · intro j
    refine (Env.Bit.choice good (ht.reg j) (E.bool false)).congr fun x => ?_
    unfold d at same
    simp only [same]
    split <;> rfl

end
end ShortGroups.Raw.Standard.Fields
