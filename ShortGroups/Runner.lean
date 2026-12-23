import Mathlib.Computability.TMToPartrec
import ShortGroups.Clock

/-!
A fixed finite binary interpreter for each partial recursive clock.
The stack compiler reads natural numbers in binary, with the most
significant bit at the left of the tape. A leading one preserves every
initial zero of the program. Returning the number with a leading one and
s trailing zeros forces a nonblank cell at distance at least s. No time
bound for the simulation itself is required.
-/

noncomputable section

namespace ShortGroups.Beaver

open Turing

namespace Runner

open PartrecToTM2

def number (p : List Bool) : ℕ := p.foldl (fun n b => Nat.bit b n) 1

private def digit (b : Bool) : Γ' := bif b then .bit1 else .bit0

private theorem digits (p : List Bool) :
    (trNat (number p)).reverse = Γ'.bit1 :: p.map digit := by
  suffices ∃ n : PosNum, number p = (n : ℕ) ∧
      (trPosNum n).reverse = Γ'.bit1 :: p.map digit by
    obtain ⟨n,e,h⟩ := this
    rw [trNat,e,PosNum.cast_to_nat,PosNum.cast_to_num]
    exact h
  induction p using List.reverseRecOn with
  | nil => exact ⟨.one, rfl, rfl⟩
  | append_singleton p b ih =>
    obtain ⟨n,e,h⟩ := ih
    refine ⟨PosNum.bit b n, ?_, ?_⟩
    · rw [PosNum.bit_to_nat, ← e, number, number, List.foldl_append]; rfl
    · cases b <;> simp [PosNum.bit,trPosNum,h,digit]

private theorem number_inj : Function.Injective number := by
  intro p q eq
  have h := congrArg (fun x => (trNat x).reverse) eq
  simp only [digits,List.cons.injEq,true_and] at h
  have inj : Function.Injective digit := by
    intro b c; cases b <;> cases c <;> simp [digit]
  exact List.map_injective_iff.mpr inj h

private theorem number_pr : Primrec number := by
  have bit : Primrec fun a : ℕ × Bool => Nat.bit a.2 a.1 := by
    refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0))).of_eq ?_
    rintro ⟨n,b⟩
    cases b <;> simp [Nat.bit_val]
  exact Primrec.list_foldl Primrec.id (Primrec.const 1) (bit.comp Primrec.snd).to₂

private def bitsOf (n : ℕ) : List Bool := (Encodable.decode (α := List Bool) n).iget

private def findBits (n : ℕ) : Part ℕ :=
  Nat.rfind fun k => Part.some (decide (number (bitsOf k) = n))

private theorem findBits_eq (p : List Bool) :
    ∃ k, k ∈ findBits (number p) ∧ bitsOf k = p := by
  have hd : (findBits (number p)).Dom := by
    refine Nat.rfind_dom.mpr ⟨Encodable.encode p, ?_, fun _ => trivial⟩
    simp [bitsOf,Encodable.encodek]
  obtain ⟨k,hk⟩ := Part.dom_iff_mem.mp hd
  refine ⟨k, hk, number_inj ?_⟩
  have spec := Nat.rfind_spec hk
  simpa only [Part.mem_some_iff, true_eq_decide_iff] using spec

/-- A single code, independent of both the program and the successful output. -/
private theorem compileExact {V : Machine} (h : Invariance.Effective V) :
    ∃ c : ToPartrec.Code, (∀ p s, V p = some s →
      [number (List.replicate s false)] ∈ c.eval [number p]) ∧
        ∀ p, (c.eval [number p]).Dom → (V p).isSome := by
  have pbits : Primrec bitsOf := Primrec.option_iget.comp Primrec.decode
  have pf : Partrec findBits := Partrec.rfind
    (Primrec.eq.decide.comp (number_pr.comp (pbits.comp Primrec.snd))
      Primrec.fst).to₂.to_comp.partrec₂
  let out (s : ℕ) := number (List.replicate s false)
  have pout : Primrec out := by
    refine (number_pr.comp (Primrec.list_map Primrec.list_range (Primrec₂.const false))).of_eq ?_
    intro s
    simp [out,List.map_const']
  let run (n : ℕ) := (findBits n).bind fun k => (Part.ofOption (V (bitsOf k))).map out
  have pr : Partrec run := pf.bind
    (((Partrec.comp h (pbits.comp Primrec.snd).to_comp).map
      (pout.comp Primrec.snd).to_comp.to₂).to₂)
  obtain ⟨c,hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr pr)
  have E (p : List Bool) : c.eval [number p] = Part.map (fun x => [x]) (run (number p)) :=
    hc ⟨[number p],rfl⟩
  refine ⟨c,?_,?_⟩
  case refine_2 =>
    intro p hp
    rw [E] at hp
    change (run (number p)).Dom at hp
    obtain ⟨_,ho⟩ := Part.dom_iff_mem.mp hp
    obtain ⟨k,hk,hout⟩ := Part.mem_bind_iff.mp ho
    obtain ⟨j,hj,hp⟩ := findBits_eq p
    have eq := Part.mem_unique hk hj
    subst k
    rw [hp] at hout
    obtain ⟨s,hs,_⟩ := (Part.mem_map_iff _).mp hout
    exact Option.isSome_iff_exists.mpr ⟨s,Part.mem_ofOption.mp hs⟩
  intro p s e
  have mem : out s ∈ run (number p) := by
    obtain ⟨k,hk,eqk⟩ := findBits_eq p
    refine Part.mem_bind_iff.mpr ⟨k,hk,Part.mem_map out (Part.mem_ofOption.mpr ?_)⟩
    rwa [eqk]
  rw [E]
  exact Part.mem_map _ mem

private abbrev Alpha := TM2to1.Γ' K' (fun _ => Γ')

private def pack (a : Γ') : Alpha :=
  (false, Function.update (fun _ => none) K'.main (some a))

private def header : List Alpha := [(true,(pack Γ'.cons).2), pack Γ'.bit1]

private theorem initial (p : List Bool) :
    TM2to1.trInit (Γ := fun _ : K' => Γ') K'.main (trList [number p]) =
      header ++ p.map (pack ∘ digit) := by
  simp [TM2to1.trInit, trList, digits, List.map_map, Function.comp_def, header, pack]

private theorem marked (s : ℕ) {L : ListBlank (K' → Option Γ')}
    (h : L.map (proj K'.main) =
      ListBlank.mk ((trList [number (List.replicate s false)]).map some).reverse) :
    (TM2to1.addBottom (Γ := fun _ => Γ') L).nth s ≠ default := by
  intro eq
  have en : (L.nth s) K'.main = none := by
    rw [← TM2to1.addBottom_nth_snd (Γ := fun _ => Γ') L, eq]; rfl
  rw [← proj_map_nth, h, ListBlank.nth_mk, List.getI_eq_iget_getElem?, ← List.map_reverse,
    List.getElem?_map] at en
  have lt : s < (trList [number (List.replicate s false)]).reverse.length := by
    simp [trList,digits]; omega
  rw [List.getElem?_eq_getElem lt] at en
  contradiction

private theorem init_eq (c : ToPartrec.Code) (p : List Bool) :
    letI : Inhabited Λ' := ⟨trNormal c .halt⟩
    TM2.init (Γ := fun _ : K' => Γ') (Λ := Λ') (σ := Option Γ')
      K'.main (trList [number p]) = PartrecToTM2.init c [number p] := by
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k
  cases k <;> rfl

private theorem dom (c : ToPartrec.Code) (p : List Bool) :
    letI : Inhabited Λ' := ⟨trNormal c .halt⟩
    (TM1.eval (TM2to1.tr tr) (header ++ p.map (pack ∘ digit))).Dom ↔
      (c.eval [number p]).Dom := by
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  rw [← initial,TM2to1.tr_eval_dom,TM2.eval,init_eq c p,PartrecToTM2.tr_eval]
  rfl

private theorem stackRun (c : ToPartrec.Code) (p : List Bool) (s : ℕ)
    (e : [number (List.replicate s false)] ∈ c.eval [number p]) :
    letI : Inhabited Λ' := ⟨trNormal c .halt⟩
    trList [number (List.replicate s false)] ∈ TM2.eval tr K'.main (trList [number p]) := by
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  change _ ∈ TM2.eval tr K'.main _
  rw [TM2.eval,init_eq c p,PartrecToTM2.tr_eval]
  exact Part.mem_map _ (Part.mem_map _ e)

private theorem tape (c : ToPartrec.Code) (p : List Bool) (s : ℕ)
    (e : [number (List.replicate s false)] ∈ c.eval [number p]) :
    letI : Inhabited Λ' := ⟨trNormal c .halt⟩
    ∃ t, t ∈ TM1.eval (TM2to1.tr tr) (header ++ p.map (pack ∘ digit)) ∧ t.nth s ≠ default := by
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  have h := stackRun c p s e
  have hd := (TM2to1.tr_eval_dom tr _ _).mpr (Part.dom_iff_mem.mpr ⟨_,h⟩)
  obtain ⟨t,ht⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨S, L, eq, hL, main⟩ := TM2to1.tr_eval tr _ _ ht h
  refine ⟨t, by rwa [initial] at ht, ?_⟩
  rw [← eq]
  apply marked
  rw [hL,main]

section Binary

variable {Γ Λ σ : Type} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
    (enc0 : enc default = List.Vector.replicate n false) (back : ∀ a, dec (enc a) = a)

private theorem skip (xs : List Bool) (t : ListBlank Bool) (i : ℕ) :
    (ListBlank.append xs t).nth (xs.length + i) = t.nth i := by
  refine t.induction_on fun ys => ?_
  rw [ListBlank.append_mk, ListBlank.nth_mk, ListBlank.nth_mk,
    List.getI_eq_iget_getElem?, List.getI_eq_iget_getElem?,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem beginWith (xs : List Bool) (t : ListBlank Bool) (h : true ∈ xs) :
    ∃ i, (ListBlank.append xs t).nth i = true := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  refine ⟨i, t.induction_on fun ys => ?_⟩
  rw [ListBlank.append_mk,ListBlank.nth_mk,List.getI_eq_iget_getElem?,
    List.getElem?_append_left hi,List.getElem?_eq_getElem hi,e]

include enc0 back

private theorem codeMark {a : Γ} (h : a ≠ default) : true ∈ (enc a).toList := by
  by_contra ht
  apply h
  apply Function.LeftInverse.injective (show Function.LeftInverse dec enc from back)
  rw [enc0]
  apply List.Vector.toList_injective
  change _ = List.replicate n false
  refine List.eq_replicate_iff.mpr ⟨List.Vector.toList_length _, ?_⟩
  rintro (_|_) hx
  · rfl
  · exact (ht hx).elim

/-- A nonblank cell at displacement s supplies a one at displacement
at least s after the block encoding. -/
private theorem displacement (s : ℕ) (t : ListBlank Γ)
    (hf : ∃ m, (enc default).toList = List.replicate m default)
    (h : t.nth s ≠ default) :
    ∃ i ≥ s, (t.flatMap (fun x => (enc x).toList) hf).nth i = true := by
  have pos : 0 < n := by
    have := List.length_pos_of_mem (codeMark enc dec enc0 back h)
    rwa [List.Vector.toList_length] at this
  induction s generalizing t with
  | zero =>
    obtain ⟨a,u,rfl⟩ := t.exists_cons
    rw [ListBlank.nth_zero,ListBlank.head_cons] at h
    rw [ListBlank.cons_flatMap]
    obtain ⟨i,hi⟩ := beginWith _ (u.flatMap (fun x => (enc x).toList) hf) (codeMark enc dec enc0 back h)
    exact ⟨i, Nat.zero_le _, hi⟩
  | succ s ih =>
    obtain ⟨a,u,rfl⟩ := t.exists_cons
    rw [ListBlank.nth_succ,ListBlank.tail_cons] at h
    obtain ⟨i,hi,e⟩ := ih u h
    rw [ListBlank.cons_flatMap]
    exact ⟨(enc a).toList.length+i, by rw [List.Vector.toList_length]; omega,
      (skip _ _ _).trans e⟩

private theorem binary (M : Λ → TM1.Stmt Γ Λ σ) {l : List Γ} {t : ListBlank Γ}
    {s : ℕ} (ev : t ∈ TM1.eval M l) (h : t.nth s ≠ default) :
    ∃ t', t' ∈ TM0.eval (TM1to0.tr (TM1to1.tr enc dec M))
      (l.flatMap fun a => (enc a).toList) ∧ ∃ i ≥ s, t'.nth i = true := by
  obtain ⟨c,hc,rfl⟩ := (Part.mem_map_iff _).mp ev
  have start : TM1to1.trCfg enc enc0 (TM1.init l : TM1.Cfg Γ Λ σ) =
      TM1.init (l.flatMap fun a => (enc a).toList) := by
    simp only [TM1.init,TM1to1.trCfg,Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk',
      TM1to1.trTape',ListBlank.flatMap_mk,List.flatMap_nil]
    rfl
  obtain ⟨_,rfl,hb⟩ := Turing.tr_eval (TM1to1.tr_respects dec M (enc0 := enc0) back) start hc
  rw [TM1to0.tr_eval]
  refine ⟨_, Part.mem_map _ hb, ?_⟩
  cases c
  simp only [TM1to1.trCfg,TM1to1.trTape,TM1to1.trTape',Tape.mk'_right₀]
  exact displacement enc dec enc0 back _ _ _ h

end Binary

/-- Restrict the accessible labels to a finite type. On unreachable
labels the retraction may use any value. -/
private theorem restrict {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) {S : Finset Λ}
    (hs : TM0.Supports M S) :
    ∃ (_ : Inhabited ↥S) (N : TM0.Machine Γ ↥S),
      ∀ l, TM0.eval N l = TM0.eval M l := by
  classical
  letI : Inhabited ↥S := ⟨⟨default,hs.1⟩⟩
  let i : PointedMap Γ Γ := ⟨id,rfl⟩
  let r : PointedMap Λ ↥S :=
    ⟨fun q => if h : q ∈ S then ⟨q,h⟩ else default, by
      exact dif_pos (show default ∈ S from hs.1)⟩
  have inv : ∀ q ∈ (S : Set Λ), Subtype.val (r.f q) = q := by
    intro q hq
    have h : q ∈ S := hq
    simp [r,h]
  have sim := M.map_respects i i r Subtype.val hs (fun _ => rfl) inv
  refine ⟨inferInstance,M.map i i r.f Subtype.val,?_⟩
  intro l
  have e : TM0.Cfg.map i r.f (TM0.init l) = TM0.init l := by
    simp [TM0.init,TM0.Cfg.map,Tape.map_mk₁,i,PointedMap.map_pt]
  have keep (c : TM0.Cfg Γ Λ) : (TM0.Cfg.map i r.f c).Tape.right₀ = c.Tape.right₀ := by
    cases c
    apply ListBlank.ext
    intro n
    cases n <;> simp [TM0.Cfg.map,Tape.right₀,Tape.map,ListBlank.nth_zero,ListBlank.head_cons,
      ListBlank.nth_succ,ListBlank.tail_cons,ListBlank.nth_map,i]
  apply Part.ext
  intro t
  rw [TM0.eval,TM0.eval,Part.mem_map_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨c,⟨_,rfl⟩,hc⟩ := Turing.tr_eval_rev sim ⟨hs.1,e⟩ hd
    exact ⟨_,hc,(keep c).symm⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨d,⟨_,rfl⟩,hd⟩ := Turing.tr_eval sim ⟨hs.1,e⟩ hc
    exact ⟨_,hd,keep c⟩

private def stackTypes : Fintype K' where
  elems := {.main, .rev, .aux, .stack}
  complete k := by cases k <;> simp

open scoped Classical in
theorem finite {V : Machine} (h : Invariance.Effective V) : Writes V := by
  obtain ⟨c,hc,_⟩ := compileExact h
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  letI : Fintype K' := stackTypes
  obtain ⟨n,enc,dec,enc0,back⟩ := TM1to1.exists_enc_dec (Γ := Alpha)
  have ss := TM2to1.tr_supports tr (tr_supports c .halt)
  have sb := TM1to1.tr_supports enc dec _ ss
  have sm := TM1to0.tr_supports _ sb
  obtain ⟨inh,M,hM⟩ := restrict _ sm
  let bits (a : Alpha) := (enc a).toList
  refine ⟨_,inferInstance,inh,M,header.flatMap bits,bits ∘ pack ∘ digit,?_⟩
  intro p s e
  obtain ⟨t,ht,mark⟩ := tape c p s (hc p s e)
  obtain ⟨u,hu,dist⟩ := binary enc dec enc0 back _ ht mark
  rw [← hM] at hu
  obtain ⟨d,hd,read⟩ := (Part.mem_map_iff _).mp hu
  simp only [List.flatMap_append,List.flatMap_map] at hd
  exact ⟨d,hd,read.symm ▸ dist⟩

/-- Prepay the length of the initial string. A machine satisfying this output
condition cannot halt in fewer steps than the original clock reports. -/
private def inflate (V : Machine) : Machine :=
  fun p => (V p).map (fun s => p.length + 2 + s)

private theorem inflate_pr {V : Machine} (h : Invariance.Effective V) :
    Invariance.Effective (inflate V) := by
  have add : Primrec₂ fun (p : List Bool) (s : ℕ) => p.length + 2 + s :=
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.const 2)) Primrec.snd).to₂
  refine (Partrec.map h add.to_comp).of_eq fun p => ?_
  cases e : V p <;> simp [inflate,e]

open scoped Classical in
theorem clock {V : Machine} (h : Invariance.Effective V) :
    ∃ M : Clock.Finite, (∀ p, M.value p = none ↔ V p = none) ∧ Executes M.value V [] := by
  obtain ⟨c,hc,rev⟩ := compileExact (inflate_pr h)
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  letI : Fintype K' := stackTypes
  have ss := TM2to1.tr_supports tr (tr_supports c .halt)
  have sm := TM1to0.tr_supports _ ss
  obtain ⟨inh,N,he⟩ := restrict _ sm
  let M : Clock.Finite := {
    Γ := Alpha
    Λ := _
    tm := N
    a := (true,(pack Γ'.cons).2)
    b := pack .bit1
    digit := pack ∘ digit }
  have eq (p : List Bool) :
      TM0.eval M.tm (M.input p) = TM1.eval (TM2to1.tr tr) (header ++ p.map (pack ∘ digit)) := by
    change TM0.eval N (header ++ p.map (pack ∘ digit)) = _
    rw [he,TM1to0.tr_eval]
  have executes : Executes M.value V [] := by
    intro p s hs
    have e : inflate V p = some (p.length+2+s) := by simp [inflate,hs]
    obtain ⟨t,ht,mark⟩ := tape c p _ (hc p _ e)
    rw [← eq] at ht
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp
      ((M.halts p).mpr (Part.dom_iff_mem.mpr ⟨t,ht⟩))
    refine ⟨k,hk,?_⟩
    have out : (M.orbit p k).Tape.right₀ = t :=
      Part.mem_unique (Part.mem_map (fun x : M.Config => x.Tape.right₀) (M.eval_of_value hk)) ht
    by_contra bad
    apply mark
    rw [← out,Turing.Tape.right₀_nth]
    apply M.range
    simp [Clock.Finite.input]
    omega
  refine ⟨M,?_,executes⟩
  intro p
  constructor
  · intro hx
    cases e : V p with
    | none => rfl
    | some s =>
      obtain ⟨k,hk,_⟩ := executes _ _ e
      rw [List.nil_append,hx] at hk
      contradiction
  · intro hx
    cases e : M.value p with
    | none => rfl
    | some k =>
      have hd := (M.halts p).mp (Option.isSome_iff_exists.mpr ⟨_,e⟩)
      rw [eq,dom] at hd
      have := rev p hd
      simp [inflate,hx] at this

end Runner

/-- Any partial recursive clock has a fixed binary implementation with
a final mark at distance at least the reported value. -/
theorem writes {V : Machine} (h : Invariance.Effective V) : Writes V := Runner.finite h

end ShortGroups.Beaver

namespace ShortGroups.Clock

theorem runner {V : Machine} (h : Invariance.Effective V) :
    ∃ M : Finite, (∀ p, M.value p = none ↔ V p = none) ∧ Executes M.value V [] :=
  Beaver.Runner.clock h

end ShortGroups.Clock
