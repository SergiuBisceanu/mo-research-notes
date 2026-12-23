import ShortGroups.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bits

/-!
A concrete machine for the lower bound. On a raw program it searches for the
first successful bounded evaluation at zero. A second input convention runs a
program on a numerical argument and forces its output to occur as an input of
a further evaluation. This lets a time bound control arbitrary computable values.
-/

namespace ShortGroups

theorem maxOrder_mono : Monotone maxOrder := by
  intro m n h
  apply Finset.sup_le
  rintro ⟨d,r,l,w⟩ _
  split
  next hp =>
    let q : SyntaxAt n := ⟨⟨d.val,by omega⟩,⟨r.val,by omega⟩,fun i => ⟨(l i).val,by omega⟩,w⟩
    exact order_le q (hp.trans h)
  next => exact Nat.zero_le _

namespace Deadline

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

/-- While reading from the right, remember the entire binary value, the
number of initial ones, and the binary value after the first zero. -/
private abbrev State := ℕ × ℕ × ℕ

private def step (b : Bool) (x : State) : State :=
  (Nat.bit b x.1, bif b then (x.2.1+1,x.2.2) else (0,x.1))

private def read (p : List Bool) : State := p.foldr step (0,0,0)

private theorem read_bits (n : ℕ) : (read n.bits).1 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [read]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

private theorem length_bits (n : ℕ) : n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,List.length_cons,Nat.bit_val]
    cases b <;> simp_all <;> omega

/-- `0` followed by the binary index runs the original code. With `n+1` ones
before the delimiter, use `n` as input and feed the result to the zero code. -/
def pack (c : Code) (k : ℕ) : List Bool :=
  List.replicate k true ++ false :: (encode c).bits

private theorem read_pack (c : Code) (k : ℕ) : (read (pack c k)).2 = (k,encode c) := by
  induction k with
  | zero => exact congrArg (fun x => (0,x)) (read_bits (encode c))
  | succ k ih =>
    rw [show pack c (k+1) = true :: pack c k by simp [pack,List.replicate_succ]]
    change ((read (pack c k)).2.1 + 1,(read (pack c k)).2.2) = _
    rw [ih]

def program (p : List Bool) : Code :=
  let c := ofNat Code (read p).2.2
  Nat.casesOn (read p).2.1 c fun n => .comp .zero (.comp c (Code.const n))

theorem program_raw (c : Code) : program (pack c 0) = c := by
  simp [program,read_pack]

theorem program_arg (c : Code) (n : ℕ) :
    program (pack c (n+1)) = .comp .zero (.comp c (Code.const n)) := by
  simp [program,read_pack]

private theorem read_primrec : Primrec read := by
  open Primrec in
  have s : Primrec fun x : Bool × State => step x.1 x.2 := by
    have bit : Primrec fun x : Bool × State => Nat.bit x.1 x.2.1 :=
      (nat_add.comp (nat_mul.comp (const 2) (fst.comp snd)) ((dom_bool Bool.toNat).comp fst)).of_eq
        fun x => (Nat.bit_val _ _).symm
    exact bit.pair (Primrec.cond fst
      ((Primrec.succ.comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))
      ((const 0).pair (fst.comp snd)))
  exact Primrec.list_foldr (h := fun _ x => step x.1 x.2) Primrec.id
    (Primrec.const (0,0,0)) (s.comp Primrec.snd).to₂

theorem program_primrec : Primrec program := by
  have hc : Primrec fun p => ofNat Code (read p).2.2 :=
    (Primrec.ofNat Code).comp (Primrec.snd.comp (Primrec.snd.comp read_primrec))
  exact Primrec.nat_casesOn (Primrec.fst.comp (Primrec.snd.comp read_primrec)) hc
    (primrec₂_comp.comp (Primrec.const .zero)
      (primrec₂_comp.comp (hc.comp Primrec.fst) (primrec_const.comp Primrec.snd))).to₂

def run (p : List Bool) : Part ℕ :=
  Nat.rfind fun k => Part.some (evaln k (program p) 0).isSome

theorem run_partrec : Partrec run := by
  have h : Computable₂ fun p k => (evaln k (program p) 0).isSome :=
    (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair (program_primrec.comp Primrec.fst)).pair (Primrec.const 0)))).to_comp.to₂
  exact Partrec.rfind h.partrec₂

open Classical in
noncomputable def machine : Machine := fun p => (run p).toOption

/-- Partial recursiveness concerns the graph of the option-valued machine.
There is no claim of a total algorithm deciding whether the result is none. -/
theorem machine_partrec : Partrec fun p => Part.ofOption (machine p) := by
  classical
  refine run_partrec.of_eq fun p => ?_
  apply Part.ext
  intro t
  change t ∈ run p ↔ t ∈ Part.ofOption (run p).toOption
  simp

theorem machine_spec (p : List Bool) (t : ℕ) : machine p = some t ↔
    (evaln t (program p) 0).isSome ∧ ∀ k < t, (evaln k (program p) 0).isSome = false := by
  classical
  unfold machine run
  rw [Part.toOption_eq_some_iff,Nat.mem_rfind]
  simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false)]

theorem machine_halts (p : List Bool) : (program p |>.eval 0).Dom ↔ ∃ t, machine p = some t := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k,hk⟩ := evaln_complete.mp hx
    have hs : (evaln k (program p) 0).isSome := Option.isSome_iff_exists.mpr ⟨x,hk⟩
    obtain ⟨t,ht,_⟩ := Nat.rfind_min' (p := fun j => (evaln j (program p) 0).isSome) hs
    exact ⟨t,Part.toOption_eq_some_iff.mpr ht⟩
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ((machine_spec p t).mp ht).1
    exact Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩

theorem value_le_busy {p : List Bool} {t b : ℕ} (ht : machine p = some t)
    (hlen : p.length ≤ b) : t ≤ busy machine b := by
  let q : Tape b := ⟨⟨p.length,by omega⟩,p.get⟩
  have he : input q = p := List.ofFn_get _
  unfold busy
  exact le_trans (by simp [he,ht]) (Finset.le_sup (Finset.mem_univ q))

def budget (C : ℕ) (c : Code) := C * (encode c + 16)

theorem budget_computable (C : ℕ) : Computable (budget C) :=
  (Primrec.nat_mul.comp (Primrec.const C)
    (Primrec.nat_add.comp Primrec.encode (Primrec.const 16))).to_comp

variable {C : ℕ} {f : ℕ → ℕ}

theorem raw_bound (lower : ∀ n ≥ 16, busy machine (n * Nat.log 2 n) ≤ maxOrder (C*n))
    (c : Code) {t : ℕ} (ht : machine (pack c 0) = some t) : t ≤ maxOrder (budget C c) := by
  apply le_trans _ (lower (encode c + 16) (by omega))
  apply value_le_busy ht
  have h : 1 ≤ Nat.log 2 (encode c + 16) :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  simp only [pack,List.length_append,List.length_replicate,List.length_cons,Nat.mul_one]
  have := length_bits (encode c)
  omega

/-- A pointwise upper bound on the maximal order gives an effective deadline
for every code, at a total computable argument. -/
theorem cutoff (lower : ∀ n ≥ 16, busy machine (n * Nat.log 2 n) ≤ maxOrder (C*n))
    (major : ∀ k, maxOrder k ≤ f k) (c : Code) :
    (c.eval 0).Dom ↔ (evaln (f (budget C c)) c 0).isSome := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (machine_halts (pack c 0)).mp (by rwa [program_raw])
    have e := ((machine_spec _ _).mp ht).1
    rw [program_raw] at e
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp e
    exact Option.isSome_iff_exists.mpr
      ⟨x,evaln_mono ((raw_bound lower c ht).trans (major _)) hx⟩
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩

theorem no_computable_majorant
    (lower : ∀ n ≥ 16, busy machine (n * Nat.log 2 n) ≤ maxOrder (C*n))
    (major : ∀ k, maxOrder k ≤ f k) : ¬ Computable f := by
  intro hf
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => (evaln (f (budget C c)) c 0).isSome, ?_,
    funext fun c => propext (cutoff lower major c)⟩
  exact Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
    (((hf.comp (budget_computable C)).pair Computable.id).pair (Computable.const 0)))

/-- Forcing the value of the program to be the input of another evaluation
makes every successful cutoff strictly larger than that value. -/
theorem argument (c : Code) (n v : ℕ) (hc : c.eval n = Part.some v) :
    ∃ t, machine (pack c (n+1)) = some t ∧ v < t := by
  let d := Code.comp c (Code.const n)
  have he : d.eval 0 = Part.some v := by
    change ((Code.const n).eval 0).bind c.eval = _
    rw [eval_const, Part.bind_some, hc]
  have dom : ((program (pack c (n+1))).eval 0).Dom := by
    rw [program_arg]
    change ((d.eval 0).bind Code.zero.eval).Dom
    rw [he, Part.bind_some]
    trivial
  obtain ⟨t,ht⟩ := (machine_halts _).mp dom
  refine ⟨t,ht,?_⟩
  have hh := ((machine_spec _ _).mp ht).1
  rw [program_arg] at hh
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hh
  cases t with
  | zero => simp [evaln] at hx
  | succ k =>
    have e : evaln (k+1) (.comp .zero d) 0 =
        (evaln (k+1) d 0).bind (evaln (k+1) .zero) := by rw [evaln.eq_7]; simp [guard]
    change evaln (k+1) (.comp .zero d) 0 = some x at hx
    rw [e] at hx
    obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp hx
    have mem : y ∈ d.eval 0 := evaln_sound hy
    rw [he,Part.mem_some_iff] at mem
    subst y
    exact evaln_bound hz

private theorem fits (c : Code) (C : ℕ) : ∃ N, ∀ n ≥ N,
    ∃ m ≥ 16, C*m ≤ n ∧ (pack c (n+1)).length ≤ m * Nat.log 2 m := by
  let d := C + 1
  have hd : 0 < d := Nat.succ_pos _
  let M := 16 + 2^(d+1) + d + (encode c).bits.length
  refine ⟨M*d,?_⟩
  intro n hn
  let m := n / d
  have hm : M ≤ m := (Nat.le_div_iff_mul_le hd).mpr hn
  unfold M at hm
  have pos : 0 ≤ 2^(d+1) := Nat.zero_le _
  refine ⟨m,by omega, (Nat.mul_le_mul_right m (show C ≤ d by omega)).trans (Nat.mul_div_le n d),?_⟩
  have log : d+1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
  apply le_trans _ (Nat.mul_le_mul_left m log)
  have lt : n < d * (m + 1) := Nat.lt_mul_div_succ n hd
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d m] at lt
  simp only [pack,List.length_append,List.length_replicate,List.length_cons,Nat.mul_add,Nat.mul_one]
  omega

/-- Strict domination holds at every sufficiently large argument, including
the arguments between successive multiples of the presentation constant. -/
theorem dominates (lower : ∀ n ≥ 16, busy machine (n * Nat.log 2 n) ≤ maxOrder (C*n))
    (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < maxOrder n := by
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  obtain ⟨N,hN⟩ := fits c C
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨m,hm,le,len⟩ := hN n hn
  obtain ⟨t,ht,hlt⟩ := argument c n (f n) (congrFun hc n)
  exact hlt.trans_le ((value_le_busy ht len).trans ((lower m hm).trans (maxOrder_mono le)))

end Deadline
end ShortGroups
