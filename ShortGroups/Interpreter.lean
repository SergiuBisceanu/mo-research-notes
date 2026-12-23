import ShortGroups.Consequences
import ShortGroups.Effective

/-!
A concrete interpreter with a fixed prefix for each partial recursive
function. Its clock reports a padded cutoff. The prefix is a unary code
index and a delimiter, followed by literal data without an expansion factor.
-/

noncomputable section

namespace ShortGroups.Interpreter

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable

private abbrev State := List Bool × ℕ × List Bool

private def step (b : Bool) (x : State) : State :=
  (b :: x.1, bif b then (x.2.1+1,x.2.2) else (0,x.1))

private def read (p : List Bool) : State := p.foldr step ([],0,[])

private theorem read_fst (p : List Bool) : (read p).1 = p := by
  induction p with
  | nil => rfl
  | cons b p ih => exact congrArg (b :: ·) ih

private theorem read_primrec : Primrec read := by
  open Primrec in
  have s : Primrec fun x : Bool × State => step x.1 x.2 :=
    (list_cons.comp fst (fst.comp snd)).pair (Primrec.cond fst
      ((Primrec.succ.comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))
      ((const 0).pair (fst.comp snd)))
  exact Primrec.list_foldr (h := fun _ x => step x.1 x.2) Primrec.id
    (Primrec.const ([],0,[])) (s.comp Primrec.snd).to₂

def tag (c : Code) := List.replicate (encode c) true ++ [false]

private theorem read_tag (c : Code) (xs : List Bool) :
    (read (tag c ++ xs)).2 = (encode c,xs) := by
  unfold tag
  induction encode c with
  | zero => exact congrArg (fun x => (0,x)) (read_fst xs)
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    change ((read _).2.1+1,(read _).2.2) = _
    rw [ih]

def index (p : List Bool) := (read p).2.1
def data (p : List Bool) := (read p).2.2
def program (p : List Bool) := ofNat Code (index p)

theorem index_primrec : Primrec index := Primrec.fst.comp (Primrec.snd.comp read_primrec)
theorem data_primrec : Primrec data := Primrec.snd.comp (Primrec.snd.comp read_primrec)

theorem program_tag (c : Code) (xs : List Bool) : program (tag c ++ xs) = c := by
  simp [program,index,read_tag]

theorem data_tag (c : Code) (xs : List Bool) : data (tag c ++ xs) = xs := by
  simp [data,read_tag]

def check (p : List Bool) (k : ℕ) : Bool :=
  decide ((evaln k (program p) (encode (data p))).getD k < k)

theorem check_primrec : Primrec₂ check := by
  have hc : Primrec program := (Primrec.ofNat Code).comp index_primrec
  exact (Primrec.nat_lt.decide.comp
    (Primrec.option_getD.comp (primrec_evaln.comp
      ((Primrec.snd.pair (hc.comp Primrec.fst)).pair
        (Primrec.encode.comp (data_primrec.comp Primrec.fst)))) Primrec.snd) Primrec.snd).to₂

theorem check_iff (p : List Bool) (k : ℕ) : check p k = true ↔
    ∃ x < k, evaln k (program p) (encode (data p)) = some x := by
  unfold check
  cases h : evaln k (program p) (encode (data p)) <;> simp

/-- Along a recursive branch of bounded evaluation either the fuel drops
or the code is replaced by a smaller subcode. The exponential clock allows
a full binary tree of this depth. -/
def clock (p : List Bool) (k : ℕ) := 2^(k + index p + 2)

private theorem pow_primrec : Primrec fun n : ℕ => 2^n := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq ?_
  intro n
  change (fun x : ℕ => x*2)^[n] 1 = _
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',pow_succ,ih]

theorem clock_primrec : Primrec₂ clock :=
  (pow_primrec.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd (index_primrec.comp Primrec.fst)) (Primrec.const 2))).to₂

def time (p : List Bool) : Part ℕ := Nat.rfind fun k => Part.some (check p k)

open Classical in
def U : Machine := fun p => ((time p).map (clock p)).toOption

theorem partrec : Partrec fun p => Part.ofOption (U p) := by
  classical
  have h : Partrec time := Partrec.rfind check_primrec.to_comp.partrec₂
  refine (h.map clock_primrec.to_comp).of_eq fun p => ?_
  apply Part.ext
  intro t
  simp [U]

theorem spec (p : List Bool) (t : ℕ) :
    U p = some t ↔ ∃ k ∈ time p, clock p k = t := by
  classical
  rw [U,Part.toOption_eq_some_iff,Part.mem_map_iff]

theorem by_clock (p : List Bool) (h : ℕ) :
    (∃ t ≤ h, U p = some t) ↔ ∃ k ≤ h, clock p k ≤ h ∧ check p k = true := by
  constructor
  · rintro ⟨t,ht,hu⟩
    obtain ⟨k,hk,rfl⟩ := (spec _ _).mp hu
    have le : k < clock p k := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    exact ⟨k,le.le.trans ht,ht,(Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm⟩
  · rintro ⟨k,_,ht,hk⟩
    obtain ⟨j,hj,hjk⟩ := Nat.rfind_min' (p := check p) hk
    have le : clock p j ≤ clock p k := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.add_le_add_right hjk _) _)
    exact ⟨clock p j,le.trans ht,(spec _ _).mpr ⟨j,hj,rfl⟩⟩

/-- Saturation avoids building a nested pairing code larger than the
cutoff. Arguments at or above k cannot pass a k-bounded evaluation. -/
def clipped (k : ℕ) (xs : List Bool) : ℕ :=
  xs.foldr (fun b n => min ((Nat.pair (encode b) n).succ) k) 0

theorem clipped_eq (k : ℕ) (xs : List Bool) : clipped k xs = min (encode xs) k := by
  induction xs with
  | nil => simp [clipped]
  | cons b xs ih =>
    change min ((Nat.pair (encode b) (clipped k xs)).succ) k = _
    rw [ih,encode_list_cons]
    by_cases h : encode xs ≤ k
    · rw [min_eq_left h]
    rw [min_eq_right (by omega : k ≤ encode xs)]
    have := Nat.right_le_pair (encode b) k
    have := Nat.right_le_pair (encode b) (encode xs)
    omega

theorem eval_clipped (k : ℕ) (c : Code) (xs : List Bool) :
    evaln k c (clipped k xs) = evaln k c (encode xs) := by
  rw [clipped_eq]
  by_cases h : encode xs ≤ k
  · rw [min_eq_left h]
  have no (x : ℕ) (hx : k ≤ x) : evaln k c x = none :=
    Option.eq_none_iff_forall_not_mem.mpr fun _ e => (Nat.not_lt_of_ge hx) (evaln_bound e)
  rw [no _ (by omega),no _ (by omega)]

/-- Only use evaluations at depth parameter k and index e with
k+e+2 ≤ log₂ h. The test is false at h = 0. -/
def bounded (h : ℕ) (p : List Bool) : Bool :=
  (List.range (Nat.log 2 h + 1)).any fun k =>
    if k + index p + 2 ≤ Nat.log 2 h then
      decide ((evaln k (program p) (clipped k (data p))).getD k < k)
    else false

theorem bounded_iff (h : ℕ) (p : List Bool) :
    bounded h p = true ↔ byTime U h p := by
  have eq : byTime U h p ↔ ∃ t ≤ h, U p = some t :=
    exists_congr fun _ => and_comm
  rw [eq,by_clock,bounded,List.any_eq_true]
  simp only [List.mem_range,eval_clipped]
  by_cases h0 : h = 0
  · subst h
    simp [clock]
  constructor
  · rintro ⟨k,_,he⟩
    split at he
    next hk =>
      exact ⟨k,by have := Nat.log_le_self 2 h; omega,
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) h0).mp hk,he⟩
    · contradiction
  · rintro ⟨k,_,hb,hc⟩
    have he := (Nat.le_log_iff_pow_le (by decide : 1 < 2) h0).mpr hb
    exact ⟨k,by omega,by rw [if_pos he]; exact hc⟩

theorem executes (p : List Bool) (x : ℕ)
    (h : (program p).eval (encode (data p)) = Part.some x) :
    ∃ t, U p = some t ∧ x ≤ t := by
  obtain ⟨k,hk⟩ := evaln_complete.mp (Part.eq_some_iff.mp h)
  have ok : check p (k+x+1) = true :=
    (check_iff _ _).mpr ⟨x,by omega,evaln_mono (by omega) hk⟩
  obtain ⟨j,hj,_⟩ := Nat.rfind_min' (p := check p) ok
  have yes : check p j = true := (Part.mem_some_iff.mp (Nat.rfind_spec hj)).symm
  obtain ⟨y,hy,ey⟩ := (check_iff _ _).mp yes
  have eq : y = x := Part.mem_unique (evaln_sound ey) (Part.eq_some_iff.mp h)
  refine ⟨clock p j,(spec _ _).mpr ⟨j,hj,rfl⟩,?_⟩
  unfold clock
  exact le_trans (by omega) Nat.lt_two_pow_self.le

theorem halts (p : List Bool) :
    (∃ t, U p = some t) ↔ ((program p).eval (encode (data p))).Dom := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk,_⟩ := (spec _ _).mp ht
    obtain ⟨x,_,hx⟩ := (check_iff p k).mp (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
    exact Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩
  · intro h
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht,_⟩ := executes _ x (Part.eq_some_iff.mpr hx)
    exact ⟨t,ht⟩

theorem universal {A : Machine} (ha : Partrec fun p => Part.ofOption (A p)) :
    ∃ prefixBits, Executes U A prefixBits := by
  unfold Partrec at ha
  obtain ⟨c,hc⟩ := exists_code.mp ha
  refine ⟨tag c,?_⟩
  intro xs t ht
  apply executes
  rw [program_tag,data_tag,hc]
  simp [ht]

theorem deadline : ∃ prefixBits, Executes U Deadline.machine prefixBits :=
  universal Deadline.machine_partrec

theorem search : ∃ prefixBits, Executes U Search.run prefixBits :=
  universal Search.run_partrec

open Span.Presentation

variable {R : Rules U} (I : R.Implements)
include I

theorem eventually_larger {f : ℕ → ℕ} (hf : Computable f) :
    ∃ N, ∀ n ≥ N, f n < maxOrder n :=
  Rules.eventually_larger I deadline.choose_spec hf

theorem noncomputable_order : ¬ Computable maxOrder :=
  Rules.noncomputable_order I deadline.choose_spec

theorem halting_cutoff :
    ∃ budget : Code → ℕ, Computable budget ∧
      ∀ f : ℕ → ℕ, (∀ n, maxOrder n ≤ f n) → ∀ c : Code,
        (c.eval 0).Dom ↔ (evaln (f (budget c)) c 0).isSome :=
  Rules.halting_cutoff I deadline.choose_spec

theorem bit_bounds :
    ∃ d : ℕ, ∀ n ≥ 16,
      busy U (n * Nat.log 2 n) ≤ maxOrder (scale (@Fintype.card _ (R.finite 0)) * n) ∧
      maxOrder n ≤ busy U (d + 12 * n * Nat.log 2 n) :=
  ⟨search.choose.length,fun _ => Rules.bit_bounds I search.choose_spec⟩

end ShortGroups.Interpreter
