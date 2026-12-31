import ShortGroups.Invariance
import ShortGroups.StateCode

/-!
The binary blank-tape convention. State zero halts, the working states are
numbered from one, false is the blank symbol, and true as a direction means
right. Each transition writes, moves, and enters its target state. The final
transition counts. A zero-state table starts halted.

The decoder below reads exactly the literal format in `StateCode`. On other
strings its behaviour is immaterial. The reverse translation uses a separate
hypothesis about realizing a fixed driver on a binary blank tape.
-/

namespace ShortGroups.Beaver

open StateCode
variable {n : ℕ}

abbrev Raw := Bool × ℕ × Bool
abbrev Lookup := ℕ → Bool → Raw

/-- The state and two stacks. The right stack begins at the scanned cell.
Beyond either finite list the tape is all blank. -/
abbrev Config := ℕ × List Bool × List Bool

def lookup (t : Table n) : Lookup := fun i b =>
  if h : i < n then
    let e := t ⟨i,h⟩ b
    (e.1,e.2.1.val,e.2.2)
  else (false,0,false)

def start (n : ℕ) : Config := (if n = 0 then 0 else 1, [], [])

def move (e : Raw) (l r : List Bool) : Config :=
  (e.2.1, bif e.2.2 then (e.1 :: l, r.tail)
    else (l.tail, l.headI :: e.1 :: r.tail))

def step (f : Lookup) (s : Config) : Config :=
  if s.1 = 0 then s else move (f (s.1-1) s.2.2.headI) s.2.1 s.2.2

def stopped (n : ℕ) (f : Lookup) (k : ℕ) : Bool :=
  decide (((step f)^[k] (start n)).1 = 0)

def first (n : ℕ) (f : Lookup) : Part ℕ :=
  Nat.rfind fun k => Part.some (stopped n f k)

open Classical in
noncomputable def time (t : Table n) : Option ℕ := (first n (lookup t)).toOption

theorem time_iff (t : Table n) (k : ℕ) :
    time t = some k ↔ ((step (lookup t))^[k] (start n)).1 = 0 ∧
      ∀ j < k, ((step (lookup t))^[j] (start n)).1 ≠ 0 := by
  classical
  unfold time first
  rw [Part.toOption_eq_some_iff,Nat.mem_rfind]
  simp [stopped]

abbrev Tables (n : ℕ) := Σ m : Fin (n+1), Table m.val

/-- Longest finite run on the blank tape with at most n working states. -/
noncomputable def S (n : ℕ) : ℕ :=
  Finset.univ.sup (fun p : Tables n => (time p.2).getD 0)

theorem time_le {m k : ℕ} (t : Table m) (hm : m ≤ n) (e : time t = some k) :
    k ≤ S n := by
  let p : Tables n := ⟨⟨m,by omega⟩,t⟩
  unfold S
  exact le_trans (by simp [p,e]) (Finset.le_sup (Finset.mem_univ p))

/-- Enlarging the state budget retains every smaller transition table. -/
theorem S_mono : Monotone S := by
  intro m n h
  conv_lhs => unfold S
  refine Finset.sup_le ?_
  rintro ⟨i, t⟩ _
  change (time t).getD 0 ≤ S n
  cases ht : time t with
  | none => exact Nat.zero_le _
  | some k =>
    exact time_le t ((Nat.le_of_lt_succ i.isLt).trans h) ht

section Decoder

private def count (p : List Bool) := p.foldr (fun b i => bif b then i+1 else 0) 0

private def body (p : List Bool) := p.drop (2*(count p + 1))

/-- After the two unary headers the rows all have the same size, with two
fields per row. Integer division recovers the field width. -/
private def width (p : List Bool) := (body p).length / count p / 2

private def binary (p : List Bool) : ℕ := p.foldr Nat.bit 0

private def read (p : List Bool) : Raw :=
  (p.headI, binary p.tail.tail, p.tail.headI)

def decode (p : List Bool) : Lookup := fun i b =>
  if i < count p then
    read (((body p).drop (i * (width p + width p) + (bif b then width p else 0))).take
      (width p))
  else (false,0,false)

private theorem unary_count (n : ℕ) (xs : List Bool) : count (Coding.unary n ++ xs) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show Coding.unary (n+1) = true :: Coding.unary n by simp [Coding.unary,List.replicate_succ]]
    exact congrArg Nat.succ ih

private theorem count_bits (t : Table n) : count (bits ⟨n,t⟩) = n := unary_count _ _

private theorem body_bits (t : Table n) :
    body (bits ⟨n,t⟩) = (List.ofFn t).flatMap StateCode.row := by
  rw [body,count_bits]
  change List.drop _ (Coding.unary n ++ Coding.sequence _ _) = _
  rw [Coding.sequence,List.length_ofFn,← List.append_assoc]
  have e : 2*(n+1) = (Coding.unary n ++ Coding.unary n).length := by simp [Coding.unary]; omega
  rw [e,List.drop_left]

private theorem width_bits (t : Table n) (hn : 0 < n) :
    width (bits ⟨n,t⟩) = Nat.log 2 (n+1)+3 := by
  rw [width,body,count_bits,List.length_drop,StateCode.length]
  have e : n+1 + (n+1+n*(2*Nat.log 2 (n+1)+6)) - 2*(n+1) = n*(2*Nat.log 2 (n+1)+6) :=
    by omega
  rw [e,Nat.mul_div_cancel_left _ hn]
  omega

private theorem binary_test (m v : ℕ) (hv : v < 2^m) :
    binary (List.ofFn fun i : Fin m => v.testBit i.val) = v := by
  induction m generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    subst v; rfl
  | succ m ih =>
    rw [pow_succ] at hv
    rw [List.ofFn_succ]
    simp only [Fin.val_succ,Nat.testBit_succ]
    change Nat.bit (v.testBit 0) (binary _) = _
    rw [ih _ (by omega),Nat.testBit_zero,Nat.bit_val]
    by_cases h : v % 2 = 1 <;> simp [h] <;> omega

private theorem read_field (e : Entry n) :
    read (field e) = (e.1,e.2.1.val,e.2.2) := by
  unfold read field Coding.letter
  simp only [List.tail_cons,List.headI_cons]
  rw [binary_test _ _ (e.2.1.isLt.trans (Nat.lt_pow_succ_log_self (by decide) _))]

private theorem slice {A : Type} (f : A → List Bool) (w : ℕ)
    (len : ∀ a, (f a).length = w) (xs : List A) (i : ℕ) (h : i < xs.length) :
    ∃ ys, (xs.flatMap f).drop (i*w) = f xs[i] ++ ys := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => exact ⟨xs.flatMap f,by simp⟩
    | succ i =>
      obtain ⟨ys,e⟩ := ih i (by simp at h; exact h)
      refine ⟨ys,?_⟩
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,
        ← len a,List.drop_left,len,List.getElem_cons_succ,e]

theorem decode_bits (t : Table n) : decode (bits ⟨n,t⟩) = lookup t := by
  funext i b
  rw [decode,lookup,count_bits]
  by_cases h : i < n
  · rw [if_pos h,dif_pos h,body_bits,width_bits t (by omega)]
    let w := Nat.log 2 (n+1)+3
    have single (e : Entry n) : (field e).length = w := by simp [field,Coding.letter,w]
    have double (e : Bool → Entry n) : (StateCode.row e).length = w+w := by
      simp only [StateCode.row,List.length_append,single]
    obtain ⟨ys,e⟩ := slice StateCode.row (w+w) double (List.ofFn t) i (by simpa using h)
    rw [List.getElem_ofFn] at e
    rw [← List.drop_drop,e,StateCode.row,List.append_assoc]
    cases b
    · change read (List.take w (List.drop 0 _)) = _
      rw [List.drop_zero,← single (t ⟨i,h⟩ false),List.take_left,read_field]
    · change read (List.take w (List.drop w _)) = _
      rw [← single (t ⟨i,h⟩ false),List.drop_left,single,← single (t ⟨i,h⟩ true),
        List.take_left,read_field]
  · rw [if_neg h,dif_neg h]

end Decoder

section Effective

open Primrec

private theorem drop_pr : Primrec₂ fun (p : List Bool) (k : ℕ) => p.drop k := by
  refine (Primrec.nat_iterate Primrec.snd Primrec.fst
    (Primrec.list_tail.comp Primrec.snd).to₂).to₂.of_eq ?_
  intro p k
  change List.tail^[k] p = _
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,← List.drop_one,List.drop_drop]

private theorem take_pr : Primrec₂ fun (p : List Bool) (k : ℕ) => p.take k := by
  refine (list_reverse.comp (drop_pr.comp (list_reverse.comp fst)
    (nat_sub.comp (list_length.comp fst) snd))).to₂.of_eq ?_
  intro p k
  simp only [List.drop_reverse,List.reverse_reverse]
  by_cases h : k ≤ p.length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (by omega : p.length ≤ k),Nat.sub_zero,
      List.take_length,List.take_of_length_le (by omega)]

private theorem count_pr : Primrec count :=
  list_foldr (h := fun _ x => bif x.1 then x.2+1 else 0) Primrec.id (const 0)
    (Primrec.cond (fst.comp snd) (Primrec.succ.comp (snd.comp snd)) (const 0)).to₂

private theorem body_pr : Primrec body :=
  drop_pr.comp Primrec.id (nat_mul.comp (const 2) (Primrec.succ.comp count_pr))

private theorem width_pr : Primrec width :=
  nat_div.comp (nat_div.comp (list_length.comp body_pr) count_pr) (const 2)

private theorem binary_pr : Primrec binary := by
  have b : Primrec fun p : Bool × ℕ => Nat.bit p.1 p.2 :=
    (nat_add.comp (nat_mul.comp (const 2) snd) ((dom_bool Bool.toNat).comp fst)).of_eq
      fun _ => (Nat.bit_val _ _).symm
  exact list_foldr (h := fun _ p => Nat.bit p.1 p.2) Primrec.id (const 0) (b.comp snd).to₂

private theorem read_pr : Primrec read :=
  list_headI.pair ((binary_pr.comp (list_tail.comp list_tail)).pair (list_headI.comp list_tail))

theorem decode_pr : Primrec fun x : List Bool × ℕ × Bool => decode x.1 x.2.1 x.2.2 := by
  let X := List Bool × ℕ × Bool
  have w : Primrec fun x : X => width x.1 := width_pr.comp fst
  have offset : Primrec fun x : X => x.2.1 * (width x.1 + width x.1) +
      (bif x.2.2 then width x.1 else 0) :=
    nat_add.comp (nat_mul.comp (fst.comp snd) (nat_add.comp w w))
      (Primrec.cond (snd.comp snd) w (const 0))
  have load := read_pr.comp (take_pr.comp (drop_pr.comp (body_pr.comp fst) offset) w)
  refine (Primrec.cond (nat_lt.decide.comp (fst.comp snd) (count_pr.comp fst)) load
    (const (false,0,false))).of_eq ?_
  intro x
  by_cases h : x.2.1 < count x.1 <;> simp [h,decode]

private theorem start_pr : Primrec start := by
  refine ((Primrec.cond (Primrec.eq.decide.comp Primrec.id (const 0)) (const 0) (const 1)).pair
    (const (([] : List Bool),([] : List Bool)))).of_eq ?_
  intro n
  by_cases h : n = 0 <;> simp [h,start]

private theorem move_pr : Primrec fun x : Raw × List Bool × List Bool =>
    move x.1 x.2.1 x.2.2 := by
  exact (fst.comp (snd.comp fst)).pair (Primrec.cond (snd.comp (snd.comp fst))
    ((list_cons.comp (fst.comp fst) (fst.comp snd)).pair (list_tail.comp (snd.comp snd)))
    ((list_tail.comp (fst.comp snd)).pair
      (list_cons.comp (list_headI.comp (fst.comp snd))
        (list_cons.comp (fst.comp fst) (list_tail.comp (snd.comp snd))))))

theorem step_pr : Primrec₂ fun p s => step (decode p) s := by
  have h : Primrec fun x : List Bool × Config =>
      decode x.1 (x.2.1-1) x.2.2.2.headI :=
    decode_pr.comp (fst.pair ((nat_sub.comp (fst.comp snd) (const 1)).pair
      (list_headI.comp (snd.comp (snd.comp snd)))))
  have applyMove := move_pr.comp (h.pair (snd.comp snd))
  refine (Primrec.cond (Primrec.eq.decide.comp (fst.comp snd) (const 0)) snd applyMove).to₂.of_eq ?_
  intro p s
  by_cases hs : s.1 = 0 <;> simp [step,hs]

theorem stopped_pr : Primrec₂ fun p k => stopped (count p) (decode p) k := by
  have run : Primrec fun x : List Bool × ℕ => (step (decode x.1))^[x.2] (start (count x.1)) :=
    Primrec.nat_iterate snd (start_pr.comp (count_pr.comp fst))
      (step_pr.comp (fst.comp fst) snd).to₂
  exact (Primrec.eq.decide.comp (fst.comp run) (const 0)).to₂

open Classical in
noncomputable def literal : Machine := fun p => (first (count p) (decode p)).toOption

theorem literal_effective : Invariance.Effective literal := by
  classical
  have h : Partrec fun p => first (count p) (decode p) :=
    Partrec.rfind stopped_pr.to_comp.partrec₂
  refine h.of_eq fun p => ?_
  apply Part.ext
  intro t
  simp [literal]

theorem literal_bits (t : Table n) : literal (bits ⟨n,t⟩) = time t := by
  classical
  apply congrArg (fun x : Part ℕ => x.toOption)
  rw [count_bits,decode_bits]

end Effective

section Comparison

open Invariance

private theorem table_bound {m n : ℕ} (hm : m ≤ n) (hn : 2 ≤ n) (t : Table m) :
    (bits ⟨m,t⟩).length ≤ 14*n*Nat.log 2 n := by
  let z : Table n := fun _ _ => (false,0,false)
  apply le_trans _ (StateCode.length_bound hn z)
  rw [StateCode.length,StateCode.length]
  have log : Nat.log 2 (m+1) ≤ Nat.log 2 (n+1) := Nat.log_mono_right (by omega)
  have f : 2 * Nat.log 2 (m+1) + 6 ≤ 2 * Nat.log 2 (n+1) + 6 := by omega
  have := Nat.mul_le_mul hm f
  omega

/-- All tables at the state budget fit the given number of literal bits.
No compiler or interpreter hypotheses enter this inequality. -/
theorem state_literal (hn : 2 ≤ n) : S n ≤ busy literal (14*n*Nat.log 2 n) := by
  apply Finset.sup_le
  rintro ⟨m,t⟩ _
  let p := bits ⟨m.val,t⟩
  have len := table_bound (Nat.le_of_lt_succ m.isLt) hn t
  let q : Tape (14*n*Nat.log 2 n) := ⟨⟨p.length,Nat.lt_succ_of_le len⟩,p.get⟩
  have eq : input q = p := List.ofFn_get _
  unfold busy
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ q))
  change (time t).getD 0 ≤ (literal (input q)).getD 0
  rw [eq,literal_bits]

private theorem pad {d k n : ℕ} (hn : 2 ≤ n) :
    d + k*n*Nat.log 2 n ≤ (d+k)*n*Nat.log 2 n := by
  have le : d ≤ d*n*Nat.log 2 n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans
      (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) hn))
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_right le _

variable {V : Machine}

theorem state_to_bits (u : Universal V) :
    ∃ K : ℕ, 0 < K ∧ ∀ n ≥ 2, S n ≤ busy V (K*n*Nat.log 2 n) := by
  obtain ⟨tag,h⟩ := u literal literal_effective
  exact ⟨tag.length+14,by omega,fun _ hn => (state_literal hn).trans (h.bound (pad hn))⟩

theorem state_to_U :
    ∃ K : ℕ, 0 < K ∧ ∀ n ≥ 2, S n ≤ busy Interpreter.U (K*n*Nat.log 2 n) :=
  state_to_bits padded_universal

/-- The state lower bound on perfect groups uses only the word compiler.
In particular it does not use a binary blank-tape implementation of the printer. -/
theorem lower {R : Rules Interpreter.U} (I : R.Implements) :
    ∃ c : ℕ, 0 < c ∧ ∃ N, ∀ n ≥ N, S (n/c) ≤ perfectOrder n := by
  obtain ⟨K,hK,states⟩ := state_to_U
  obtain ⟨c,_,hc,_,N,hN⟩ := Interpreter.comparison I
  have pos := Nat.mul_pos hc hK
  refine ⟨c*K,pos,N + 2*(c*K),?_⟩
  intro n hn
  let m := n / (c*K)
  have hm : 2 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  apply (states m hm).trans
  apply le_trans _ (hN n (by omega)).1
  apply busy_mono
  apply (Nat.le_div_iff_mul_le hc).mpr
  have le : c*K*m ≤ n := Nat.mul_div_le _ _
  have small : m ≤ n := (Nat.le_mul_of_pos_left m pos).trans le
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul le (Nat.log_mono_right small))

/-- The binary execution hypothesis. For the canonical variable controller
one fixed driver obtains the successive chunks on a blank tape and runs V.
Its state cost is at most a fixed multiple of the controller size. Only a
lower bound on time for successful executions is needed. -/
def Driver (V : Machine) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ n w (parts : List (Printer.Node w)), parts.length ≤ n →
    ∃ (m : ℕ) (t : Table m), m ≤ D * Fintype.card (Printer.State n w) ∧
      ∀ p, Printer.collect (Printer.control (n := n) parts) (n+1) 0 = some p →
        ∀ s, V p = some s → ∃ k, time t = some k ∧ s ≤ k

theorem bits_to_states (h : Driver V) (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n ≥ 1, busy V (K*n*Nat.log 2 n) ≤ S (C*n) := by
  obtain ⟨D,hD,run⟩ := h
  refine ⟨D*(K+2),Nat.mul_pos hD (by omega),?_⟩
  intro n hn
  apply Finset.sup_le
  intro p _
  have len : (input p).length ≤ K*n*Nat.log 2 n := by
    rw [input,List.length_ofFn]; exact Nat.le_of_lt_succ p.1.isLt
  have count := (StateCode.print_long hn K _ len).1
  obtain ⟨parts,hp,eq⟩ := Printer.split _ len
  obtain ⟨m,t,cost,sound⟩ := run _ _ parts hp
  have collected : Printer.collect (Printer.control (n := K*n) parts) (K*n+1) 0 =
      some (input p) := by
    rw [Printer.collect_from parts hp 0 _ (by omega),List.drop_zero,eq]
  cases e : V (input p) with
  | none => exact Nat.zero_le _
  | some s =>
    obtain ⟨k,hk,le⟩ := sound _ collected _ e
    apply le.trans
    exact time_le t (by rw [Nat.mul_assoc]; exact cost.trans (Nat.mul_le_mul_left _ count)) hk

theorem upper (u : Universal V) (h : Driver V) :
    ∃ C : ℕ, 0 < C ∧ ∀ n ≥ 2, maxOrder n ≤ S (C*n) := by
  obtain ⟨d,hbits⟩ := Invariance.upper u
  obtain ⟨C,hC,hstate⟩ := bits_to_states h (d+12)
  exact ⟨C,hC,fun n hn =>
    (hbits n hn).trans ((busy_mono _ (pad hn)).trans (hstate n (by omega)))⟩

theorem comparison {R : Rules Interpreter.U} (I : R.Implements)
    (u : Universal V) (h : Driver V) :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ n ≥ N,
      S (n/c) ≤ perfectOrder n ∧ perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ S (C*n) := by
  obtain ⟨c,hc,N,lo⟩ := lower I
  obtain ⟨C,hC,hi⟩ := upper u h
  exact ⟨c,C,hc,hC,N+2,fun n hn => ⟨lo n (by omega),perfect_le_max n,hi n (by omega)⟩⟩

end Comparison
end ShortGroups.Beaver
