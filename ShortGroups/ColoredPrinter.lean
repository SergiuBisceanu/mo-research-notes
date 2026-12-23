import ShortGroups.Colored
import ShortGroups.Data
import ShortGroups.RankTwelve

/-!
Printing a colored table. Number the raw cells by their binary codes,
enumerate words of length at most two and evaluate one fixed arithmetic
formula for each admissible pair. Only the data registers vary.
-/

namespace ShortGroups.Colored

open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open OAI.SourceBurnside.FiniteTable.Codec OAI.SourceBurnside.SourceMachine
open OAI.SourceBurnside.Structured.Device
open Search.Raw Primrec

noncomputable section

def rawEquiv (h : ℕ) : Raw h ≃ Fin (2^(10000*h)) :=
  Equiv.ofBijective (fun w => ⟨natCode w,natCode_lt w⟩) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => natCode_injective (congrArg Fin.val h),by simp [Raw]⟩)

theorem binaryValue_pr : Primrec binaryValue := by
  have b : Primrec fun p : Bool × ℕ => Nat.bit p.1 p.2 :=
    (nat_add.comp (nat_mul.comp (const 2) snd) ((dom_bool Bool.toNat).comp fst)).of_eq
      fun _ => (Nat.bit_val _ _).symm
  refine (list_foldr (h := fun _ p => Nat.bit p.1 p.2) Primrec.id (const 0)
    (b.comp snd).to₂).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons c w ih =>
    change Nat.bit c _ = _
    erw [ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => rw [Nat.testBit_bit_zero,binaryValue_bit]; rfl
    | succ i => rw [Nat.testBit_bit_succ,binaryValue_bit,binaryValue_bit]; rfl

theorem bitLength_pr : Primrec (fun n : ℕ => if n = 0 then 1 else n.size) := by
  refine (Primrec.succ.comp log_pr).of_eq ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn]
  exact le_antisymm (Nat.lt_size.mpr (Nat.pow_log_le_self _ hn))
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _))

theorem formula_pr {X I : Type} [Primcodable X] [DecidableEq I] (v : X → I → ℕ)
    (hv : ∀ i, Primrec fun x => v x i) (f : Formula I) : Primrec fun x => f.eval (v x) := by
  induction f with
  | read i => exact hv i
  | constant n => exact const n
  | add _ _ h k => exact nat_add.comp h k
  | sub _ _ h k => exact nat_sub.comp h k
  | mul _ _ h k => exact nat_mul.comp h k
  | div _ _ h k => exact nat_div.comp h k
  | mod _ _ h k => exact nat_mod.comp h k
  | le _ _ h k => exact Primrec.ite (nat_le.comp h k) (const 1) (const 0)
  | powTwo _ h => exact pow_pr.comp h
  | bitLength _ h => exact bitLength_pr.comp h
  | branch _ _ _ h k l => exact Primrec.ite (Primrec.eq.comp h (const 0)) l k

abbrev Input := List Bool × ℕ
abbrev Query := Input × List ℕ × List ℕ

def registers (q : Query) : LocalBody.Registers → ℕ :=
  ![binaryValue q.1.1,q.1.1.length,q.1.2,q.2.1.length,if q.2.2 = [] then 1 else 0,
    q.2.1.headI,q.2.1.tail.headI,q.2.2.headI,q.2.2.tail.headI]

theorem registers_pr (i : LocalBody.Registers) : Primrec fun q => registers q i := by
  fin_cases i
  · exact binaryValue_pr.comp (fst.comp fst)
  · exact list_length.comp (fst.comp fst)
  · exact snd.comp fst
  · exact list_length.comp (fst.comp snd)
  · exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const [])) (const 1) (const 0)
  · exact list_headI.comp (fst.comp snd)
  · exact list_headI.comp (list_tail.comp (fst.comp snd))
  · exact list_headI.comp (snd.comp snd)
  · exact list_headI.comp (list_tail.comp (snd.comp snd))

def predicate (D : ℕ) : Formula LocalBody.Registers :=
  LocalBody.body β g D localCircuit.circuit localCircuit.output blankBits initialBits acceptBits
    bitEncoding

def emit (D : ℕ) (q : Query) : RankTwelve.Equations :=
  if q.2.1 = [] then []
  else if (predicate D).eval (registers q) = 0 then []
  else if q.2.2 = [] then [[q.2.1]]
  else if q.2.1.length = q.2.2.length then [[q.2.1,q.2.2]] else []

theorem emit_pr (D : ℕ) : Primrec (emit D) := by
  have u : Primrec fun q : Query => q.2.1 := fst.comp snd
  have v : Primrec fun q : Query => q.2.2 := snd.comp snd
  exact Primrec.ite (Primrec.eq.comp u (const [])) (const [])
    (Primrec.ite (Primrec.eq.comp (formula_pr registers registers_pr (predicate D)) (const 0))
      (const []) (Primrec.ite (Primrec.eq.comp v (const []))
        (cons (cons u (const [])) (const []))
        (Primrec.ite (Primrec.eq.comp (list_length.comp u) (list_length.comp v))
          (cons (cons u (cons v (const []))) (const [])) (const []))))

def words (h : ℕ) := lists (List.range (2^(10000*h))) 2

theorem words_pr : Primrec words :=
  lists_pr.comp (list_range.comp (pow_pr.comp (nat_mul.comp (const 10000) Primrec.id))) (const 2)

def equations (D : ℕ) (p : Input) : RankTwelve.Equations :=
  (words p.2).flatMap fun u => (words p.2).flatMap fun v => emit D (p,u,v)

theorem equations_pr (D : ℕ) : Primrec (equations D) :=
  list_flatMap (words_pr.comp snd) <|
    list_flatMap (words_pr.comp (snd.comp fst)) <|
      (emit_pr D).comp ((fst.comp fst).pair ((snd.comp fst).pair snd))

variable {h D : ℕ}

theorem mem_words {w : List ℕ} : w ∈ words h ↔
    ∃ u : List (Raw h), u.length ≤ 2 ∧ w = u.map natCode := by
  rw [words,mem_lists]
  constructor
  · rintro ⟨len,hw⟩
    have H : ∃ u : List (Raw h), w = u.map natCode := by
      clear len
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons i w ih =>
        obtain ⟨u,hu⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
        let c : Fin (2^(10000*h)) := ⟨i,List.mem_range.mp (hw i (List.mem_cons_self ..))⟩
        let r := (rawEquiv h).symm c
        have hr : natCode r = i := congrArg Fin.val ((rawEquiv h).apply_symm_apply c)
        exact ⟨r::u, by rw [List.map_cons,hr,hu]⟩
    obtain ⟨u,rfl⟩ := H
    exact ⟨u,by simpa using len,rfl⟩
  rintro ⟨u,hu,rfl⟩
  refine ⟨by simpa,?_⟩
  intro i hi
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
  exact List.mem_range.mpr (natCode_lt v)

variable (hh : 4 ≤ h) (a : List Bool) (fit : RawFit.Fits β g D h a.length)
    (hd : 0 < 10000*(D*h))

include hh

theorem zero_iff {u : List (Raw h)} (lo : 1 ≤ u.length) (hi : u.length ≤ 2) :
    (predicate D).eval (registers ((a,h),u.map natCode,[])) ≠ 0 ↔
      (table hh (sourceSchedule a fit hd) (10000*(D*h))).zero u := by
  change _ ↔ Codec.zero _ _ _ _ ∨ False ∧ _
  rw [false_and,or_false, ← (show entry _ _ _ true u [] = true ↔ Codec.zero _ _ _ u from
    (entry_zero _ (sourceSchedule a fit hd) (10000*(D*h)) u []).trans (and_iff_right rfl))]
  rcases u with _|⟨w,_|⟨x,_|⟨_,_⟩⟩⟩
  · simp at lo
  · exact local_zero_one hh a fit hd _ w rfl rfl rfl rfl rfl rfl
  · exact local_zero_two hh a fit hd _ w x rfl rfl rfl rfl rfl
  simp at hi

theorem replacement_iff {u v : List (Raw h)} (lo : 1 ≤ u.length) (hi : u.length ≤ 2)
    (len : u.length = v.length) :
    (predicate D).eval (registers ((a,h),u.map natCode,v.map natCode)) ≠ 0 ↔
      (table hh (sourceSchedule a fit hd) (10000*(D*h))).replace u v := by
  change _ ↔ Codec.replacement _ _ _ _ _
  rw [← entry_replacement]
  rcases u with _|⟨w,_|⟨x,_|⟨_,_⟩⟩⟩
  · simp at lo
  · rcases v with _|⟨y,_|⟨_,_⟩⟩
    · simp at len
    · exact local_rep_one hh a fit hd _ w y rfl rfl rfl rfl rfl rfl rfl
    simp at len
  · rcases v with _|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩
    · simp at len
    · simp at len
    · exact local_rep_two hh a fit hd _ w x y z rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp at len
  simp at hi

theorem mem_emit (u v : List (Raw h)) (hi : u.length ≤ 2) (p : RankTwelve.Polynomial) :
    let T := table hh (sourceSchedule a fit hd) (10000*(D*h))
    p ∈ emit D ((a,h),u.map natCode,v.map natCode) ↔
      (T.replace u v ∧ p = [u.map natCode,v.map natCode]) ∨
      (T.zero u ∧ v = [] ∧ p = [u.map natCode]) := by
  let T := table hh (sourceSchedule a fit hd) (10000*(D*h))
  by_cases hu : u = []
  · have nr : ¬T.replace u v := fun e => by have h := (T.size e).1; simp [hu] at h
    have nz : ¬T.zero u := fun e => by have h := (T.zero_size e).1; simp [hu] at h
    simp only [emit,hu,List.map_nil,if_true,List.not_mem_nil,false_iff]
    subst u
    exact fun h => h.elim (fun h => nr h.1) (fun h => nz h.1)
  have hlo : 1 ≤ u.length := List.length_pos_iff.mpr hu
  have hn : u.map natCode ≠ [] := by simpa
  by_cases hv : v = []
  · subst v
    have nr : ¬T.replace u [] := fun e => by have h := (T.size e).2.2; simp [hu] at h
    have he := zero_iff hh a fit hd hlo hi
    simp only [emit,if_neg hn,List.map_nil,if_true,true_and]
    split
    · rename_i h
      exact iff_of_false (List.not_mem_nil) (fun h' =>
        h'.elim (fun h' => nr h'.1) (fun h' => he.mpr h'.1 h))
    rename_i h
    rw [List.mem_singleton]
    exact ⟨fun e => Or.inr ⟨he.mp h,e⟩,fun e => e.elim (fun e => (nr e.1).elim) And.right⟩
  have hv' : v.map natCode ≠ [] := by simpa
  simp only [emit,if_neg hn,if_neg hv',List.length_map,hv,false_and,and_false,or_false]
  by_cases len : u.length = v.length
  · have he := replacement_iff hh a fit hd hlo hi len
    rw [if_pos len]
    split
    · rename_i h
      exact iff_of_false List.not_mem_nil (fun e => he.mpr e.1 h)
    rename_i h
    rw [List.mem_singleton]
    exact ⟨fun e => ⟨he.mp h,e⟩, And.right⟩
  rw [if_neg len,ite_self]
  exact iff_of_false List.not_mem_nil (fun e => len (T.size e.1).2.2)

theorem describes (p : RankTwelve.Polynomial) :
    let T := table hh (sourceSchedule a fit hd) (10000*(D*h))
    let e := rawEquiv h
    p ∈ equations D (a,h) ↔
      (∃ u v, T.replace u v ∧ p = [u.map (fun x => (e x).val),v.map (fun x => (e x).val)]) ∨
      (∃ u, T.zero u ∧ p = [u.map (fun x => (e x).val)]) := by
  let T := table hh (sourceSchedule a fit hd) (10000*(D*h))
  constructor
  · intro hp
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := mem_words.mp hs
    obtain ⟨v,_,rfl⟩ := mem_words.mp ht
    rcases (mem_emit hh a fit hd u v hu p).mp h with hr | hz
    · exact Or.inl ⟨u,v,hr⟩
    exact Or.inr ⟨u,hz.1,hz.2.2⟩
  rintro (⟨u,v,e,eq⟩|⟨u,e,eq⟩)
  · obtain ⟨_,hu,len⟩ := T.size e
    have hv : v.length ≤ 2 := len ▸ hu
    exact List.mem_flatMap.mpr ⟨_,mem_words.mpr ⟨u,hu,rfl⟩,List.mem_flatMap.mpr
      ⟨_,mem_words.mpr ⟨v,hv,rfl⟩,(mem_emit hh a fit hd u v hu p).mpr (Or.inl ⟨e,eq⟩)⟩⟩
  have hu := (T.zero_size e).2
  exact List.mem_flatMap.mpr ⟨_,mem_words.mpr ⟨u,hu,rfl⟩,List.mem_flatMap.mpr
    ⟨_,mem_words.mpr ⟨[],by simp,rfl⟩,(mem_emit hh a fit hd u [] hu p).mpr (Or.inr ⟨e,rfl,eq⟩)⟩⟩

end
end ShortGroups.Colored
