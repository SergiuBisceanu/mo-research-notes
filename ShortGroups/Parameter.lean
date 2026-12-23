import ShortGroups.Data
import ShortGroups.Vendor.Machines.ProgramAssembly

/-!
Quotation with a free parameter. The outer header delimits the complete
argument v, the inner header delimits the fixed text t. The unused suffix
of v is exactly the parameter, already in the right order on its stack.
-/

namespace ShortGroups.Parameter

open OAI.SourceBurnside OAI.SourceBurnside.Structured
open OAI.SourceBurnside.Structured.Binary
open InitialFormula Search.Raw Primrec

noncomputable section

def arg (t p : List Bool) := enc t.length ++ t ++ p.reverse

def code (t p : List Bool) := WrappedInput.specialize t (arg t p)

theorem arg_length (t p : List Bool) : (arg t p).length ≤ 3*(t.length+p.length+1) := by
  simp only [arg,List.length_append,List.length_reverse,enc_length]
  have := binSize_le_self t.length
  omega

theorem code_length (t p : List Bool) :
    (WrappedInput.specialize t (arg t p)).length ≤ 20*(t.length+p.length+1) := by
  simp only [WrappedInput.specialize,List.length_cons,List.length_append,enc_length]
  have := binSize_le_self t.length
  have := binSize_le_self (arg t p).length
  have := arg_length t p
  omega

theorem binSize_pr : Primrec binSize := by
  refine (Primrec.succ.comp log_pr).of_eq ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,binSize]
  rw [binSize,if_neg hn]
  exact le_antisymm (Nat.lt_size.mpr (Nat.pow_log_le_self _ hn))
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) _))

theorem bin_pr : Primrec bin := by
  refine (list_map (g := fun (n i : ℕ) => n.testBit (binSize n - 1 - i))
    (list_range.comp binSize_pr)
    (bit_pr.comp fst (nat_sub.comp (nat_sub.comp (binSize_pr.comp fst) (const 1)) snd)).to₂).of_eq ?_
  intro n
  apply List.ext_getElem
  · simp [bin]
  intro i hi hj
  simp [bin]

theorem enc_pr : Primrec enc := by
  have rep : Primrec fun n => List.replicate n true := by
    refine (nat_rec₁ ([] : List Bool) (f := fun _ l => true :: l)
      (cons (const true) snd)).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,← ih]
  exact list_append.comp (rep.comp binSize_pr) (cons (const false) bin_pr)

theorem code_pr (t : List Bool) : Primrec fun p => WrappedInput.specialize t (arg t p) := by
  have H : Primrec (arg t) := list_append.comp (const (enc t.length ++ t)) list_reverse
  exact cons (const true) (list_append.comp (list_append.comp (const (enc t.length ++ t))
    (enc_pr.comp (list_length.comp H))) H)

abbrev K := Fin 7 ⊕ Fin 7
def src : K := .inl 0
def request : K := src
def input : K := .inr 0
def text : K := .inl 6
def spare : K := .inr 6

open TwoInputQuote in
def parse : Program (Fin 7) := .seq readHeader (.seq reverseBin (.seq makeUnary takeCode))

def first : Program (Fin 7) := .seq parse TwoInputQuote.qstage

def move : Program K := appendMap id (.inl 2) (.inr 0) (.inl 4) (.inl 5)

def lastSlots (i : Fin 7) : K := if i = 6 then text else .inr i

def quote : Program K :=
  .seq (first.relabel Sum.inl) (.seq move (.seq (parse.relabel Sum.inr)
    (.seq (TwoInputQuote.qstage.relabel lastSlots) (.push text true))))

open TwoInputQuote in
theorem parse_run (v r : List Bool) :
    ∃ n ≤ 50*(v.length+1)^2, Run parse (store (enc v.length ++ v ++ r) [] [] 0 []) n
      (store r (bin v.length) v 0 []) := by
  obtain ⟨k,hk,h₃⟩ := makeUnary_run v.length (v ++ r)
  have h₁ := readHeader_run v.length (v ++ r)
  have h₂ := reverseBin_run (bin v.length) (v ++ r)
  rw [bin_length] at h₂
  have h₄ := takeCode_run v r (bin v.length)
  have H := Run.seq _ _ _ _ _ _ _ h₁ (Run.seq _ _ _ _ _ _ _ h₂
    (Run.seq _ _ _ _ _ _ _ h₃ h₄))
  rw [← List.append_assoc] at H
  refine ⟨_,?_,H⟩
  have hb := binSize_le_self v.length
  nlinarith [Nat.mul_le_mul_left v.length hb]

open TwoInputQuote in
theorem first_run (v r : List Bool) :
    ∃ n ≤ 90*(v.length+1)^2, Run first (store (enc v.length ++ v ++ r) [] [] 0 []) n
      (store r (bin v.length) v 0 (enc v.length ++ v).reverse) := by
  obtain ⟨n,hn,H⟩ := parse_run v r
  have h := qstage_run v (bin v.length) [] r
  rw [List.nil_append, ← WrappedInput.enc_header,bin_length] at h
  refine ⟨_,?_,Run.seq _ _ _ _ _ _ _ H h⟩
  nlinarith [binSize_le_self v.length]

open TwoInputQuote in
theorem quote_run (t p r : List Bool) :
    ∃ n ≤ 2000*(t.length+p.length+1)^2, ∃ s : Store K,
      Run quote (Function.update (fun _ => []) src
        (enc (arg t p).length ++ arg t p ++ r).reverse) n s ∧
      s text = (WrappedInput.specialize t (arg t p)).reverse ∧ s input = p ∧
      s request = r.reverse ∧ s spare = [] := by
  let v := arg t p
  let out := (enc v.length ++ v).reverse
  let l := store r (bin v.length) v 0 out
  let a := store v [] [] 0 []
  let b := store p.reverse (bin t.length) t 0 []
  obtain ⟨m,hm,H⟩ := first_run v r
  have h₁ := H.extend_left (fun _ : Fin 7 => [])
  have hstart : Sum.elim (store (enc v.length ++ v ++ r) [] [] 0 []) (fun _ : Fin 7 => []) =
      Function.update (fun _ => []) src (enc v.length ++ v ++ r).reverse := by
    funext j
    rcases j with i|i
    · fin_cases i <;> simp [src,store]
    rfl
  rw [hstart] at h₁
  have h₂ : Run move (Sum.elim l (fun _ => [])) (7*v.length+3) (Sum.elim l a) := by
    have H := appendReverse_run (.inl 2 : K) (.inr 0) (.inl 4) (.inl 5)
      (by decide) (by decide) (by decide) (by decide) (Sum.elim l (fun _ => [])) rfl rfl
    convert H using 1
    funext j
    rcases j with i|i
    · rfl
    fin_cases i <;> simp [l,a,store]
  obtain ⟨k,hk,Hk⟩ := parse_run t p.reverse
  have h₃ : Run (parse.relabel Sum.inr) (Sum.elim l a) k (Sum.elim l b) := by
    refine Hk.relabel_to _ Sum.inr_injective _ _ (fun _ => rfl) (fun _ => rfl) ?_
    rintro (i|i) h
    · rfl
    exact (h i rfl).elim
  have hs := qstage_run t (bin t.length) out p.reverse
  rw [← WrappedInput.enc_header,bin_length] at hs
  obtain ⟨s,h₄,agree,outside⟩ := hs.relabel lastSlots (by decide) (Sum.elim l b) (by
    intro i; fin_cases i <;> rfl)
  let final := Function.update s text (s text ++ [true])
  refine ⟨_,?_,final,Run.seq _ _ _ _ _ _ _ h₁ (Run.seq _ _ _ _ _ _ _ h₂
    (Run.seq _ _ _ _ _ _ _ h₃ (Run.seq _ _ _ _ _ _ _ h₄ (Run.push s text true)))),?_,?_,?_,?_⟩
  · have hL : v.length+1 ≤ 4*(t.length+p.length+1) := by have := arg_length t p; dsimp [v]; omega
    have hT : t.length+1 ≤ t.length+p.length+1 := by omega
    have hV := Nat.pow_le_pow_left hL 2
    have hU := Nat.pow_le_pow_left hT 2
    nlinarith [binSize_le_self t.length]
  · have he : s text = out ++ (enc t.length ++ t).reverse := agree 6
    rw [show final text = _ from Function.update_self _ _ _,he]
    simp only [WrappedInput.specialize,out,v,List.reverse_cons,List.reverse_append,List.append_assoc]
  · have he : s input = p.reverse.reverse := agree 0
    rw [show final input = s input from Function.update_of_ne (by decide) _ _,he,
      List.reverse_reverse]
  · have he := outside request (by decide)
    exact (Function.update_of_ne (show request ≠ text by decide) _ s).trans he
  · have he := outside spare (by decide)
    exact (Function.update_of_ne (show spare ≠ text by decide) _ s).trans he

end
end ShortGroups.Parameter
