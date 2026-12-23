import ShortGroups.RankTwelve
import ShortGroups.SchreierKernels

/-!
Numerical generator names in order of appearance. Duplicated monomials
get a single name. The two tables sent to the rewriting program are the
ordinary signed relator list and, for each name, a root and a bit. The
bit is 1 precisely for the empty monomial.
-/

namespace ShortGroups.RankTwelve
open Paper Search.Raw
noncomputable section

local instance : DecidableEq Pair := Classical.decEq _
local instance : BEq Name := instBEqOfDecidableEq
scoped instance : Primcodable Pair := Primcodable.ofEquiv _ (Fintype.equivFin Pair)

variable {d n : ℕ} {s : Equations}

def alphabet (d : ℕ) (s : Equations) := (names d s).dedup

theorem mem_alphabet {a : Name} : a ∈ alphabet d s ↔ a ∈ names d s := List.mem_dedup

theorem alphabet_pos (d : ℕ) (s : Equations) : 0 < (alphabet d s).length := by
  have h : (⟨0,1,by decide⟩,[]) ∈ alphabet d s :=
    mem_alphabet.mpr (short_named (mem_short.mpr (by simp)))
  exact List.length_pos_of_mem h

def index (d : ℕ) (s : Equations) (a : Name) : Fin (alphabet d s).length :=
  if h : a ∈ alphabet d s then ⟨(alphabet d s).idxOf a,List.idxOf_lt_length_iff.mpr h⟩
  else ⟨0,alphabet_pos d s⟩

theorem index_val {a : Name} (ha : a ∈ names d s) :
    (index d s a).val = (alphabet d s).idxOf a := by
  rw [index,dif_pos (mem_alphabet.mpr ha)]

theorem get_index {a : Name} (ha : a ∈ names d s) :
    (alphabet d s).get (index d s a) = a := by
  rw [index,dif_pos (mem_alphabet.mpr ha)]
  exact List.idxOf_get _

theorem index_get (i : Fin (alphabet d s).length) :
    index d s ((alphabet d s).get i) = i := by
  apply Fin.ext
  rw [index_val (mem_alphabet.mp (List.get_mem _ _))]
  exact List.get_idxOf (List.nodup_dedup _) i

def numbered (d : ℕ) (s : Equations) : AdianRabin.Table (alphabet d s).length :=
  (rows d s).map (rename (index d s))

def dataRows (d : ℕ) (s : Equations) : List Search.Raw.Word :=
  (rows d s).map fun w => w.map fun z => ((alphabet d s).idxOf z.1,z.2)

def out (d : ℕ) (s : Equations) : Data :=
  let t := dataRows d s
  ((alphabet d s).length + t.length + t.flatten.length,(alphabet d s).length,t)

def params (d : ℕ) (s : Equations) : List (Pair × Bool) :=
  (alphabet d s).map fun a => (a.1,decide (a.2.length = 0))

def presentation (d : ℕ) (s : Equations) := AdianRabin.pack (numbered d s)

theorem numbered_len : (numbered d s).flatten.length = (rows d s).flatten.length := by
  simp [numbered,List.length_flatten,Function.comp_def]

theorem dataRows_len : (dataRows d s).flatten.length = (rows d s).flatten.length := by
  simp [dataRows,List.length_flatten,Function.comp_def]

theorem out_eq (hs : Well d s) : out d s = view (presentation d s) := by
  rw [presentation,AdianRabin.view_pack,AdianRabin.bound,out]
  rw [numbered_len,dataRows_len]
  simp only [dataRows,numbered,List.length_map,List.map_map]
  congr 2
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,rename,List.map_map]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply,strip,index_val (named_rows hs r hr z hz)]

theorem cost_eq (hs : Well d s) : cost (presentation d s) = (rows d s).flatten.length := by
  rw [← charge_view,← out_eq hs]
  exact dataRows_len

def readNames (d : ℕ) (s : Equations) (i : Fin (alphabet d s).length) :=
  symbols d s ((alphabet d s).get i)

theorem numbered_valid (hs : Well d s) (r) (hr : r ∈ numbered d s) :
    FreeGroup.lift (readNames d s) (FreeGroup.mk r) = 1 := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  rw [FreeGroup.lift_mk]
  change value (readNames d s) (rename (index d s) w) = _
  rw [renamed,← valid d s w hw]
  unfold value
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply,readNames,get_index (named_rows hs w hw a ha)]

def realize (hs : Well d s) : AdianRabin.GroupOf (numbered d s) →* GroupOf d s :=
  AdianRabin.lift (readNames d s) (numbered_valid hs)

theorem realize_gen (hs : Well d s) (i : Fin (alphabet d s).length) :
    realize hs (AdianRabin.gen (numbered d s) i) = readNames d s i :=
  AdianRabin.lift_gen _ _ _

theorem realize_bijective (hs : Well d s) : Function.Bijective (realize hs) := by
  let t := numbered d s
  let x := AdianRabin.gen t
  have e (w) (hw : w ∈ rows d s) : value (x ∘ index d s) w = 1 := by
    rw [← renamed]
    have h := (AdianRabin.read_gen t (rename (index d s) w)).trans
      (AdianRabin.eval_mem t (List.mem_map_of_mem hw))
    rw [FreeGroup.lift_mk] at h
    exact h
  obtain ⟨f,hf⟩ := lift (x ∘ index d s) e hs
  have l : f.comp (realize hs) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    change f (realize hs (AdianRabin.gen t i)) = AdianRabin.gen t i
    rw [realize_gen,readNames,hf _ (mem_alphabet.mp (List.get_mem _ _)),
      Function.comp_apply,index_get]
  have r : (realize hs).comp f = MonoidHom.id _ := by
    apply unique
    intro a ha
    rw [MonoidHom.comp_apply,hf a ha,Function.comp_apply]
    change realize hs (AdianRabin.gen t _) = _
    rw [realize_gen,readNames,get_index ha]
    rfl
  have hl : Function.LeftInverse f (realize hs) := DFunLike.congr_fun l
  have hr : Function.RightInverse f (realize hs) := DFunLike.congr_fun r
  exact ⟨hl.injective,hr.surjective⟩

theorem pack_gen (t : AdianRabin.Table n) :
    ∃ e : groupOf (AdianRabin.pack t) ≃* AdianRabin.GroupOf t, ∀ i : Fin n,
      e (WordProblem.value (AdianRabin.pack t) [(i,true)]) = AdianRabin.gen t i := by
  obtain ⟨e,he⟩ := AdianRabin.as_rows (AdianRabin.pack t)
  have aux (u : AdianRabin.Table n) (hu : u = t)
      (a : groupOf (AdianRabin.pack t) ≃* AdianRabin.GroupOf u)
      (ha : ∀ i : Fin n, a (WordProblem.value (AdianRabin.pack t) [(i,true)]) =
        AdianRabin.gen u i) :
      ∃ b : groupOf (AdianRabin.pack t) ≃* AdianRabin.GroupOf t, ∀ i : Fin n,
        b (WordProblem.value (AdianRabin.pack t) [(i,true)]) = AdianRabin.gen t i := by
    subst u
    exact ⟨a,ha⟩
  exact aux _ (AdianRabin.rows_pack t) e (fun i => he [(i,true)])

theorem presentation_iso (hs : Well d s) :
    ∃ e : groupOf (presentation d s) ≃* GroupOf d s, ∀ i : Fin (alphabet d s).length,
      e (WordProblem.value (presentation d s) [(i,true)]) = readNames d s i := by
  obtain ⟨e,he⟩ := pack_gen (numbered d s)
  refine ⟨e.trans (MulEquiv.ofBijective _ (realize_bijective hs)),?_⟩
  intro i
  exact (congrArg (realize hs) (he i)).trans (realize_gen hs i)

section Primitive
open Primrec

theorem short_pr : Primrec short := lists_pr.comp list_range (const 2)

theorem tails_pr : Primrec (List.tails (α := ℕ)) := by
  let h (_ : List ℕ) (z : ℕ × List ℕ × List (List ℕ)) := (z.1::z.2.1)::z.2.2
  have hh : Primrec₂ h :=
    cons (cons (fst.comp snd) (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))
  refine (list_rec (h := h) .id (const [[]]) hh).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.tails_cons,← ih]; rfl

theorem suffixes_pr : Primrec suffixes :=
  list_flatMap (g := fun _ => List.tails) list_flatten (tails_pr.comp snd)

theorem support_pr : Primrec₂ support :=
  list_append.comp (short_pr.comp fst) (suffixes_pr.comp snd)

private theorem flat_const {α β γ : Type} [Primcodable α] [Primcodable γ]
    (l : List β) (g : β → α → List γ) (h : ∀ b, Primrec (g b)) :
    Primrec (fun a => l.flatMap (fun b => g b a)) := by
  induction l with
  | nil => exact const []
  | cons b l ih => exact list_append.comp (h b) ih

theorem names_pr : Primrec₂ names := by
  let g (p : Pair) (z : ℕ × Equations) := (support z.1 z.2).map (p,·)
  apply flat_const points g
  intro p
  exact list_map support_pr ((const p).pair snd)

theorem alphabet_pr : Primrec₂ alphabet := dedup_pr.comp names_pr

theorem params_pr : Primrec₂ params :=
  list_map alphabet_pr ((fst.comp snd).pair
    (Primrec.eq.comp (list_length.comp (snd.comp snd)) (const 0)).decide)

theorem square_pr (p : Pair) : Primrec (square p) := by
  let a := (const (α := List ℕ) p).pair Primrec.id
  exact cons (a.pair (const true)) (cons (a.pair (const true)) (const []))

theorem comm_pr : Primrec₂ comm :=
  cons (fst.pair (const true)) (cons (snd.pair (const true))
    (cons (fst.pair (const false)) (cons (snd.pair (const false)) (const []))))

theorem product_pr : Primrec (fun z : Name × Name × Name => product z.1 z.2.1 z.2.2) :=
  cons (fst.pair (const true)) (cons ((fst.comp snd).pair (const true))
    (cons (fst.pair (const false)) (cons ((fst.comp snd).pair (const false))
      (cons ((snd.comp snd).pair (const false)) (const [])))))

theorem comparePair_pr (p q : Pair) : Primrec₂ (comparePair p q) := by
  by_cases a : p.col ≠ q.row ∧ p.row ≠ q.col
  · exact (comm_pr.comp ((const p).pair fst) ((const q).pair snd)).to₂.of_eq
      (fun u v => by rw [comparePair,if_pos a])
  by_cases b : p.col = q.row ∧ p.row ≠ q.col
  · let r : Pair := ⟨p.row,q.col,b.2⟩
    let h (z : List ℕ × List ℕ) :=
      product (p,z.1) (q,z.2) (r,z.1 ++ z.2)
    have hh : Primrec h := product_pr.comp (((const p).pair fst).pair
      (((const q).pair snd).pair ((const r).pair list_append)))
    have e : Primrec (fun z : List ℕ × List ℕ =>
        if z.1.length + z.2.length ≤ 2 then h z else []) :=
      Primrec.ite (nat_le.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd))
        (const 2)) hh (const [])
    refine e.to₂.of_eq ?_
    intro u v
    rw [comparePair,if_neg a]
    by_cases c : u.length + v.length ≤ 2
    · rw [dif_pos ⟨b.1,b.2,c⟩,if_pos c]
    · rw [dif_neg (fun x => c x.2.2),if_neg c]
  · exact (const ([] : Row)).to₂.of_eq (fun u v => by
      rw [comparePair,if_neg a,dif_neg (fun h => b ⟨h.1,h.2.1⟩)])

theorem pairs_pr (p q : Pair) : Primrec (fun d => pairs d p q) :=
  list_flatMap short_pr (list_map (short_pr.comp fst)
    ((comparePair_pr p q).comp (snd.comp fst) snd))

theorem link_pr (p : Pair) : Primrec (link p) := by
  let g (_ : List ℕ) (z : ℕ × List ℕ) :=
    product (first p,[z.1]) (rest p,z.2) (p,z.1::z.2)
  have hg : Primrec₂ g := product_pr.comp
    (((const (first p)).pair (cons (fst.comp snd) (const []))).pair
      (((const (rest p)).pair (snd.comp snd)).pair ((const p).pair (cons (fst.comp snd) (snd.comp snd)))))
  refine (list_casesOn (h := g) .id (const []) hg).of_eq ?_
  intro w
  cases w <;> rfl

theorem impose_pr (p : Pair) : Primrec (impose p) :=
  list_map .id (((const p).pair snd).pair (const true))

theorem block_pr (p : Pair) : Primrec (fun z : ℕ × Equations => block z.1 z.2 p) := by
  have a : Primrec (fun d : ℕ => points.flatMap (pairs d p)) :=
    flat_const points (fun q d => pairs d p q) (pairs_pr p)
  exact list_append.comp (list_append.comp (list_append.comp
    (list_map (short_pr.comp fst) ((square_pr p).comp snd)) (a.comp fst))
      (list_map (suffixes_pr.comp snd) ((link_pr p).comp snd)))
        (list_map snd ((impose_pr p).comp snd))

private theorem repeat_pr (l : List Pair) (f : ℕ → Equations → Pair → Table)
    (h : ∀ p, Primrec (fun z : ℕ × Equations => f z.1 z.2 p)) :
    Primrec₂ (fun d s => l.flatMap (f d s)) :=
  flat_const l (fun p (z : ℕ × Equations) => f z.1 z.2 p) h

theorem rows_pr : Primrec₂ rows := repeat_pr points block block_pr

theorem dataRows_pr : Primrec₂ dataRows := by
  let g (z : ℕ × Equations) (a : Name × Bool) :=
    ((alphabet z.1 z.2).idxOf a.1,a.2)
  have hg : Primrec₂ g :=
    (list_idxOf.comp (fst.comp snd) (alphabet_pr.comp (fst.comp fst) (snd.comp fst))).pair
      (snd.comp snd)
  exact list_map (g := fun z => List.map (g z)) rows_pr
    (list_map snd (hg.comp (fst.comp fst) snd))

theorem out_pr : Primrec₂ out := by
  have a : Primrec (fun z : ℕ × Equations => (alphabet z.1 z.2).length) :=
    list_length.comp alphabet_pr
  have r : Primrec (fun z : ℕ × Equations => dataRows z.1 z.2) := dataRows_pr
  exact (nat_add.comp (nat_add.comp a (list_length.comp r))
    (list_length.comp (list_flatten.comp r))).pair (a.pair r)

end Primitive
end
end ShortGroups.RankTwelve
