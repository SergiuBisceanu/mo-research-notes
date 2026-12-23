import ShortGroups.Data

/-!
The uniform bounded search on lists. We use reduced free words as
canonical representatives and keep repeated entries in enumeration
lists until we count the distinct words in a proposed cover.
-/
namespace ShortGroups.Search.Raw

open Primrec

def red (x : Word) : Word := FreeGroup.reduce x
def back (x : Word) : Word := red (FreeGroup.invRev x)
def mul (x y : Word) : Word := red (x ++ y)
def conjugate (x y : Word) : Word := mul (mul x y) (back x)

def pairs (op : Word → Word → Word) (u v : List Word) :=
  u.flatMap fun x => v.map (op x)

def generators (d : ℕ) : List Word := (signs d).map fun z => [z]

def words (d : ℕ) : ℕ → List Word :=
  Nat.rec (motive := fun _ => List Word) ([] :: generators d)
    fun _ w => w ++ pairs mul w w

def facts (x : Data) : ℕ → List Word :=
  Nat.rec (motive := fun _ => List Word) ([] :: x.2.2.map red) fun s f =>
    f ++ (pairs mul f f ++ (f.map back ++ pairs conjugate (words x.2.1 s) f))

def Closed (w g f : List Word) (s : ℕ) : Prop :=
  w.dedup.length ≤ s ∧ ∀ x ∈ w, ∀ a ∈ g, ∃ y ∈ w, mul (mul x a) (back y) ∈ f

def Pass (x : Data) (s : ℕ) : Prop :=
  ∃ t < s+1, Closed (words x.2.1 t) (generators x.2.1) (facts x s) s

def Good (xs : List Bool) (s : ℕ) : Prop :=
  ∃ x ∈ data s, code x = xs ∧ Pass x s

section Lists

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem exists_pr {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecRel p) : PrimrecPred (fun a => ∃ b ∈ l a, p a b) :=
  hp.swap.exists_mem_list.comp hl .id

theorem forall_pr {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecRel p) : PrimrecPred (fun a => ∀ b ∈ l a, p a b) :=
  hp.swap.forall_mem_list.comp hl .id

theorem mem_pr : PrimrecRel (fun (x : α) (l : List α) => x ∈ l) :=
  PrimrecRel.of_eq (r := fun x l => ∃ a ∈ l, a = x)
    (Primrec.eq (α := α)).exists_mem_list.swap (by simp)

theorem dedup_pr [DecidableEq α] : Primrec (@List.dedup α _) := by
  let f (z : α × List α × List α) := if z.1 ∈ z.2.1 then z.2.2 else z.1 :: z.2.2
  have hf : Primrec f := Primrec.ite (mem_pr.comp fst (fst.comp snd)) (snd.comp snd)
    (cons fst (snd.comp snd))
  refine (list_rec (h := fun (_ : List α) z => f z) .id (const [])
    (hf.comp snd)).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.dedup_cons,← ih]; rfl

end Lists

theorem red_pr : Primrec red := by
  let f (z : Letter × Word × Word) : Word :=
    List.casesOn z.2.2 [z.1] fun a t =>
      if z.1.1 = a.1 ∧ z.1.2 = !a.2 then t else z.1 :: a :: t
  have hf : Primrec f := by
    refine list_casesOn (h := fun (z : Letter × Word × Word) (a : Letter × Word) =>
      if z.1.1 = a.1.1 ∧ z.1.2 = !a.1.2 then a.2 else z.1 :: a.1 :: a.2)
      (snd.comp snd) (cons fst (const [])) ?_
    exact Primrec.ite ((Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))).and
      (Primrec.eq.comp (snd.comp (fst.comp fst)) (Primrec.not.comp (snd.comp (fst.comp snd)))))
      (snd.comp snd) (cons (fst.comp fst) (cons (fst.comp snd) (snd.comp snd)))
  exact list_rec (h := fun (_ : Word) z => f z) .id (const []) (hf.comp snd)

theorem back_pr : Primrec back :=
  red_pr.comp (list_reverse.comp (list_map .id
    ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd)))))

theorem mul_pr : Primrec₂ mul := red_pr.comp (list_append.comp fst snd)

theorem conjugate_pr : Primrec₂ conjugate :=
  mul_pr.comp (mul_pr.comp fst snd) (back_pr.comp fst)

theorem pairs_pr {f : Word → Word → Word} (hf : Primrec₂ f) : Primrec₂ (pairs f) :=
  list_flatMap fst (list_map (snd.comp fst) (hf.comp (snd.comp fst) snd))

theorem generators_pr : Primrec generators :=
  list_map signs_pr (cons snd (const []))

theorem words_pr : Primrec₂ words :=
  nat_rec (g := fun (_ : ℕ) (z : ℕ × List Word) => z.2 ++ pairs mul z.2 z.2)
    (cons (const []) generators_pr) (list_append.comp (snd.comp snd)
      ((pairs_pr mul_pr).comp (snd.comp snd) (snd.comp snd)))

theorem facts_pr : Primrec₂ facts := by
  let step (x : Data) (z : ℕ × List Word) :=
    z.2 ++ (pairs mul z.2 z.2 ++ (z.2.map back ++ pairs conjugate (words x.2.1 z.1) z.2))
  have hs : Primrec₂ step :=
    list_append.comp (snd.comp snd) (list_append.comp
      ((pairs_pr mul_pr).comp (snd.comp snd) (snd.comp snd))
      (list_append.comp (list_map (snd.comp snd) (back_pr.comp snd))
        ((pairs_pr conjugate_pr).comp
          (words_pr.comp (fst.comp (snd.comp fst)) (fst.comp snd)) (snd.comp snd))))
  exact nat_rec (g := step) (cons (const []) (list_map (snd.comp snd) (red_pr.comp snd))) hs

theorem closed_pr : PrimrecPred (fun v : List Word × List Word × List Word × ℕ =>
    Closed v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  apply PrimrecPred.and (nat_le.comp (list_length.comp (dedup_pr.comp fst))
    (snd.comp (snd.comp snd)))
  apply forall_pr fst
  apply forall_pr (fst.comp (snd.comp fst))
  apply exists_pr (fst.comp (fst.comp fst))
  exact mem_pr.comp (mul_pr.comp (mul_pr.comp (snd.comp (fst.comp fst)) (snd.comp fst))
    (back_pr.comp snd)) (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))

theorem pass_pr : PrimrecRel Pass := by
  let p (z : Data × ℕ) (t : ℕ) :=
    Closed (words z.1.2.1 t) (generators z.1.2.1) (facts z.1 z.2) z.2
  have hp : PrimrecRel p :=
    closed_pr.comp ((words_pr.comp (fst.comp (snd.comp (fst.comp fst))) snd).pair
      ((generators_pr.comp (fst.comp (snd.comp (fst.comp fst)))).pair
        ((facts_pr.comp (fst.comp fst) (snd.comp fst)).pair (snd.comp fst))))
  have h := exists_pr (list_range.comp (nat_add.comp snd (const 1))) hp
  exact h.of_eq fun z => by simp only [List.mem_range,Pass,p]

theorem good_pr : PrimrecRel Good := by
  exact exists_pr (p := fun (z : List Bool × ℕ) x => code x = z.1 ∧ Pass x z.2)
    (data_pr.comp snd) ((Primrec.eq.comp (code_pr.comp snd) (fst.comp fst)).and
      (pass_pr.comp snd (snd.comp fst)))

end ShortGroups.Search.Raw
