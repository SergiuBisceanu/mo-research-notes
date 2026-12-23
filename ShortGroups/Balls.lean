import ShortGroups.TwoGroups

/-!
For a finite presentation we search in parallel for free-group proofs
and actions on finite sets. Residual finiteness makes this a uniform
solution to the word problem. We then count an entire Cayley ball
using only bounded lists and one search for a sufficient stage.

The final reduction takes the family of presentations from Theorem B
as a hypothesis. The word problem and ball algorithms apply independently
to all finite presentations of residually finite groups.
-/

namespace ShortGroups.Balls
open Search Search.Raw

variable {n d : ℕ}

abbrev relations (p : SyntaxAt n) :=
  Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))

def Valid (d : ℕ) (w : Word) : Prop := ∀ a ∈ w, a.1 < d

def read (d : ℕ) (w : Word) : F d :=
  w.foldr (fun a z => if h : a.1 < d then Order.signed ⟨a.1,h⟩ a.2 * z else z) 1

def proj (p : SyntaxAt n) : F p.1.val →* groupOf p := PresentedGroup.mk (relations p)

def value (p : SyntaxAt n) (w : Word) : groupOf p :=
  PresentedGroup.mk (relations p) (read p.1.val w)

theorem read_cons (a : Fin d) (b : Bool) (w : Word) :
    read d ((a.val,b)::w) = Order.signed a b * read d w := by
  simp only [read,List.foldr_cons,dif_pos a.isLt]

theorem read_strip (l : List (Fin d × Bool)) :
    read d (l.map strip) = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons ab l ih =>
    obtain ⟨a,b⟩ := ab
    rw [List.map_cons,strip,read_cons,ih]
    cases b <;> rfl

theorem emb_read {w : Word} (h : Valid d w) : emb (read d w) = red w := by
  have he : ∃ l : List (Fin d × Bool), l.map strip = w := by
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons a w ih =>
      obtain ⟨l,rfl⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      exact ⟨(⟨a.1,h a List.mem_cons_self⟩,a.2)::l,rfl⟩
  obtain ⟨l,rfl⟩ := he
  rw [read_strip,emb,FreeGroup.map.mk,FreeGroup.toWord_mk]
  rfl

/-- A proof that the two words agree by stage s. -/
def Proved (x : Data) (u v : Word) (s : ℕ) : Prop :=
  mul (red u) (back (red v)) ∈ facts x s

instance (x : Data) (u v : Word) (s : ℕ) : Decidable (Proved x u v s) := by
  unfold Proved
  infer_instance

variable {p : SyntaxAt n} {u v : Word}

theorem proved_iff (hu : Valid p.1.val u) (hv : Valid p.1.val v) :
    (∃ s, Proved (view p) u v s) ↔ value p u = value p v := by
  simp only [Proved, ← emb_read hu, ← emb_read hv, emb_back, emb_mul, (facts_model p _).mem]
  have h (x : F p.1.val) : (∃ s, x ∈ Search.facts (relators p) s) ↔
      Order.Derives (↑(relators p)) x :=
    ⟨fun ⟨_,hs⟩ => Search.sound _ hs,Search.complete _⟩
  have he : (↑(relators p) : Set (F p.1.val)) = relations p := by simp [relators,relations]
  rw [h, Order.derives_iff, he, map_mul, map_inv, mul_inv_eq_one]
  rfl

/-- A finite quotient separates every pair of distinct elements. -/
def RF (G : Type) [Group G] : Prop :=
  ∀ x y : G, x ≠ y →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q), f x ≠ f y

theorem RF.of_finite (G : Type) [Group G] [Finite G] : RF G :=
  fun _ _ h => ⟨G, inferInstance, inferInstance, MonoidHom.id _, h⟩

theorem RF.of_separating {G : Type} [Group G]
    (h : ∀ x : G, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q), f x ≠ 1) :
    RF G := by
  intro x y he
  obtain ⟨Q,g,fin,f,ne⟩ := h (x * y⁻¹) (mt mul_inv_eq_one.mp he)
  rw [map_mul,map_inv] at ne
  exact ⟨Q,g,fin,f,mt mul_inv_eq_one.mpr ne⟩

theorem RF.action {G : Type} [Group G] (h : RF G) {x y : G} (hne : x ≠ y) :
    ∃ (k : ℕ) (f : G →* Equiv.Perm (Fin k)) (i : Fin k), f x i ≠ f y i := by
  obtain ⟨Q,g,fin,f,e⟩ := h x y hne
  obtain ⟨k,⟨a⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨k,a.permCongrHom.toMonoidHom.comp ((MulAction.toPermHom Q Q).comp f),a 1,?_⟩
  change a (f x * a.symm (a 1)) ≠ a (f y * a.symm (a 1))
  simpa using e

/-- Number of points and the two tables for each generator.
We check the claimed inverses rather than computing them. -/
abbrev Action := ℕ × List (List ℕ × List ℕ)

def step (t : Action) (a : Letter) (i : ℕ) : ℕ :=
  let pair := t.2.getD a.1 ([],[])
  (bif a.2 then pair.1 else pair.2).getD i 0

def walk (t : Action) (w : Word) (i : ℕ) := w.foldr (step t) i

def Legal (d : ℕ) (t : Action) : Prop :=
  ∀ a ∈ signs d, ∀ i ∈ List.range t.1,
    step t a i < t.1 ∧ step t (a.1,!a.2) (step t a i) = i

def Model (x : Data) (t : Action) : Prop :=
  Legal x.2.1 t ∧ ∀ w ∈ x.2.2, ∀ i ∈ List.range t.1, walk t w i = i

variable {t : Action}

theorem Legal.atPoint (h : Legal d t) (a : Fin d) (b : Bool) (i : Fin t.1) :
    step t (a.val,b) i.val < t.1 ∧ step t (a.val,!b) (step t (a.val,b) i.val) = i.val :=
  h _ (mem_signs.mpr a.isLt) _ (List.mem_range.mpr i.isLt)

def perm (h : Legal d t) (a : Fin d) : Equiv.Perm (Fin t.1) where
  toFun i := ⟨_, (h.atPoint a true i).1⟩
  invFun i := ⟨_, (h.atPoint a false i).1⟩
  left_inv i := Fin.ext (h.atPoint a true i).2
  right_inv i := Fin.ext (h.atPoint a false i).2

theorem walk_perm (h : Legal d t) (hu : Valid d u) (i : Fin t.1) :
    walk t u i.val = (FreeGroup.lift (perm h) (read d u) i).val := by
  induction u with
  | nil => simp [read,walk]
  | cons a u ih =>
    let j : Fin d := ⟨a.1,hu a List.mem_cons_self⟩
    change step t (j.val,a.2) (walk t u i.val) =
      (FreeGroup.lift (perm h) (read d ((j.val,a.2)::u)) i).val
    rw [read_cons,map_mul,Equiv.Perm.mul_apply,ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))]
    cases a.2 <;> simp only [Order.signed, Bool.false_eq_true, if_false, if_true,
      map_inv, FreeGroup.lift_apply_of] <;> rfl

private theorem valid_strip (l : List (Fin d × Bool)) :
    Valid d (l.map strip) := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact a.1.isLt

theorem Model.exists_rep (h : Model (view p) t) :
    ∃ f : groupOf p →* Equiv.Perm (Fin t.1),
      ∀ w, Valid p.1.val w → ∀ i : Fin t.1, walk t w i.val = (f (value p w) i).val := by
  have hh : Legal p.1.val t := h.1
  have rel : ∀ r ∈ relations p, FreeGroup.lift (perm hh) r = 1 := by
    rintro r ⟨j,rfl⟩
    let l := List.ofFn (p.2.2.2 j)
    have hm : l.map strip ∈ (view p).2.2 :=
      List.mem_map.mpr ⟨l,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
    ext i
    have e := h.2 _ hm _ (List.mem_range.mpr i.isLt)
    rw [walk_perm hh (valid_strip l) i, read_strip] at e
    exact e
  let f := PresentedGroup.toGroup rel
  refine ⟨f,fun w hw i => ?_⟩
  have e := FreeGroup.lift_unique (f := perm hh) (f.comp (PresentedGroup.mk (relations p)))
    (fun _ => PresentedGroup.toGroup.of rel) (x := read p.1.val w)
  rw [walk_perm hh hw, ← e]
  rfl

variable {k : ℕ}

def asTable (f : Fin d → Equiv.Perm (Fin k)) : Action :=
  (k,List.ofFn fun a => (List.ofFn fun i => (f a i).val,
    List.ofFn fun i => ((f a)⁻¹ i).val))

theorem step_table (f : Fin d → Equiv.Perm (Fin k)) (a : Fin d) (b : Bool) (i : Fin k) :
    step (asTable f) (a.val,b) i.val = ((bif b then f a else (f a)⁻¹) i).val := by
  cases b <;> simp [step,asTable,List.getD_eq_getElem?_getD]

theorem legal_table (f : Fin d → Equiv.Perm (Fin k)) : Legal d (asTable f) := by
  rintro ⟨a,b⟩ ha i hi
  let u : Fin d := ⟨a,mem_signs.mp ha⟩
  let j : Fin k := ⟨i,List.mem_range.mp hi⟩
  change step (asTable f) (u.val,b) j.val < k ∧
    step (asTable f) (u.val,!b) (step (asTable f) (u.val,b) j.val) = j.val
  rw [step_table,step_table]
  exact ⟨Fin.isLt _,by cases b <;> simp⟩

theorem perm_table (f : Fin d → Equiv.Perm (Fin k)) :
    perm (legal_table f) = f := by
  funext a
  apply Equiv.ext
  intro i
  exact Fin.ext (step_table f a true i)

def toTable (f : groupOf p →* Equiv.Perm (Fin k)) :=
  asTable (fun a : Fin p.1.val => f (PresentedGroup.of a))

theorem walk_table (f : groupOf p →* Equiv.Perm (Fin k)) (hu : Valid p.1.val u) (i : Fin k) :
    walk (toTable f) u i.val = (f (value p u) i).val := by
  let g := fun a : Fin p.1.val => f (PresentedGroup.of a)
  have e := FreeGroup.lift_unique (f := g) (f.comp (PresentedGroup.mk (relations p)))
    (fun _ => rfl) (x := read p.1.val u)
  rw [toTable,walk_perm (legal_table g) hu i,perm_table]
  exact congrArg (fun z : Equiv.Perm (Fin k) => (z i).val) e.symm

theorem model_table (f : groupOf p →* Equiv.Perm (Fin k)) : Model (view p) (toTable f) := by
  refine ⟨legal_table _,?_⟩
  intro w hw i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  have e : value p ((List.ofFn (p.2.2.2 j)).map strip) = 1 := by
    rw [value,read_strip]
    exact PresentedGroup.one_of_mem ⟨j,rfl⟩
  rw [walk_table f (valid_strip _) (⟨i,List.mem_range.mp hi⟩ : Fin k),e,map_one]
  rfl

def Distinguishes (x : Data) (u v : Word) (t : Action) : Prop :=
  Model x t ∧ ∃ i ∈ List.range t.1, walk t u i ≠ walk t v i

instance (x : Data) (u v : Word) (t : Action) : Decidable (Distinguishes x u v t) := by
  unfold Distinguishes Model Legal
  infer_instance

theorem different (hu : Valid p.1.val u) (hv : Valid p.1.val v)
    (h : Distinguishes (view p) u v t) : value p u ≠ value p v := by
  obtain ⟨hm,i,hi,ne⟩ := h
  obtain ⟨f,hf⟩ := hm.exists_rep
  let j : Fin t.1 := ⟨i,List.mem_range.mp hi⟩
  intro e
  exact ne ((hf u hu j).trans (by rw [e]; exact (hf v hv j).symm))

theorem separates (hu : Valid p.1.val u) (hv : Valid p.1.val v)
    (hr : RF (groupOf p)) (hne : value p u ≠ value p v) :
    ∃ t, Distinguishes (view p) u v t := by
  obtain ⟨k,f,i,ne⟩ := hr.action hne
  refine ⟨toTable f,model_table f,i.val,List.mem_range.mpr i.isLt,?_⟩
  rw [walk_table f hu,walk_table f hv]
  exact fun e => ne (Fin.ext e)

/-- Run both searches up to s. The second list uses natural codes
for all finite permutation tables, filtering out invalid actions. -/
abbrev Query := Data × Word × Word

def EqualAt (q : Query) (s : ℕ) := Proved q.1 q.2.1 q.2.2 s

def Done (q : Query) (s : ℕ) : Prop :=
  EqualAt q s ∨ ∃ k ∈ List.range s, Distinguishes q.1 q.2.1 q.2.2 (Denumerable.ofNat Action k)

instance (q : Query) (s : ℕ) : Decidable (EqualAt q s) := by
  unfold EqualAt
  infer_instance

instance (q : Query) (s : ℕ) : Decidable (Done q s) := by
  unfold Done
  infer_instance

theorem done_mono {q : Query} {s l : ℕ} (h : Done q s) (le : s ≤ l) : Done q l := by
  rcases h with h | ⟨i,hi,e⟩
  · left
    unfold EqualAt Proved at *
    induction le with
    | refl => exact h
    | step _ ih => exact List.mem_append_left _ ih
  · exact .inr ⟨i,List.mem_range.mpr ((List.mem_range.mp hi).trans_le le),e⟩

theorem eventually_done (hu : Valid p.1.val u) (hv : Valid p.1.val v) (hr : RF (groupOf p)) :
    ∃ s, Done (view p,u,v) s := by
  by_cases e : value p u = value p v
  · obtain ⟨s,h⟩ := (proved_iff hu hv).mpr e
    exact ⟨s,.inl h⟩
  obtain ⟨t,h⟩ := separates hu hv hr e
  exact ⟨Encodable.encode t + 1,.inr ⟨Encodable.encode t, List.mem_range.mpr (by omega),
    by rwa [Denumerable.ofNat_encode]⟩⟩

theorem answer {s : ℕ} (hu : Valid p.1.val u) (hv : Valid p.1.val v)
    (h : Done (view p,u,v) s) :
    EqualAt (view p,u,v) s ↔ value p u = value p v := by
  refine ⟨fun e => (proved_iff hu hv).mp ⟨s,e⟩,fun e => ?_⟩
  rcases h with h | ⟨_,_,a⟩
  · exact h
  · exact (different hu hv a e).elim

section Effective
open Primrec

theorem step_pr : Primrec (fun z : Action × Letter × ℕ => step z.1 z.2.1 z.2.2) := by
  have ht : Primrec (fun z : Action × Letter × ℕ => z.1.2.getD z.2.1.1 ([],[])) :=
    (list_getD ([],[])).comp (snd.comp fst) (fst.comp (fst.comp snd))
  exact (list_getD 0).comp (Primrec.cond (snd.comp (fst.comp snd))
    (fst.comp ht) (snd.comp ht)) (snd.comp snd)

theorem walk_pr : Primrec (fun z : Action × Word × ℕ => walk z.1 z.2.1 z.2.2) := by
  exact list_foldr (h := fun (q : Action × Word × ℕ) x => step q.1 x.1 x.2)
    (fst.comp snd) (snd.comp snd) (step_pr.comp ((fst.comp fst).pair snd))

private theorem compose_step {X : Type} [Primcodable X] {t : X → Action} {a : X → Letter}
    {i : X → ℕ} (ht : Primrec t) (ha : Primrec a) (hi : Primrec i) :
    Primrec (fun x => step (t x) (a x) (i x)) :=
  step_pr.comp (ht.pair (ha.pair hi))

private theorem compose_walk {X : Type} [Primcodable X] {t : X → Action} {w : X → Word}
    {i : X → ℕ} (ht : Primrec t) (hw : Primrec w) (hi : Primrec i) :
    Primrec (fun x => walk (t x) (w x) (i x)) :=
  walk_pr.comp (ht.pair (hw.pair hi))

theorem legal_pr : PrimrecRel Legal := by
  let X := ((ℕ × Action) × Letter) × ℕ
  have ht : Primrec (fun z : X => z.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun z : X => z.1.2) := snd.comp fst
  have hs : Primrec (fun z : X => step z.1.1.2 z.1.2 z.2) :=
    compose_step ht ha snd
  apply forall_pr (signs_pr.comp fst)
  apply forall_pr (list_range.comp (fst.comp (snd.comp fst)))
  exact (nat_lt.comp hs (fst.comp ht)).and <| Primrec.eq.comp (compose_step ht
      ((fst.comp ha).pair (Primrec.not.comp (snd.comp ha))) hs) snd

theorem model_pr : PrimrecRel Model := by
  apply PrimrecPred.and (legal_pr.comp (fst.comp (snd.comp fst)) snd)
  apply forall_pr (snd.comp (snd.comp fst))
  apply forall_pr (list_range.comp (fst.comp (snd.comp fst)))
  exact Primrec.eq.comp (compose_walk (snd.comp (fst.comp fst)) (snd.comp fst) snd) snd

theorem distinguishes_pr : PrimrecRel (fun q : Query => Distinguishes q.1 q.2.1 q.2.2) :=
  (model_pr.comp (fst.comp fst) snd).and <|
    exists_pr (list_range.comp (fst.comp snd)) <|
      (Primrec.eq.comp (compose_walk (snd.comp fst) (fst.comp (snd.comp (fst.comp fst))) snd)
        (compose_walk (snd.comp fst) (snd.comp (snd.comp (fst.comp fst))) snd)).not

theorem equal_pr : PrimrecRel EqualAt :=
  mem_pr.comp (mul_pr.comp (red_pr.comp (fst.comp (snd.comp fst)))
    (back_pr.comp (red_pr.comp (snd.comp (snd.comp fst))))) (facts_pr.comp (fst.comp fst) snd)

theorem done_pr : PrimrecRel Done :=
  (equal_pr.comp fst snd).or <| exists_pr (list_range.comp snd) <|
    distinguishes_pr.comp (fst.comp fst) ((Primrec.ofNat Action).comp snd)

end Effective

/-- The list of literal words of length at most r, including the empty word. -/
def candidates (d r : ℕ) := lists (signs d) r

theorem mem_candidates {r : ℕ} : u ∈ candidates d r ↔ u.length ≤ r ∧ Valid d u := by
  simp only [candidates, mem_lists, mem_signs, Valid]

open Classical in
noncomputable def ball (p : SyntaxAt n) (r : ℕ) : Finset (groupOf p) :=
  ((candidates p.1.val r).map (value p)).toFinset

theorem mem_ball {r : ℕ} {g : groupOf p} :
    g ∈ ball p r ↔ ∃ w ∈ candidates p.1.val r, value p w = g := by
  classical
  rw [ball,List.mem_toFinset,List.mem_map]

theorem identity_mem (p : SyntaxAt n) (r : ℕ) : 1 ∈ ball p r := by
  refine mem_ball.mpr ⟨[],mem_candidates.mpr ⟨Nat.zero_le _, by simp [Valid]⟩,?_⟩
  exact map_one (PresentedGroup.mk (relations p))

theorem ball_mono (p : SyntaxAt n) : Monotone (ball p) := by
  intro r s le g hg
  obtain ⟨w,hw,rfl⟩ := mem_ball.mp hg
  obtain ⟨hl,ha⟩ := mem_candidates.mp hw
  exact mem_ball.mpr ⟨w,mem_candidates.mpr ⟨hl.trans le,ha⟩,rfl⟩

theorem extend {r : ℕ} {g : groupOf p} (hg : g ∈ ball p r) (a : Fin p.1.val) (b : Bool) :
    proj p (Order.signed a b) * g ∈ ball p (r+1) := by
  obtain ⟨w,hw,rfl⟩ := mem_ball.mp hg
  obtain ⟨hl,ha⟩ := mem_candidates.mp hw
  refine mem_ball.mpr ⟨(a.val,b)::w,mem_candidates.mpr ⟨Nat.succ_le_succ hl,?_⟩,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact a.isLt
    · exact ha x hx
  · rw [value,read_cons,map_mul]; rfl

/-- A ball which stops growing contains the value of every word. -/
theorem stable {r : ℕ} (h : ball p (r+1) = ball p r) (g : groupOf p) :
    g ∈ ball p r := by
  have closed (x : F p.1.val) (y : groupOf p) (hy : y ∈ ball p r) : proj p x * y ∈ ball p r := by
    induction x using FreeGroup.induction_on generalizing y with
    | C1 => simpa only [map_one,one_mul] using hy
    | of a => exact h ▸ extend hy a true
    | inv_of a _ => exact h ▸ extend hy a false
    | mul x z hx hz =>
      rw [map_mul,mul_assoc]
      exact hx _ (hz _ hy)
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective (relations p) g
  simpa only [mul_one] using closed x 1 (identity_mem p r)

theorem ball_large {r : ℕ} {g : groupOf p} (h : g ∉ ball p r) :
    r+1 ≤ (ball p r).card := by
  induction r with
  | zero => exact Finset.card_pos.mpr ⟨_,identity_mem p 0⟩
  | succ r ih =>
    have sub := ball_mono p (Nat.le_succ r)
    have lt : ball p r ⊂ ball p (r+1) :=
      ⟨sub,fun e => h (sub (stable (Finset.Subset.antisymm e sub) g))⟩
    exact Nat.succ_le_succ (ih (fun h' => h (sub h'))) |>.trans (Finset.card_lt_card lt)

/-- At the proposed upper bound b, one ball suffices. If its size is
at most b, its size is already the exact group order. -/
theorem size_witness {b : ℕ} (h : (ball p b).card ≤ b) :
    Finite (groupOf p) ∧ Nat.card (groupOf p) = (ball p b).card := by
  have full : ∀ g : groupOf p, g ∈ ball p b := by
    intro g
    by_contra hg
    exact Nat.not_succ_le_self b ((ball_large hg).trans h)
  let e : ↥(ball p b) ≃ groupOf p :=
    ⟨Subtype.val, fun g => ⟨g,full g⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨Finite.of_surjective _ e.surjective, by
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]⟩

theorem size_iff (p : SyntaxAt n) (b : ℕ) :
    (ball p b).card ≤ b ↔ Finite (groupOf p) ∧ Nat.card (groupOf p) ≤ b := by
  constructor
  · intro h
    obtain ⟨fin,e⟩ := size_witness h
    exact ⟨fin,e.symm ▸ h⟩
  · rintro ⟨fin,h⟩
    letI := Fintype.ofFinite (groupOf p)
    rw [Nat.card_eq_fintype_card] at h
    exact (ball p b).card_le_univ.trans h

theorem finite_iff_of_bound (p : SyntaxAt n) (b : ℕ)
    (bound : Finite (groupOf p) → Nat.card (groupOf p) ≤ b) :
    Finite (groupOf p) ↔ (ball p b).card ≤ b :=
  (iff_self_and.mpr bound).trans (size_iff p b).symm

abbrev Request := Data × ℕ
def entries (q : Request) := candidates q.1.2.1 q.2

def Ready (q : Request) (s : ℕ) :=
  ∀ x ∈ entries q, ∀ y ∈ entries q, Done (q.1,x,y) s

instance (q : Request) (s : ℕ) : Decidable (Ready q s) := by
  unfold Ready
  infer_instance

/-- At a sufficient stage each row is the characteristic function
of an equality class on the finite list of candidate words. -/
def row (q : Request) (s : ℕ) (u : Word) : List Bool :=
  (entries q).map fun v => decide (EqualAt (q.1,u,v) s)

def count (q : Request) (s : ℕ) := ((entries q).map (row q s)).dedup.length

variable {b s : ℕ}

theorem eventually_ready (p : SyntaxAt n) (hr : RF (groupOf p)) (b : ℕ) :
    ∃ s, Ready (view p,b) s := by
  let L := (candidates p.1.val b).toFinset
  have exists_s (x : ↥L × ↥L) : ∃ s, Done (view p,x.1.val,x.2.val) s :=
    eventually_done (mem_candidates.mp (List.mem_toFinset.mp x.1.property)).2
      (mem_candidates.mp (List.mem_toFinset.mp x.2.property)).2 hr
  choose t ht using exists_s
  refine ⟨Finset.univ.sup t,fun x hx y hy => ?_⟩
  let a : ↥L × ↥L := (⟨x,List.mem_toFinset.mpr hx⟩,⟨y,List.mem_toFinset.mpr hy⟩)
  exact done_mono (ht a) (Finset.le_sup (Finset.mem_univ _))

theorem row_iff (hs : Ready (view p,b) s)
    (hu : u ∈ candidates p.1.val b) (hv : v ∈ candidates p.1.val b) :
    row (view p,b) s u = row (view p,b) s v ↔ value p u = value p v := by
  rw [row,row,List.map_inj_left]
  have e (x y : Word) (hx : x ∈ candidates p.1.val b) (hy : y ∈ candidates p.1.val b) :
      decide (EqualAt (view p,x,y) s) = true ↔ value p x = value p y := by
    rw [decide_eq_true_eq]
    exact answer (mem_candidates.mp hx).2 (mem_candidates.mp hy).2 (hs x hx y hy)
  constructor
  · intro h
    exact (e u v hu hv).mp ((h v hv).trans ((e v v hv hv).mpr rfl))
  · intro h w hw
    apply Bool.eq_iff_iff.mpr
    rw [e u w hu hw,e v w hv hw,h]

private theorem class_count {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (l : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ g a = g b) :
    (l.map f).dedup.length = (l.map g).toFinset.card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : f a ∈ l.map f ↔ g a ∈ (l.map g).toFinset := by
      simp only [List.mem_toFinset,List.mem_map]
      exact exists_congr fun x => and_congr_right fun hx =>
        h _ (List.mem_cons_of_mem _ hx) _ List.mem_cons_self
    have card := ih fun x hx y hy =>
      h _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy)
    rw [List.map_cons,List.map_cons,List.dedup_cons,List.toFinset_cons]
    split
    next t => rw [card,Finset.insert_eq_of_mem (e.mp t)]
    next t => rw [List.length_cons,card,Finset.card_insert_of_notMem (mt e.mpr t)]

theorem count_eq (hs : Ready (view p,b) s) :
    count (view p,b) s = (ball p b).card := by
  classical
  exact class_count (candidates p.1.val b) (row (view p,b) s) (value p)
    (fun _ hx _ hy => row_iff hs hx hy)

/-- If the finite case has order at most b, a completed search counts
its elements exactly, or certifies infinity with b+1 distinct elements. -/
theorem count_spec (hs : Ready (view p,b) s)
    (bound : Finite (groupOf p) → Nat.card (groupOf p) ≤ b) :
    (count (view p,b) s ≤ b ↔ Finite (groupOf p)) ∧
    (Finite (groupOf p) → count (view p,b) s = Nat.card (groupOf p)) := by
  rw [count_eq hs]
  have e := finite_iff_of_bound p b bound
  exact ⟨e.symm,fun f => (size_witness (e.mp f)).2.symm⟩

section Computability
open Primrec

theorem entries_pr : Primrec entries :=
  lists_pr.comp (signs_pr.comp (fst.comp (snd.comp fst))) snd

theorem ready_pr : PrimrecRel Ready := by
  apply forall_pr (entries_pr.comp fst)
  apply forall_pr (entries_pr.comp (fst.comp fst))
  exact done_pr.comp ((fst.comp (fst.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))
    (snd.comp (fst.comp fst))

theorem row_pr : Primrec (fun z : (Request × ℕ) × Word => row z.1.1 z.1.2 z.2) := by
  apply list_map (entries_pr.comp (fst.comp fst))
  exact (equal_pr.comp ((fst.comp (fst.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))
    (snd.comp (fst.comp fst))).decide

theorem count_pr : Primrec₂ count :=
  list_length.comp (dedup_pr.comp (list_map (entries_pr.comp fst) row_pr))

noncomputable section

private def seek {X Y : Type} (P : X → ℕ → Prop) [DecidableRel P] (f : X → ℕ → Y)
    (x : X) : Part Y :=
  (Nat.rfind (fun s => Part.some (decide (P x s)))).bind fun s => Part.some (f x s)

private theorem seek_partrec {X Y : Type} [Primcodable X] [Primcodable Y]
    {P : X → ℕ → Prop} [DecidableRel P] {f : X → ℕ → Y}
    (hp : PrimrecRel P) (hf : Primrec₂ f) : Partrec (seek P f) := by
  let a := fun x s => Part.some (decide (P x s))
  have h : Partrec (fun x => Nat.rfind (a x)) := Partrec.rfind hp.decide.to_comp
  exact h.bind (g := fun x s => Part.some (f x s)) hf.to_comp

private theorem seek_spec {X Y : Type} {P : X → ℕ → Prop} [DecidableRel P] {f : X → ℕ → Y}
    {x : X} {y : Y} (exists_stage : ∃ s, P x s) (correct : ∀ s, P x s → f x s = y) :
    seek P f x = Part.some y := by
  let a := fun s => Part.some (decide (P x s))
  have h : (Nat.rfind a).Dom := by simpa [a] using exists_stage
  have he := Part.get_mem h
  have ht := Nat.rfind_spec he
  rw [Part.eq_some_iff,seek,Part.mem_bind_iff]
  exact ⟨_,he,Part.mem_some_iff.mpr (correct _ (by simpa [a] using ht)).symm⟩

/-- A single partial algorithm on arbitrary finite presentations and words. -/
def wordProblem (q : Query) : Part Bool :=
  seek Done (fun z i => decide (EqualAt z i)) q

theorem wordProblem_partrec : Partrec wordProblem :=
  seek_partrec done_pr equal_pr.decide

open Classical in
theorem wordProblem_spec (hu : Valid p.1.val u) (hv : Valid p.1.val v) (hr : RF (groupOf p)) :
    wordProblem (view p,u,v) = Part.some (decide (value p u = value p v)) := by
  apply seek_spec (eventually_done hu hv hr)
  intro s hs
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,answer hu hv hs])

/-- Search until every pair in the ball has been settled. -/
def ballSize (q : Request) : Part ℕ := seek Ready count q

theorem ballSize_partrec : Partrec ballSize :=
  seek_partrec ready_pr count_pr

theorem ballSize_spec (p : SyntaxAt n) (hr : RF (groupOf p)) (b : ℕ) :
    ballSize (view p,b) = Part.some (ball p b).card :=
  seek_spec (eventually_ready p hr b) (fun _ hs => count_eq hs)

end

/-- Under the promise of residual finiteness the algorithm is total
on a computably supplied family, uniformly in the chosen radius. -/
theorem computable_sizes {α : Type} [Primcodable α] (P : α → Σ n, SyntaxAt n)
    (out : Computable (fun i => view (P i).2))
    (rf : ∀ i, RF (groupOf (P i).2)) :
    Computable₂ (fun i b => (ball (P i).2 b).card) := by
  have h := ballSize_partrec.comp ((out.comp (@Computable.fst α ℕ _ _)).pair Computable.snd)
  exact Partrec.of_eq h (fun z => ballSize_spec (P z.1).2 (rf z.1) z.2)

end Computability

open Nat.Partrec (Code)

/-- The input promised by Theorem B. The computable output is just the
list of relators with numerical generator names. No solver for the word
problem, bound on running time or rate of growth is assumed. -/
structure Family where
  pres : Code → Σ n, SyntaxAt n
  print : Computable (fun c => view (pres c).2)
  residual : ∀ c, RF (groupOf (pres c).2)
  two : ∀ c, IsPGroup 2 (groupOf (pres c).2)
  switches : ∀ c, Finite (groupOf (pres c).2) ↔ (c.eval 0).Dom

namespace Family

variable (A : Family) {f : ℕ → ℕ}

def length (c : Code) := cost (A.pres c).2

theorem length_computable : Computable A.length := by
  have hc : Primrec Raw.charge := Primrec.list_length.comp
    (Primrec.list_flatten.comp (Primrec.snd.comp Primrec.snd))
  exact (hc.to_comp.comp A.print).of_eq (fun _ => Raw.charge_view _)

theorem order_bound (c : Code) (hf : Finite (groupOf (A.pres c).2)) :
    Nat.card (groupOf (A.pres c).2) ≤ twoOrder (A.length c) := by
  let p := (A.pres c).2
  let r := fun i => List.ofFn (p.2.2.2 i)
  haveI : Finite (PresentedGroup (Set.range fun i => FreeGroup.mk (r i))) := hf
  exact Paper.two_raw_bound (Paper.canonical r) (A.two c) (by simp [r,p,length,cost])

/-- The order bound need be queried only at the actual total relator length. -/
theorem one_query (major : ∀ n, twoOrder n ≤ f n) (c : Code) :
    (c.eval 0).Dom ↔ (ball (A.pres c).2 (f (A.length c))).card ≤ f (A.length c) :=
  (A.switches c).symm.trans <| finite_iff_of_bound _ _ fun hf =>
    (A.order_bound c hf).trans (major _)

include A

/-- Even a partial algorithm required to give answers only on this family
would decide the halting problem. The same word-problem procedure above
is available to every member of the family. -/
theorem no_finiteness_decider (test : Data →. Bool) (ht : Partrec test) :
    ¬ ∀ c, ∃ a : Bool, test (view (A.pres c).2) = Part.some a ∧
      (a = true ↔ Finite (groupOf (A.pres c).2)) := by
  intro correct
  choose a ha he using correct
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_iff.mpr ⟨a,(ht.comp A.print).of_eq ha,
    funext fun c => propext ((A.switches c).symm.trans (he c).symm)⟩

theorem no_computable_majorant (major : ∀ n, twoOrder n ≤ f n) : ¬ Computable f := by
  intro hf
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  have hb := hf.comp A.length_computable
  have hs := (computable_sizes A.pres A.print A.residual).comp Computable.id hb
  refine ⟨_,Primrec.nat_le.decide.to_comp.comp hs hb,funext fun c => propext ?_⟩
  simp only [decide_eq_true_eq,A.one_query major,id_eq]

theorem lower_degree (major : ∀ n, twoOrder n ≤ f n) : Relative f halts := by
  let a := Denumerable.ofNat Code
  let check (i b : ℕ) := if (ball (A.pres (a i)).2 b).card ≤ b then 1 else 0
  have hc : Computable₂ check := by
    have act := computable_sizes (fun i => A.pres (a i))
      (A.print.comp (Primrec.ofNat Code).to_comp) (fun i => A.residual (a i))
    have test : Primrec₂ (fun i b : ℕ => if i ≤ b then 1 else 0) :=
      Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
        (Primrec.const 1) (Primrec.const 0)
    exact test.to_comp.comp act Computable.snd
  have query : Relative f (fun i => f (A.length (a i))) :=
    Relative.oracle.pre (A.length_computable.comp (Primrec.ofNat Code).to_comp)
  have he : (fun i => check i (f (A.length (a i)))) = halts := by
    funext i
    unfold halts flag
    rw [A.one_query major]
    unfold check a
    split <;> simp_all only
  rw [← he]
  exact Relative.combine hc (Relative.computable Computable.id) query

theorem degree : TuringEquivalent (fun n => Part.some (twoOrder n))
    (fun n => Part.some (halts n)) :=
  ⟨Raw.two_upper_degree,A.lower_degree (fun _ => le_rfl)⟩

end Family
end ShortGroups.Balls
