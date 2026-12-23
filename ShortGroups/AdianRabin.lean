import ShortGroups.AmbientPresentation

/-!
Adian–Rabin for a fixed pair of witnesses to a Markov property.
Use disjoint alphabets for the ambient group and the positive witness.
The relators of both presentations are fixed. One extra word on the
first alphabet either kills the whole first factor or leaves a copy of
the negative witness. Retractions suffice to check both conclusions.
-/

namespace ShortGroups
noncomputable section
namespace AdianRabin
open Search.Raw

abbrev Row (d : ℕ) := List (Fin d × Bool)
abbrev Table (d : ℕ) := List (Row d)

variable {a b d n : ℕ}

def rel (s : Table d) : Set (FreeGroup (Fin d)) := FreeGroup.mk '' {w | w ∈ s}

abbrev GroupOf (s : Table d) := PresentedGroup (rel s)

def eval (s : Table d) (w : Row d) : GroupOf s :=
  PresentedGroup.mk (rel s) (FreeGroup.mk w)

def gen (s : Table d) : Fin d → GroupOf s := PresentedGroup.of

theorem rel_rows (p : SyntaxAt n) :
    rel (Coding.rows p) = Set.range (fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))) := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

private theorem eq_rel {s t : Set (FreeGroup (Fin d))} (h : s = t) :
    ∃ e : PresentedGroup s ≃* PresentedGroup t,
      ∀ w, e (PresentedGroup.mk s w) = PresentedGroup.mk t w := by
  subst t
  exact ⟨MulEquiv.refl _,fun _ => rfl⟩

theorem as_rows (p : SyntaxAt n) :
    ∃ e : groupOf p ≃* GroupOf (Coding.rows p),
      ∀ w, e (WordProblem.value p w) = eval (Coding.rows p) w := by
  obtain ⟨e,he⟩ := eq_rel (rel_rows p).symm
  exact ⟨e,fun w => he (FreeGroup.mk w)⟩

/-- Return to exactly the syntax used in the two length estimates. -/
def bound (s : Table d) : ℕ := d + s.length + s.flatten.length

def pack (s : Table d) : SyntaxAt (bound s) :=
  ⟨⟨d,by unfold bound; omega⟩,⟨s.length,by unfold bound; omega⟩,
    fun i => ⟨(s.get i).length,by
      have h := (List.sublist_flatten_of_mem (s.get_mem i)).length_le
      unfold bound
      omega⟩,
    fun i => (s.get i).get⟩

theorem rows_pack (s : Table d) : Coding.rows (pack s) = s := by
  change (List.ofFn fun i => List.ofFn (s.get i).get) = s
  simp only [List.ofFn_get]

theorem pack_equiv (s : Table d) : Nonempty (GroupOf s ≃* groupOf (pack s)) := by
  obtain ⟨e,_⟩ := as_rows (pack s)
  rw [rows_pack] at e
  exact ⟨e.symm⟩

theorem view_pack (s : Table d) :
    view (pack s) = (bound s,d,s.map (List.map strip)) := by
  unfold view
  rw [rows_pack]
  rfl

theorem view_prim (d : ℕ) : Primrec (fun s : Table d => view (pack s)) := by
  open Primrec in
  have b : Primrec (@bound d) :=
    nat_add.comp (nat_add.comp (const d) list_length) (list_length.comp list_flatten)
  have f : Primrec (List.map (strip (d := d))) :=
    list_map (g := fun _ => strip) Primrec.id ((dom_finite strip).comp snd)
  exact (b.pair ((const d).pair (list_map (g := fun _ => List.map strip) Primrec.id
    (f.comp snd)))).of_eq fun s => (view_pack s).symm

def rename (i : Fin a → Fin b) (w : Row a) : Row b := w.map fun z => (i z.1,z.2)

theorem rename_pr (i : Fin a → Fin b) : Primrec (rename i) :=
  let f : Fin a × Bool → Fin b × Bool := fun z => (i z.1,z.2)
  Primrec.list_map (g := fun _ => f) Primrec.id ((Primrec.dom_finite f).comp Primrec.snd)

def L (b : ℕ) (i : Fin a) : Fin (a+b) := finSumFinEquiv (.inl i)
def R (a : ℕ) (j : Fin b) : Fin (a+b) := finSumFinEquiv (.inr j)

def fixed (s : Table a) (t : Table b) : Table (a+b) :=
  s.map (rename (L b)) ++ t.map (rename (R a))

def add (s : Table a) (t : Table b) (w : Row a) : Table (a+b) :=
  rename (L b) w :: fixed s t

theorem add_pr (s : Table a) (t : Table b) : Primrec (add s t) :=
  Primrec.list_cons.comp (rename_pr (L b)) (Primrec.const (fixed s t))

theorem print_pr (s : Table a) (t : Table b) {w : List Bool → Row a} (hw : Primrec w) :
    Primrec (fun q => view (pack (add s t (w q)))) :=
  (view_prim _).comp ((add_pr s t).comp hw)

section Universal

variable {G : Type} [Group G]

theorem eval_mem (s : Table d) {w : Row d} (h : w ∈ s) : eval s w = 1 :=
  PresentedGroup.one_of_mem ⟨w,h,rfl⟩

theorem read_gen (s : Table d) (w : Row d) :
    FreeGroup.lift (gen s) (FreeGroup.mk w) = eval s w :=
  (FreeGroup.lift_unique (f := gen s) (PresentedGroup.mk (rel s)) (fun _ => rfl)).symm

theorem read_map {s : Table d} (f : GroupOf s →* G) (w : Row d) :
    FreeGroup.lift (fun i => f (gen s i)) (FreeGroup.mk w) = f (eval s w) :=
  (FreeGroup.lift_unique (f := fun i => f (gen s i)) (f.comp (PresentedGroup.mk (rel s)))
    (fun _ => rfl)).symm

theorem read_rename (u : Fin b → G) (i : Fin a → Fin b) (w : Row a) :
    FreeGroup.lift u (FreeGroup.mk (rename i w)) = FreeGroup.lift (u ∘ i) (FreeGroup.mk w) := by
  rw [rename,← FreeGroup.map.mk (f := i) (L := w)]
  exact FreeGroup.lift_unique (f := u ∘ i) (x := FreeGroup.mk w) ((FreeGroup.lift u).comp (FreeGroup.map i))
    (fun j => by simp [FreeGroup.map.of])

def lift {s : Table d} (u : Fin d → G)
    (h : ∀ w ∈ s, FreeGroup.lift u (FreeGroup.mk w) = 1) : GroupOf s →* G :=
  PresentedGroup.toGroup (f := u) (by rintro _ ⟨w,hw,rfl⟩; exact h w hw)

theorem lift_gen {s : Table d} (u : Fin d → G)
    (h : ∀ w ∈ s, FreeGroup.lift u (FreeGroup.mk w) = 1) (i : Fin d) :
    lift u h (gen s i) = u i :=
  PresentedGroup.toGroup.of _

theorem lift_eval {s : Table d} (u : Fin d → G)
    (h : ∀ w ∈ s, FreeGroup.lift u (FreeGroup.mk w) = 1) (w : Row d) :
    lift u h (eval s w) = FreeGroup.lift u (FreeGroup.mk w) := by
  rw [← read_map (lift u h)]
  simp only [lift_gen]

def includeBlock {s : Table a} {t : Table b} (i : Fin a → Fin b)
    (hi : ∀ w ∈ s, rename i w ∈ t) : GroupOf s →* GroupOf t :=
  lift (gen t ∘ i) (fun w hw => by
    rw [← read_rename, read_gen, eval_mem _ (hi w hw)])

theorem include_eval {s : Table a} {t : Table b} (i : Fin a → Fin b)
    (hi : ∀ w ∈ s, rename i w ∈ t) (w : Row a) :
    includeBlock i hi (eval s w) = eval t (rename i w) := by
  rw [includeBlock,lift_eval,← read_rename,read_gen]

variable (s : Table a) (t : Table b) (w : Row a)

def first : GroupOf s →* GroupOf (add s t w) :=
  includeBlock (L b) fun _ hx =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx))

def second : GroupOf t →* GroupOf (add s t w) :=
  includeBlock (R a) fun _ hx =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx))

theorem first_gen (i : Fin a) :
    first s t w (gen s i) = gen (add s t w) (L b i) :=
  by rw [first, includeBlock, lift_gen]; rfl

theorem second_gen (j : Fin b) :
    second s t w (gen t j) = gen (add s t w) (R a j) :=
  by rw [second, includeBlock, lift_gen]; rfl

theorem first_kills : first s t w (eval s w) = 1 := by
  rw [first,include_eval]
  exact eval_mem _ List.mem_cons_self

theorem hom_ext {u v : GroupOf (add s t w) →* G}
    (hu : u.comp (first s t w) = v.comp (first s t w))
    (hv : u.comp (second s t w) = v.comp (second s t w)) : u = v := by
  apply PresentedGroup.ext
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    have h := DFunLike.congr_fun hu (gen s i)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, first_gen] at h
    exact h
  | inr j =>
    have h := DFunLike.congr_fun hv (gen t j)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, second_gen] at h
    exact h

theorem join (f : GroupOf s →* G) (g : GroupOf t →* G) (hw : f (eval s w) = 1) :
    ∃ h : GroupOf (add s t w) →* G, h.comp (first s t w) = f ∧ h.comp (second s t w) = g := by
  let z := Sum.elim (fun i => f (gen s i)) (fun j => g (gen t j)) ∘ finSumFinEquiv.symm
  have zl : z ∘ L b = fun i => f (gen s i) := by funext i; simp [z,L]
  have zr : z ∘ R a = fun j => g (gen t j) := by funext j; simp [z,R]
  have hz : ∀ v ∈ add s t w, FreeGroup.lift z (FreeGroup.mk v) = 1 := by
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · rw [h,read_rename,zl,read_map,hw]
    rcases List.mem_append.mp h with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [read_rename,zl,read_map,eval_mem s hu,map_one]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [read_rename,zr,read_map,eval_mem t hu,map_one]
  refine ⟨lift z hz, ?_, ?_⟩
  · apply PresentedGroup.ext
    intro i
    change lift z hz (first s t w (gen s i)) = f (gen s i)
    rw [first_gen,lift_gen]
    exact congrFun zl i
  · apply PresentedGroup.ext
    intro j
    change lift z hz (second s t w (gen t j)) = g (gen t j)
    rw [second_gen,lift_gen]
    exact congrFun zr j

theorem retract : ∃ h : GroupOf (add s t w) →* GroupOf t,
    h.comp (second s t w) = MonoidHom.id _ := by
  obtain ⟨h,_,hh⟩ := join s t w 1 (MonoidHom.id _) rfl
  exact ⟨h,hh⟩

theorem first_trivial (h : first s t w = 1) :
    Nonempty (GroupOf t ≃* GroupOf (add s t w)) := by
  obtain ⟨f,hf⟩ := retract s t w
  have he : (second s t w).comp f = MonoidHom.id _ := by
    apply hom_ext
    · rw [h]
      ext
      simp
    · rw [MonoidHom.comp_assoc,hf,MonoidHom.comp_id,MonoidHom.id_comp]
  exact ⟨⟨⟨second s t w, f, DFunLike.congr_fun hf, DFunLike.congr_fun he⟩,
    (second s t w).map_mul⟩⟩

end Universal

section Dichotomy

open OneRelation
open Steinberg.Collapse
local notation "𝕜" => ZMod 2
variable {A : Type} [Ring A] [Algebra 𝕜 A]

theorem ambient_words (ha : FP A) :
    ∃ (d : ℕ) (s : Table d) (w : List Bool → Row d) (e : Ambient A ≃* GroupOf s),
      Primrec w ∧ ∀ q, eval s (w q) = e (relation A q) := by
  obtain ⟨_,p,_,⟨e⟩⟩ := ha.ambient
  obtain ⟨w, hw, he⟩ := OneRelation.print e
  obtain ⟨f, hf⟩ := as_rows p
  refine ⟨_,Coding.rows p,w,e.trans f,hw,fun q => ?_⟩
  rw [← hf,he]
  rfl

variable [Nontrivial A]
variable {s : Table a} (e : Ambient A ≃* GroupOf s)
    (t : Table b) {w : Row a} {q : List Bool}

theorem halts (mark : eval s w = e (relation A q)) (stop : Interpreter.U q ≠ none) :
    Nonempty (GroupOf t ≃* GroupOf (add s t w)) := by
  apply first_trivial
  let f := (first s t w).comp e.toMonoidHom
  have kill : f (relation A q) = 1 := by
    change first s t w (e (relation A q)) = 1
    rw [← mark,first_kills]
  have h : Subgroup.normalClosure {relation A q} ≤ f.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr kill))
  rw [(normal_iff A q).mpr stop] at h
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  exact MonoidHom.mem_ker.mp (h (Subgroup.mem_top y))

theorem diverges (mark : eval s w = e (relation A q)) (run : Interpreter.U q = none) :
    ∃ f : Aˣ →* GroupOf (add s t w), Function.Injective f := by
  let k := left D A (marker q)
  let f := (impose k).comp e.symm.toMonoidHom
  have hw : f (eval s w) = 1 := by
    change impose k (e.symm (eval s w)) = 1
    rw [mark,e.symm_apply_apply]
    exact impose_kills _
  obtain ⟨h,hh,_⟩ := join s t w f 1 hw
  refine ⟨(first s t w).comp (e.toMonoidHom.comp (rightCopy D A)), ?_⟩
  intro x y he
  have eq := congrArg h he
  change h.comp (first s t w) (e (rightCopy D A x)) =
    h.comp (first s t w) (e (rightCopy D A y)) at eq
  rw [hh] at eq
  change impose k (e.symm (e (rightCopy D A x))) =
    impose k (e.symm (e (rightCopy D A y))) at eq
  rw [e.symm_apply_apply, e.symm_apply_apply] at eq
  exact (OneRelation.survives A run) eq

/-- All inputs use the same alphabet and the same list of fixed relators.
Only the first relator is allowed to vary. -/
theorem one_word (ha : FP A) (good : SyntaxAt n) :
    ∃ (d : ℕ) (base : Table d) (w : List Bool → Row d), Primrec w ∧
      (∀ q, Interpreter.U q ≠ none → Nonempty (groupOf good ≃* GroupOf (w q :: base))) ∧
      (∀ q, Interpreter.U q = none →
        ∃ f : Aˣ →* GroupOf (w q :: base), Function.Injective f) := by
  obtain ⟨_,s,v,e,hv,he⟩ := ambient_words ha
  obtain ⟨b,_⟩ := as_rows good
  let u := Coding.rows good
  refine ⟨_,fixed s u,fun q => rename (L good.1.val) (v q),
    (rename_pr _).comp hv,?_,?_⟩
  · intro q hq
    obtain ⟨j⟩ := halts e u (he q) hq
    exact ⟨b.trans j⟩
  · exact fun q hq => diverges e u (he q) hq

/-- A primitive-recursive transformation to ordinary presentations in
the same numerical syntax as the upper-bound search. -/
theorem transform (ha : FP A) (good : SyntaxAt n) :
    ∃ p : List Bool → Σ b, SyntaxAt b,
      Primrec (fun q => view (p q).2) ∧
      (∀ q, Interpreter.U q ≠ none → Nonempty (groupOf good ≃* groupOf (p q).2)) ∧
      (∀ q, Interpreter.U q = none →
        ∃ f : Aˣ →* groupOf (p q).2, Function.Injective f) := by
  obtain ⟨d,base,w,hw,yes,no⟩ := one_word ha good
  let s := fun q => w q :: base
  have hp : Primrec s := Primrec.list_cons.comp hw (Primrec.const base)
  refine ⟨fun q => ⟨_, pack (s q)⟩, (view_prim _).comp hp,?_,?_⟩
  · intro q hq
    obtain ⟨e⟩ := yes q hq
    obtain ⟨f⟩ := pack_equiv (s q)
    exact ⟨e.trans f⟩
  · intro q hq
    obtain ⟨f,hf⟩ := no q hq
    obtain ⟨e⟩ := pack_equiv (s q)
    exact ⟨e.toMonoidHom.comp f,e.injective.comp hf⟩

end Dichotomy

/-- A decision procedure need give an answer only on well-formed presentations. -/
def Decides (P : (G : Type) → [Group G] → Prop) (test : Data →. Bool) : Prop :=
  ∀ (n : ℕ) (p : SyntaxAt n), ∃ b : Bool, test (view p) = Part.some b ∧
    (b = true ↔ P (groupOf p))

variable {P : (G : Type) → [Group G] → Prop}

/-- A positive presentation and an obstruction to the property by embedding. -/
def Markov (P : (G : Type) → [Group G] → Prop) : Prop :=
  (∀ {G H : Type} [Group G] [Group H], (G ≃* H) → P G → P H) ∧
  ∃ (n m : ℕ) (good : SyntaxAt n) (bad : SyntaxAt m),
    P (groupOf good) ∧
    ∀ {G : Type} [Group G] (f : groupOf bad →* G), Function.Injective f → ¬P G

end AdianRabin

open AdianRabin Search.Raw

local notation "𝕜" => ZMod 2

/-- Adian–Rabin from one finitely presented algebra containing a copy of
the obstruction group in its units. Neither the embedding nor the isomorphism
with the positive witness has to be computable. -/
theorem adian_rabin {A : Type} [Ring A] [Algebra 𝕜 A] [Nontrivial A] (ha : FP A)
    {P : (G : Type) → [Group G] → Prop} {n m : ℕ}
    (good : SyntaxAt n) (bad : SyntaxAt m) (embed : groupOf bad →* Aˣ)
    (inj : Function.Injective embed)
    (iso : ∀ {G : Type} [Group G], Nonempty (groupOf good ≃* G) → P G)
    (reject : ∀ {G : Type} [Group G] (f : groupOf bad →* G), Function.Injective f → ¬P G)
    (test : Data →. Bool) (ht : Partrec test) :
    ¬Decides P test := by
  obtain ⟨p,hp,yes,no⟩ := transform ha good
  intro correct
  choose b hb he using fun q => correct _ (p q).2
  apply OneRelation.halting_undecidable
  apply ComputablePred.computable_iff.mpr
  refine ⟨b, (ht.comp hp.to_comp).of_eq hb, funext fun q => propext ?_⟩
  rw [he q]
  constructor
  · exact fun h => iso (yes q h)
  · intro h hq
    obtain ⟨f,hf⟩ := no q hq
    exact reject (f.comp embed) (hf.comp inj) h

/-- Only one algebra is needed for all Markov properties if it contains
a copy of every finitely presented group in its units. -/
theorem adian_rabin_universal {A : Type} [Ring A] [Algebra 𝕜 A] [Nontrivial A] (ha : FP A)
    (univ : ∀ {n : ℕ} (p : SyntaxAt n), ∃ f : groupOf p →* Aˣ, Function.Injective f)
    {P : (G : Type) → [Group G] → Prop} (h : Markov P)
    (test : Data →. Bool) (ht : Partrec test) : ¬ Decides P test := by
  obtain ⟨transport,n,m,good,bad,yes,no⟩ := h
  obtain ⟨f,hf⟩ := univ bad
  exact adian_rabin ha good bad f hf (fun ⟨e⟩ => transport e yes) no test ht

end
end ShortGroups
