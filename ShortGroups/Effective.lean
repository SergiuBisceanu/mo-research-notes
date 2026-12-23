import ShortGroups.Primitive

/-!
Comparison of the two searches. Renaming a generator by its natural
index embeds the free group even for the empty alphabet. After
normalization, list membership therefore tests precisely the equality
of free-group elements used in the finite sets of Search.
-/
namespace ShortGroups.Search
namespace Raw

variable {d n : ℕ}

abbrev F (d : ℕ) := FreeGroup (Fin d)

def emb (x : F d) : Word := (FreeGroup.map Fin.val x).toWord

theorem emb_injective : Function.Injective (emb (d := d)) := by
  let g : FreeGroup ℕ →* F d := FreeGroup.lift fun j =>
    if h : j < d then FreeGroup.of ⟨j,h⟩ else 1
  have inv : g.comp (FreeGroup.map Fin.val) = MonoidHom.id (F d) := by
    apply FreeGroup.ext_hom
    intro i
    simp [g,i.isLt]
  intro x y h
  have e := FreeGroup.toWord_injective h
  have eq : (g.comp (FreeGroup.map Fin.val)) x = (g.comp (FreeGroup.map Fin.val)) y :=
    congrArg g e
  rw [inv] at eq
  exact eq

theorem emb_mul (x y : F d) : mul (emb x) (emb y) = emb (x * y) := by
  simp only [emb,mul,red,map_mul,FreeGroup.toWord_mul]

theorem emb_back (x : F d) : back (emb x) = emb x⁻¹ := by
  unfold emb back red
  rw [map_inv,← FreeGroup.toWord_inv,← FreeGroup.toWord_mk,FreeGroup.mk_toWord]

theorem emb_signed (a : Fin d) (b : Bool) : emb (Order.signed a b) = [(a.val,b)] := by
  cases b <;> simp [Order.signed,emb,FreeGroup.map.of,FreeGroup.toWord_inv,
    FreeGroup.toWord_of,FreeGroup.invRev]

def Models (s : Finset (F d)) (l : List Word) : Prop :=
  ∀ w, w ∈ l ↔ ∃ x ∈ s, emb x = w

namespace Models
variable {s t : Finset (F d)} {l r : List Word} (h : Models s l)
include h

theorem intro_mem {x : F d} (hx : x ∈ s) : emb x ∈ l := (h _).mpr ⟨x,hx,rfl⟩

theorem mem {x : F d} : emb x ∈ l ↔ x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := (h _).mp hx
    exact emb_injective eq ▸ hy
  exact h.intro_mem

theorem card : l.dedup.length = s.card := by
  have eq : l.dedup.toFinset = s.image emb := by
    ext x
    rw [List.mem_toFinset,List.mem_dedup,Finset.mem_image,h]
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup l),eq,
    Finset.card_image_of_injective _ emb_injective]

theorem union (g : Models t r) : Models (s ∪ t) (l ++ r) := by
  intro w
  rw [List.mem_append,h,g]
  simp only [Finset.mem_union,or_and_right,exists_or]

theorem one : Models (insert 1 s) ([] :: l) := by
  intro w
  rw [List.mem_cons,h]
  simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]
  rw [show emb (1 : F d) = [] by simp [emb]]
  exact or_congr eq_comm Iff.rfl

theorem prod (g : Models t r) {op : Word → Word → Word} {f : F d → F d → F d}
    (ho : ∀ a b, op (emb a) (emb b) = emb (f a b)) :
    Models (Finset.image₂ f s t) (pairs op l r) := by
  intro w
  rw [pairs,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨a,ha,rfl⟩ := (h _).mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
    obtain ⟨b,hb,rfl⟩ := (g _).mp hy
    exact ⟨_, Finset.mem_image₂_of_mem ha hb,(ho a b).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hz
    exact ⟨_,h.intro_mem ha,List.mem_map.mpr ⟨_,g.intro_mem hb,ho a b⟩⟩

theorem inverses : Models (s.image Inv.inv) (l.map back) := by
  intro w
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (h _).mp hx
    exact ⟨_,Finset.mem_image_of_mem _ ha,(emb_back a).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_,h.intro_mem ha,emb_back a⟩

end Models

theorem generators_model : Models
    (Finset.univ.image fun z : Fin d × Bool => Order.signed z.1 z.2) (generators d) := by
  intro w
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp h
    let i : Fin d := ⟨a,mem_signs.mp ha⟩
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (i,b)),emb_signed i b⟩
  · rintro ⟨_,hx,rfl⟩
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_map.mpr ⟨(a.val,b),mem_signs.mpr a.isLt,(emb_signed a b).symm⟩

theorem words_model (t : ℕ) : Models (Search.words (Fin d) t) (words d t) := by
  induction t with
  | zero => exact generators_model.one
  | succ t ih => exact ih.union (ih.prod ih emb_mul)

theorem relators_model (p : SyntaxAt n) :
    Models (relators p) ((view p).2.2.map red) := by
  intro x
  simp only [view,Coding.rows,List.mem_map,List.mem_ofFn,relators,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,by rw [emb,FreeGroup.map.mk,FreeGroup.toWord_mk]; rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,by rw [emb,FreeGroup.map.mk,FreeGroup.toWord_mk]; rfl⟩

theorem facts_model (p : SyntaxAt n) (s : ℕ) :
    Models (Search.facts (relators p) s) (facts (view p) s) := by
  induction s with
  | zero => exact (relators_model p).one
  | succ s ih =>
    have conj (x y : F p.1.val) : conjugate (emb x) (emb y) = emb (x * y * x⁻¹) := by
      rw [conjugate,emb_mul,emb_back,emb_mul]
    exact ih.union ((ih.prod ih emb_mul).union (ih.inverses.union
      ((words_model s).prod ih conj)))

theorem closed_iff (p : SyntaxAt n) (t s : ℕ) :
    Closed (words p.1.val t) (generators p.1.val) (facts (view p) s) s ↔
      Search.Closed (relators p) t s := by
  have w := words_model (d := p.1.val) t
  have f := facts_model p s
  rw [Closed,Search.Closed,w.card]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx a b
    have hg : emb (Order.signed a b) ∈ generators p.1.val :=
      generators_model.intro_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (a,b)))
    obtain ⟨y,hy,e⟩ := h _ (w.intro_mem hx) _ hg
    obtain ⟨z,hz,rfl⟩ := (w _).mp hy
    rw [emb_mul,emb_back,emb_mul,f.mem] at e
    exact ⟨z,hz,e⟩
  · intro h x hx g hg
    obtain ⟨a,ha,rfl⟩ := (w _).mp hx
    obtain ⟨z,hz,rfl⟩ := (generators_model (d := p.1.val) _).mp hg
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,e⟩ := h a ha i b
    exact ⟨_,w.intro_mem hy,by rw [emb_mul,emb_back,emb_mul,f.mem]; exact e⟩

theorem pass_iff (p : SyntaxAt n) (s : ℕ) :
    Pass (view p) s ↔ test (relators p) s = true := by
  rw [Pass,test,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht,c⟩
    exact ⟨⟨t,ht⟩,(closed_iff p t s).mp c⟩
  · rintro ⟨t,c⟩
    exact ⟨t.val,t.isLt,(closed_iff p t s).mpr c⟩

theorem good_iff (xs : List Bool) (s : ℕ) : Good xs s ↔ scan xs s = true := by
  rw [Good,scan,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,e,h⟩
    obtain ⟨n,hn,p,rfl⟩ := mem_data.mp hx
    exact ⟨⟨n,Nat.lt_succ_of_le hn⟩,p,(code_view p).symm.trans e,(pass_iff p s).mp h⟩
  · rintro ⟨i,p,e,h⟩
    exact ⟨_,mem_data.mpr ⟨i.val,Nat.le_of_lt_succ i.isLt,p,rfl⟩,
      (code_view p).trans e,(pass_iff p s).mpr h⟩

end Raw

theorem scan_primrec : Primrec₂ scan := by
  have h : PrimrecRel (fun xs s => scan xs s = true) :=
    Raw.good_pr.of_eq Raw.good_iff
  exact h.decide.of_eq (by simp)

theorem run_partrec : Partrec (fun xs => Part.ofOption (run xs)) := by
  have h : Partrec₂ (fun xs s => Part.some (scan xs s)) := scan_primrec.to_comp
  refine (Partrec.rfind h).of_eq ?_
  intro xs
  apply Part.ext
  intro s
  rw [Nat.mem_rfind,Part.mem_some_iff,Part.mem_ofOption]
  constructor
  · rintro ⟨hs,small⟩
    have ex : ∃ t, scan xs t = true := ⟨s,hs.symm⟩
    have eq : Nat.find ex = s := by
      apply le_antisymm (Nat.find_min' ex hs.symm)
      by_contra! hlt
      have hh := Part.mem_some_iff.mp (small hlt)
      rw [Nat.find_spec ex] at hh
      contradiction
    simp [run,dif_pos ex,eq]
  · intro h
    have hs := stops xs h
    refine ⟨hs.symm,?_⟩
    intro m hm
    have ex : ∃ t, scan xs t = true := ⟨s,hs⟩
    change run xs = some s at h
    rw [run,dif_pos ex] at h
    rw [← Option.some.inj h] at hm
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min ex hm)).symm

end ShortGroups.Search
