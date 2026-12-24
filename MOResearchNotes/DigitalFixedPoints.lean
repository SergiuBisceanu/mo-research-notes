import Mathlib

/-! # Four fixed points in a digital image

Digital continuity allows an edge to collapse. The vertex type below can be
infinite. In the exceptional case the equivalence in the conclusion identifies
the entire adjacency relation with that of the standard five-cycle. -/

namespace MOResearchNotes.DigitalFixedPoints
open SimpleGraph
variable {V : Type*}

def ContinuousMap (G : SimpleGraph V) (f : V → V) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → f x = f y ∨ G.Adj (f x) (f y)

def HasFour (G : SimpleGraph V) : Prop :=
  ∃ (s : Finset V) (f : V → V), s.card = 4 ∧ ContinuousMap G f ∧
    ∀ x, f x = x ↔ x ∈ s

/-- The four fixed vertices can be chosen to be the entire image. -/
def HasFourRetraction (G : SimpleGraph V) : Prop :=
  ∃ (s : Finset V) (f : V → V), s.card = 4 ∧ ContinuousMap G f ∧
    (∀ x, f x ∈ s) ∧ (∀ x ∈ s, f x = x)

theorem HasFourRetraction.hasFour {G : SimpleGraph V} (h : HasFourRetraction G) : HasFour G := by
  obtain ⟨s,f,hs,hf,into,fixes⟩ := h
  exact ⟨s, f, hs, hf, fun x => ⟨fun h => h ▸ into x, fixes x⟩⟩

private lemma closed_walk {G : SimpleGraph V} (S : V → Prop)
    (cl : ∀ ⦃x y⦄, S x → G.Adj x y → S y)
    {x y : V} (p : G.Walk x y) (hx : S x) : S y := by
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (cl hx h)

private lemma star (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : HasFourRetraction G := by
  classical
  let s : Finset V := {a,b,c,d}
  have ha : a ∈ s := by simp [s]
  have neighbors (x) (hx : x ∈ s) : x = a ∨ G.Adj a x := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> first | exact Or.inl rfl | right; assumption
  have hc : s.card = 4 := by simp [s, hab.ne, hac.ne, had.ne, hbc, hbd, hcd]
  refine ⟨s, (fun x => if x ∈ s then x else a), hc, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    split_ifs with hx hy hy
    · exact Or.inr he
    · rcases neighbors x hx with h|h
      · exact Or.inl h
      · exact Or.inr h.symm
    · exact (neighbors y hy).imp Eq.symm id
    · exact Or.inl rfl
  · intro x
    dsimp only
    split_ifs <;> assumption
  · intro x hx
    simp [hx]

private lemma matching (G : SimpleGraph V)
    (deg : ∀ a b c, G.Adj a b → G.Adj a c → b = c)
    (s : Finset V) (hs : s.card = 4) : HasFourRetraction G := by
  classical
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let hit (x : V) := ∃ y ∈ s, G.Adj x y
  let f (x : V) := if x ∈ s then x else if h : hit x then h.choose else o
  have memf (x) : f x ∈ s := by
    dsimp [f]
    split_ifs with hx h
    · exact hx
    · exact h.choose_spec.1
    · exact ho
  have left (x y) (hx : x ∉ s) (hy : y ∈ s) (hxy : G.Adj x y) : f x = y := by
    have h : hit x := ⟨y, hy, hxy⟩
    simp only [f, if_neg hx, dif_pos h]
    exact deg _ _ _ h.choose_spec.2 hxy
  have outside (x y) (hx : x ∉ s) (hy : y ∉ s) (hxy : G.Adj x y) : f x = o := by
    have hn : ¬hit x := by
      rintro ⟨w, hw, hxw⟩
      exact hy (deg _ _ _ hxw hxy ▸ hw)
    simp [f, hx, hn]
  refine ⟨s, f, hs, ?_, memf, fun x hx => by simp [f,hx]⟩
  intro x y he
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · simpa [f,hx,hy] using Or.inr he
  · exact Or.inl (by rw [left _ _ hy hx he.symm]; simp [f,hx])
  · exact Or.inl (by rw [left _ _ hx hy he]; simp [f,hy])
  · exact Or.inl ((outside _ _ hx hy he).trans (outside _ _ hy hx he.symm).symm)

private lemma split_component (G : SimpleGraph V) (a b c o : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) (ho : ¬G.Reachable a o) :
    HasFourRetraction G := by
  classical
  let s : Finset V := {a,b,c,o}
  have ha : G.Reachable a a := .rfl
  have hb := hab.reachable
  have hc := hac.reachable
  have hao : a ≠ o := fun h => ho (h ▸ ha)
  have hbo : b ≠ o := fun h => ho (h ▸ hb)
  have hco : c ≠ o := fun h => ho (h ▸ hc)
  let f (x : V) := if G.Reachable a x then (if x = b ∨ x = c then x else a) else o
  have hnear (x) (hx : G.Reachable a x) : f x = a ∨ f x = x ∧ G.Adj a x := by
    simp only [f, if_pos hx]
    split_ifs with h
    · rcases h with rfl|rfl <;> simp [*]
    · exact Or.inl rfl
  refine ⟨s, f, (by simp [s, hab.ne,hac.ne,hbc,hao,hbo,hco]), ?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : G.Reachable a x
    · have hy := hx.trans h.reachable
      rcases hnear x hx with h1|⟨h1,h1'⟩ <;> rcases hnear y hy with h2|⟨h2,h2'⟩ <;>
        rw [h1,h2] <;> first | exact Or.inl rfl | exact Or.inr h2' | exact Or.inr h1'.symm | exact Or.inr h
    · have hy : ¬G.Reachable a y := fun hy => hx (hy.trans h.symm.reachable)
      simp [f,hx,hy]
  · intro x
    simp only [f,s, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with hx h <;> tauto
  · intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [f,hb,hc,ho,hab.ne,hac.ne]

private def TwoStep (G : SimpleGraph V) (x y : V) := ∃ z, G.Adj x z ∧ G.Adj z y

private lemma long_path (G : SimpleGraph V) (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬G.Adj a c) (had : ¬G.Adj a d) (hd : a ≠ d)
    (h2 : ¬TwoStep G a d) : HasFourRetraction G := by
  classical
  have nac : a ≠ c := fun h => had (h ▸ hcd)
  have nbd : b ≠ d := fun h => had (h ▸ hab)
  let s : Finset V := {a,b,c,d}
  let f (x : V) := if x = a then a else if G.Adj a x then b else
    if TwoStep G a x then c else d
  refine ⟨s, f, (by simp [s,hab.ne,nac,hd,hbc.ne,nbd,hcd.ne]), ?_, ?_, ?_⟩
  · intro x y he
    have step₁ : G.Adj a x → TwoStep G a y := fun h => ⟨x,h,he⟩
    have step₂ : G.Adj a y → TwoStep G a x := fun h => ⟨y,h,he.symm⟩
    simp only [f]
    split_ifs <;> grind [SimpleGraph.adj_comm]
  · intro x
    simp only [f,s,Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> tauto
  · intro x hx
    have hc : TwoStep G a c := ⟨b,hab,hbc⟩
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [f,hab.ne.symm,nac.symm,hd.symm,hab,hac,had,hc,h2]

/-- At most two distinct neighbors at each vertex. -/
private def Thin (G : SimpleGraph V) := ∀ v x y z, G.Adj v x → G.Adj v y → G.Adj v z →
    x = y ∨ x = z ∨ y = z

/-- A cyclic enumeration of all vertices identifies the graph with the five-cycle. -/
def IsPentagon (G : SimpleGraph V) : Prop := Nonempty (cycleGraph 5 ≃g G)

private lemma pentagon (G : SimpleGraph V) (conn : G.Preconnected) (thin : Thin G)
    (a b c d e : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e) :
    IsPentagon G := by
  classical
  let v : Fin 5 → V := ![a,b,c,d,e]
  have members (x : V) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
    refine closed_walk (fun w => w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e) ?_ (conn a x).some (Or.inl rfl)
    intro x y hx h
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · have := thin _ _ _ _ ab ea.symm h; tauto
    · have := thin _ _ _ _ ab.symm bc h; tauto
    · have := thin _ _ _ _ bc.symm cd h; tauto
    · have := thin _ _ _ _ cd.symm de h; tauto
    · have := thin _ _ _ _ de.symm ea h; tauto
  have inj : Function.Injective v := by
    intro i j h
    have := ab.ne; have := bc.ne; have := cd.ne; have := de.ne; have := ea.ne
    fin_cases i <;> fin_cases j <;> simp [v] at h ⊢ <;> grind
  have sur : Function.Surjective v := by
    intro x
    rcases members x with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  have next : ∀ i : Fin 5, G.Adj (v i) (v (i+1)) := by
    intro i
    fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ea
  have iso : ∀ i j : Fin 5, G.Adj (v i) (v j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    have prev : G.Adj (v i) (v (i-1)) := by simpa using (next (i-1)).symm
    have ne : v (i+1) ≠ v (i-1) := by
      intro h
      have := inj h
      fin_cases i <;> contradiction
    change G.Adj (v i) (v j) ↔ j ∈ (cycleGraph (3+2)).neighborSet i
    rw [cycleGraph_neighborSet]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases thin _ _ _ _ (next i) prev h with hh|hh|hh
      · contradiction
      · exact Or.inr (inj hh).symm
      · exact Or.inl (inj hh).symm
    · rintro (rfl|rfl)
      · exact prev
      · exact next _
  exact ⟨{ toEquiv := Equiv.ofBijective v ⟨inj,sur⟩, map_rel_iff' := @iso }⟩

private lemma boundary {G : SimpleGraph V} (conn : G.Preconnected) (large : Finset V)
    (s : Finset V) (size : s.card < large.card) {o : V} (ho : o ∈ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  classical
  by_contra! h
  have hc : ∀ ⦃x y⦄, x ∈ s → G.Adj x y → y ∈ s := by
    intro x y hx he
    by_contra hy
    exact h x hx y hy he
  have cover : large ⊆ s := fun x _ => closed_walk (· ∈ s) hc (conn o x).some ho
  exact Nat.not_le_of_lt size (Finset.card_le_card cover)

private lemma four_path {G : SimpleGraph V} (conn : G.Preconnected) (thin : Thin G)
    (large : Finset V) (size : 5 ≤ large.card) (a b c d : V)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) : HasFourRetraction G ∨ IsPentagon G := by
  classical
  have four : ({a,b,c,d} : Finset V).card = 4 := by simp [ab.ne,ac,ad,bc.ne,bd,cd.ne]
  obtain ⟨x,hx,y,hy,xy⟩ := boundary conn large {a,b,c,d} (by omega)
    (show a ∈ ({a,b,c,d} : Finset V) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have nad : ¬G.Adj a d := by
    intro h
    rcases hx with rfl|rfl|rfl|rfl
    · have := thin _ _ _ _ ab h xy; grind
    · have := thin _ _ _ _ ab.symm bc xy; grind
    · have := thin _ _ _ _ bc.symm cd xy; grind
    · have := thin _ _ _ _ cd.symm h.symm xy; grind
  have nac : ¬G.Adj a c := by
    intro h
    have := thin _ _ _ _ bc.symm cd h.symm
    grind [SimpleGraph.irrefl]
  by_cases h : TwoStep G a d
  · obtain ⟨e,ae,ed⟩ := h
    have be : b ≠ e := by
      rintro rfl
      have := thin _ _ _ _ ab.symm bc ed
      grind [SimpleGraph.irrefl]
    have ce : c ≠ e := fun he => nac (he ▸ ae)
    exact Or.inr (pentagon G conn thin a b c d e ab bc cd ed.symm ae.symm ac ad bd be ce)
  · exact Or.inl (long_path G a b c d ab bc cd nac nad ad h)

private lemma connected_case {G : SimpleGraph V} (conn : G.Preconnected) (thin : Thin G)
    (large : Finset V) (size : 5 ≤ large.card) {b a c : V}
    (ba : G.Adj b a) (bc : G.Adj b c) (ac : a ≠ c) : HasFourRetraction G ∨ IsPentagon G := by
  classical
  have three : ({a,b,c} : Finset V).card = 3 := by simp [ba.ne.symm,bc.ne,ac]
  obtain ⟨x,hx,y,hy,xy⟩ := boundary conn large {a,b,c} (by omega)
    (show a ∈ ({a,b,c} : Finset V) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl
  · exact four_path conn thin large size y x b c xy.symm ba.symm bc (by tauto) (by tauto) ac
  · have := thin _ _ _ _ ba bc xy
    grind
  · exact four_path conn thin large size a b x y ba.symm bc xy ac (by grind) (by grind)

/-- The only digital image with more than four vertices that omits four
from its fixed-point spectrum is the five-cycle. The finite subset in the
hypothesis is the size condition, so infinite images are included. -/
theorem four_retraction_or_pentagon (G : SimpleGraph V) (large : Finset V) (size : 5 ≤ large.card) :
    HasFourRetraction G ∨ IsPentagon G := by
  classical
  by_cases ht : Thin G
  · by_cases pair : ∃ b a c, G.Adj b a ∧ G.Adj b c ∧ a ≠ c
    · obtain ⟨b,a,c,ba,bc,ac⟩ := pair
      by_cases conn : G.Preconnected
      · exact connected_case conn ht large size ba bc ac
      · have ho : ∃ o, ¬G.Reachable b o := by
          by_contra! h
          exact conn (fun x y => (h x).symm.trans (h y))
        obtain ⟨o,ho⟩ := ho
        exact Or.inl (split_component G b a c o ba bc ac ho)
    · have deg : ∀ a b c, G.Adj a b → G.Adj a c → b = c := by
        intro a b c h₁ h₂
        by_contra ne
        exact pair ⟨a,b,c,h₁,h₂,ne⟩
      obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (show 4 ≤ large.card by omega)
      exact Or.inl (matching G deg s hs)
  · unfold Thin at ht
    push_neg at ht
    obtain ⟨a,b,c,d,ab,ac,ad,nbc,nbd,ncd⟩ := ht
    exact Or.inl (star G a b c d ab ac ad nbc nbd ncd)

theorem four_or_pentagon (G : SimpleGraph V) (large : Finset V) (size : 5 ≤ large.card) :
    HasFour G ∨ IsPentagon G :=
  (four_retraction_or_pentagon G large size).imp_left HasFourRetraction.hasFour

private theorem five_no_four (f : Fin 5 → Fin 5) (hf : ContinuousMap (cycleGraph 5) f) :
    (Finset.univ.filter (fun x => f x = x)).card ≠ 4 := by
  -- With four fixed vertices there is a unique moved one. One of its two
  -- neighbors would then cease to be adjacent to its image.
  classical
  intro hc
  let s := Finset.univ.filter fun x => f x ≠ x
  have one : s.card = 1 := by
    have hu := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin 5)))
      (p := fun x => f x = x)
    change _ + s.card = _ at hu
    simp at hu
    omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp one
  have hx' : f x ≠ x := by
    have : x ∈ s := hx ▸ Finset.mem_singleton_self _
    simpa [s] using this
  have witness : ∀ i j : Fin 5, i ≠ j → ∃ k, (cycleGraph 5).Adj i k ∧
      k ≠ i ∧ j ≠ k ∧ ¬(cycleGraph 5).Adj j k := by decide
  obtain ⟨k,ik,ki,jk,njk⟩ := witness x (f x) hx'.symm
  have hk : f k = k := by
    by_contra h
    have : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [hx,Finset.mem_singleton] at this
    contradiction
  rcases hf ik with h|h
  · exact jk (h.trans hk)
  · exact njk (hk ▸ h)

theorem pentagon_omits_four {G : SimpleGraph V} (h : IsPentagon G) : ¬ HasFour G := by
  classical
  obtain ⟨e⟩ := h
  rintro ⟨s,f,hs,hf,fixes⟩
  let g (i : Fin 5) := e.symm (f (e i))
  have hg : ContinuousMap (cycleGraph 5) g := by
    intro i j h
    rcases hf (e.map_rel_iff.mpr h) with h|h
    · exact Or.inl (congrArg e.symm h)
    · exact Or.inr (e.symm.map_rel_iff.mpr h)
  apply five_no_four g hg
  have he : (Finset.univ.filter (fun x => g x = x)) = s.map e.symm.toEquiv.toEmbedding := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.toEmbedding_apply]
    change e.symm (f (e x)) = x ↔ ∃ a ∈ s, e.symm a = x
    constructor
    · intro h
      have hh : f (e x) = e x := by simpa using congrArg e h
      exact ⟨e x,(fixes _).mp hh, e.symm_apply_apply x⟩
    · rintro ⟨a,ha,he⟩
      have hh : a = e x := by simpa using congrArg e he
      rw [← hh, (fixes a).mpr ha, he]
  rw [he,Finset.card_map,hs]

theorem classification (G : SimpleGraph V) (large : Finset V) (size : 5 ≤ large.card) :
    ¬HasFour G ↔ IsPentagon G := by
  exact ⟨fun h => (four_or_pentagon G large size).resolve_left h, pentagon_omits_four⟩

theorem retraction_classification (G : SimpleGraph V) (large : Finset V)
    (size : 5 ≤ large.card) : ¬HasFourRetraction G ↔ IsPentagon G :=
  ⟨fun h => (four_retraction_or_pentagon G large size).resolve_left h,
    fun hp hr => pentagon_omits_four hp hr.hasFour⟩

end MOResearchNotes.DigitalFixedPoints
