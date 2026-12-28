import BrownianGeometry.Rim
import BrownianGeometry.SupportJordan
import BrownianGeometry.Bands

/-!
Two disjoint crossings have their endpoints in the same order on the
two open semicircles. Take the part above the bottom crossing and below
the top crossing. Its closure misses both poles and its interior frontier
is carried by these two crossings.
-/

open Filter MeasureTheory Set Metric Topology
namespace BrownianGeometry
namespace Jordan
noncomputable section

variable {e : ℂ ≃ₜ ℂ}
abbrev Crossing (e : ℂ ≃ₜ ℂ) := Bridge (region e) (leftArc e) (rightArc e)

private theorem inner {z : ℂ} (hz : z ∈ region e) : ‖e z‖ < 1 := by
  simpa [region] using hz

private theorem rim {z : ℂ} (hz : z ∈ frontier (region e)) : ‖e z‖ = 1 :=
  (frontier_iff e).mp hz

private theorem outer {z : ℂ} (hz : z ∈ closure (region e)) : ‖e z‖ ≤ 1 :=
  closure_minimal (s := region e) (t := {x | ‖e x‖ ≤ 1}) (fun _ hx => (inner hx).le)
    (isClosed_le e.continuous.norm continuous_const) hz

private def track (a : Crossing e) := range a.crosses.somePath

variable {a b d : Crossing e}

private theorem track_closed (a : Crossing e) : IsClosed (track a) :=
  (isCompact_range a.crosses.somePath.continuous).isClosed

private theorem endpoints {x : ℂ} (hx : x ∈ track a) :
    x = a.left ∨ x = a.right ∨ x ∈ a.body := by
  obtain ⟨t,rfl⟩ := hx
  exact a.crosses.somePath_mem t

private theorem closed_track {x : ℂ} (hx : x ∈ track a) : x ∈ closure (region e) := by
  rcases endpoints hx with rfl|rfl|hi
  · exact a.onLeft.1.1
  · exact a.onRight.1.1
  · exact subset_closure (a.inside hi)

private theorem sides_ne (a b : Crossing e) : a.left ≠ b.right :=
  fun h => (a.onLeft.2.trans b.onRight.2).ne (congrArg (fun z => (e z).re) h)

private theorem track_apart (h : a.Apart b) : Disjoint (track a) (track b) := by
  rw [Set.disjoint_left]
  intro x xa xb
  rcases endpoints xa with rfl | rfl | ha <;> rcases endpoints xb with eq|eq|hb
  · exact h.1 eq
  · exact sides_ne a b eq
  · exact (inner (b.inside hb)).ne (rim a.onLeft.1)
  · exact sides_ne b a eq.symm
  · exact h.2.1 eq
  · exact (inner (b.inside hb)).ne (rim a.onRight.1)
  · exact (inner (a.inside ha)).ne (eq.symm ▸ rim b.onLeft.1)
  · exact (inner (a.inside ha)).ne (eq.symm ▸ rim b.onRight.1)
  · exact Set.disjoint_left.mp h.2.2 ha hb

private theorem in_body {x : ℂ} (hx : x ∈ region e) (ht : x ∈ track a) : x ∈ a.body := by
  rcases endpoints ht with rfl|rfl|ha
  · exact ((inner hx).ne (rim a.onLeft.1)).elim
  · exact ((inner hx).ne (rim a.onRight.1)).elim
  · exact ha

private def free (a : Crossing e) := closure (region e) \ track a

private theorem avoid (h : a.Apart b) : track b ⊆ free a :=
  fun _ hb => ⟨closed_track hb, fun ha => Set.disjoint_left.mp (track_apart h) ha hb⟩

private structure Side (a : Crossing e) where
  test : free a → Prop
  localTest : IsLocallyConstant test
  rimTest : ∀ x : free a, ‖e x‖ = 1 →
    (test x ↔ Rim.above (e a.left) (e a.right) (e x))

private theorem side_exists (a : Crossing e) : Nonempty (Side a) := by
  let γ := a.crosses.somePath
  have bnd : ∀ t, dist (e (γ t)) 0 ≤ 1 := fun t => by
    rw [dist_zero_right];exact outer (closed_track (a := a) ⟨t,rfl⟩)
  have l : dist (e (γ 0)) 0 = 1 := by rw [γ.source,dist_zero_right,rim a.onLeft.1]
  have r : dist (e (γ 1)) 0 = 1 := by rw [γ.target,dist_zero_right,rim a.onRight.1]
  have ne : e (γ 1) ≠ e (γ 0) := by
    rw [γ.source,γ.target];exact e.injective.ne (sides_ne a a).symm
  obtain ⟨t,ct,edge⟩ := Tube.chord_side (fun u => e (γ u))
    (e.continuous.comp γ.continuous) bnd l r ne (fun x : free a => e x)
    (e.continuous.comp continuous_subtype_val)
    (fun x => by rw [dist_zero_right];exact outer x.property.1)
    (fun u x eq => x.property.2 ⟨u,e.injective eq⟩)
  refine ⟨⟨t,ct,fun x hx => ?_⟩⟩
  have ans := edge x (by rwa [dist_zero_right])
  rw [γ.source,γ.target] at ans
  exact Iff.of_eq ans


private theorem on_left (s : Side a) (ab : a.Apart b) :
    s.test ⟨b.left,avoid ab ⟨0,b.crosses.somePath.source⟩⟩ ↔
      position e a.left < position e b.left :=
  (s.rimTest _ (rim b.onLeft.1)).trans
    (Rim.on_left (rim a.onLeft.1) a.onLeft.2 (rim a.onRight.1) a.onRight.2
      (rim b.onLeft.1) b.onLeft.2 (e.injective.ne ab.1))

theorem aligned (e : ℂ ≃ₜ ℂ) :
    Aligned (region e) (leftArc e) (rightArc e) (position e) := by
  intro a b ab
  obtain ⟨s⟩ := side_exists a
  let γ := b.crosses.somePath
  let g (t : unitInterval) : free a := ⟨γ t,avoid ab ⟨t,rfl⟩⟩
  have ct : Continuous g := γ.continuous.subtype_mk _
  have lt : (s.test (g 0) ↔ position e a.left < position e b.left) := by
    have eq : g 0 = ⟨b.left,avoid ab ⟨0,γ.source⟩⟩ := Subtype.ext γ.source
    rw [eq]; exact on_left s ab
  have rt : (s.test (g 1) ↔ position e a.right < position e b.right) := by
    have eq : g 1 = ⟨b.right,avoid ab ⟨1,γ.target⟩⟩ := Subtype.ext γ.target
    rw [eq]
    exact (s.rimTest _ (rim b.onRight.1)).trans
      (Rim.on_right (rim a.onLeft.1) a.onLeft.2 (rim a.onRight.1) a.onRight.2
        (rim b.onRight.1) b.onRight.2)
  exact lt.symm.trans ((Iff.of_eq
    ((s.localTest.comp_continuous ct).apply_eq_of_preconnectedSpace 0 1)).trans rt)

private def patch (s : Side a) (P : Prop) : Set ℂ :=
  {x | ∃ h : x ∈ free a, s.test ⟨x,h⟩ = P}

private theorem stable (s : Side a) {P : Prop} {x : ℂ} (hx : x ∈ patch s P) :
    ∀ᶠ y in 𝓝 x, y ∈ closure (region e) → y ∈ patch s P := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨U,op,eq⟩ := isOpen_induced_iff.mp
    (s.localTest.isOpen_fiber (s.test ⟨x,h⟩))
  have mem : x ∈ U := by
    change (⟨x,h⟩ : free a) ∈ (Subtype.val ⁻¹' U)
    rw [eq];exact rfl
  filter_upwards [op.mem_nhds mem,(track_closed a).isOpen_compl.mem_nhds h.2] with y hy h'
  intro cl
  refine ⟨⟨cl,h'⟩,?_⟩
  exact show (⟨y,cl,h'⟩ : free a) ∈ {z | s.test z = s.test ⟨x,h⟩} from
    (eq ▸ (show (⟨y,cl,h'⟩ : free a) ∈ (Subtype.val ⁻¹' U) from hy))

private theorem pass_limit (s : Side a) {P : Prop} {R : Set ℂ} {x : ℂ}
    (sub : R ⊆ patch s P) (hx : x ∈ closure R) (off : x ∈ free a) : s.test ⟨x,off⟩ = P := by
  obtain ⟨y,hy,end'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
    (stable s (P := s.test ⟨x,off⟩) (x := x) ⟨off,rfl⟩)).exists
  obtain ⟨free',eq⟩ := sub hy
  exact (end' free'.1).choose_spec.symm.trans eq


private theorem starts_inside (b : Crossing e) {P : ℂ → Prop}
    (near : ∀ᶠ y in 𝓝 b.left, y ∈ closure (region e) → P y) :
    ∃ x ∈ b.body, P x := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp near
  have far := dist_pos.mpr (sides_ne b b).symm
  let δ := min r (dist b.right b.left) / 2
  have low : 0 < δ := half_pos (lt_min pos far)
  have sm : δ < min r (dist b.right b.left) := half_lt_self (lt_min pos far)
  have h : IsPreconnected (track b) := isPreconnected_range b.crosses.somePath.continuous
  have interval := h.intermediate_value (show b.left ∈ track b from ⟨0,b.crosses.somePath.source⟩)
    (show b.right ∈ track b from ⟨1,b.crosses.somePath.target⟩)
    (f := fun z => dist z b.left) (continuous_id.dist continuous_const).continuousOn
  obtain ⟨x,hx,eq⟩ := interval (show δ ∈ Icc (dist b.left b.left) (dist b.right b.left)
    from ⟨by simpa using low.le,(lt_min_iff.mp sm).2.le⟩)
  change dist x b.left = δ at eq
  have mem : x ∈ ball b.left r := eq.trans_lt (lt_min_iff.mp sm).1
  refine ⟨x,?_,sub mem (closed_track hx)⟩
  rcases endpoints hx with rfl|rfl|hi
  · rw [dist_self] at eq; exact (low.ne eq).elim
  · exact ((lt_min_iff.mp sm).2.ne' eq).elim
  · exact hi

private theorem pole_free (a : Crossing e) {x : ℂ} (fr : x ∈ frontier (region e))
    (eq : (e x).re = 0) : x ∈ free a := by
  refine ⟨fr.1,fun ht => ?_⟩
  rcases endpoints ht with rfl|rfl|hi
  · exact a.onLeft.2.ne eq
  · exact a.onRight.2.ne' eq
  · exact (inner (a.inside hi)).ne (rim fr)


theorem separates (e : ℂ ≃ₜ ℂ) :
    Separates (region e) (leftArc e) (rightArc e) (position e) := by
  intro a b d ab _ bd lo hi
  obtain ⟨s⟩ := side_exists a
  obtain ⟨t⟩ := side_exists d
  let R := (region e) ∩ (patch s True ∩ patch t False)
  have op : IsOpen R := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [(isOpen_region e).mem_nhds hx.1, stable s hx.2.1, stable t hx.2.2]
      with y hy hs ht
    exact ⟨hy,hs (subset_closure hy),ht (subset_closure hy)⟩
  have sub : R ⊆ region e := fun _ hx => hx.1
  have up : R ⊆ patch s True := fun _ hx => hx.2.1
  have down : R ⊆ patch t False := fun _ hx => hx.2.2
  refine ⟨R,op,((bounded_region e).subset sub).isCompact_closure,?_,?_,?_⟩
  · intro x hx
    by_cases inside : x ∈ region e
    · exact .inl inside
    have fr : x ∈ frontier (region e) := by
      rw [(isOpen_region e).frontier_eq]; exact ⟨closure_mono sub hx,inside⟩
    rcases lt_trichotomy (e x).re 0 with l|eq|r
    · exact .inr (.inl ⟨fr,l⟩)
    · exfalso
      rcases Rim.poles (rim fr) eq with top|bot
      · have no := pass_limit t down hx (pole_free d fr eq)
        have side := t.rimTest ⟨x,pole_free d fr eq⟩ (rim fr)
        rw [no,top] at side
        exact side.mpr (Rim.north (rim d.onLeft.1) d.onLeft.2 (rim d.onRight.1) d.onRight.2)
      · have yes := pass_limit s up hx (pole_free a fr eq)
        have side := s.rimTest ⟨x,pole_free a fr eq⟩ (rim fr)
        rw [yes,bot] at side
        exact Rim.south (rim a.onLeft.1) a.onLeft.2 (rim a.onRight.1) a.onRight.2 (side.mp trivial)
    · exact .inr (.inr ⟨fr,r⟩)
  · rintro x ⟨fr,hx⟩
    by_cases ha : x ∈ track a
    · exact .inl (in_body hx ha)
    by_cases hd : x ∈ track d
    · exact .inr (in_body hx hd)
    rw [op.frontier_eq] at fr
    exact (fr.2 ⟨hx,⟨_,pass_limit s up fr.1 ⟨subset_closure hx,ha⟩⟩,
      ⟨_,pass_limit t down fr.1 ⟨subset_closure hx,hd⟩⟩⟩).elim
  · have u : b.left ∈ patch s True := ⟨_,eq_true ((on_left s ab).mpr lo)⟩
    have v : b.left ∈ patch t False :=
      ⟨_,eq_false (fun h => hi.not_gt ((on_left t bd.symm).mp h))⟩
    obtain ⟨x,hx,hs,ht⟩ := starts_inside b (P := fun y => y ∈ patch s True ∧ y ∈ patch t False)
      (by filter_upwards [stable s u,stable t v] with y us vs; exact fun h => ⟨us h,vs h⟩)
    exact ⟨x,⟨b.inside hx,hs,ht⟩,hx⟩


end
end Jordan
end BrownianGeometry
