import MOResearchNotes.CompactTurningHull
import MOResearchNotes.TurningHull

/-! The derivative of the angular area integral, expressed in the Cartesian
chords spanning the complementary arcs of one full turn. -/
namespace MOResearchNotes.TurningGapLengths
open Filter Set Topology MeasureTheory
open MOResearchNotes.CompactTurningHull MOResearchNotes.TurningHull MOResearchNotes.TurningCyclicPolygon
open scoped BigOperators Classical

/-- Arclength in angular coordinates, with the origin placed at a vertex. -/
noncomputable abbrev arcMeasure : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))

/-- The nonempty complementary intervals over one period, in any indexing. -/
structure Gaps (E : AngularSet) (ι : Type*) where
  left : ι → ℝ
  right : ι → ℝ
  ordered : ∀ i, left i < right i
  left_mem : ∀ i, left i ∈ E.carrier
  right_mem : ∀ i, right i ∈ E.carrier
  disjoint : Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j)))
  cover : (⋃ i, Ioo (left i) (right i)) = Icc 0 (2*Real.pi) \ E.carrier

theorem gap_on_interval {E : AngularSet} {ι : Type*} (G : Gaps E ι) (i : ι)
    {x : ℝ} (hx : x ∈ Ioo (G.left i) (G.right i)) : gap E x = x-G.left i := by
  have H := last_mem E x
  have low := before_last E (G.left_mem i) hx.1.le
  have high : last E x ≤ G.left i := by
    by_contra! h
    have mem : last E x ∈ ⋃ j, Ioo (G.left j) (G.right j) :=
      mem_iUnion.mpr ⟨i,h,lt_of_le_of_lt H.2 hx.2⟩
    rw [G.cover] at mem
    exact mem.2 H.1
  unfold gap
  rw [le_antisymm high low]

theorem sine_integral_on_gap {E : AngularSet} {ι : Type*} (G : Gaps E ι) (i : ι) :
    (∫ x in Ioo (G.left i) (G.right i), Real.sin (gap E x)) =
      1-Real.cos (G.right i-G.left i) := by
  calc _ = ∫ x in Ioo (G.left i) (G.right i), Real.sin (x-G.left i) :=
             setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [gap_on_interval G i hx])
       _ = ∫ x in G.left i..G.right i, Real.sin (x-G.left i) := by
             rw [intervalIntegral.integral_of_le (G.ordered i).le,integral_Ioc_eq_integral_Ioo]
       _ = _ := by rw [intervalIntegral.integral_comp_sub_right Real.sin];simp

/-- The infinite sum is genuinely summable, with the angular variation
integral as its sum. -/
theorem sum_gap_variations {E : AngularSet} {ι : Type*} [Countable ι] (G : Gaps E ι) :
    HasSum (fun i => 1-Real.cos (G.right i-G.left i)) (variationIntegral E arcMeasure) := by
  let I := Icc 0 (2*Real.pi)
  let V := I ∩ E.carrier
  let f := fun x => Real.sin (gap E x)
  have hI : IntegrableOn f I volume := int_sin (gap E) (gap_meas E) arcMeasure
  have hsub : (⋃ j, Ioo (G.left j) (G.right j)) ⊆ I := by
    rw [G.cover];exact diff_subset
  have hs := hasSum_integral_iUnion (μ := volume) (fun j : ι => measurableSet_Ioo (a := G.left j) (b := G.right j))
      G.disjoint (hI.mono_set hsub)
  have hzero : (∫ x in V, f x) = 0 := by
    calc _ = ∫ _ in V, (0:ℝ) := setIntegral_congr_fun (measurableSet_Icc.inter E.closed.measurableSet)
          (fun x hx => by simp [f,(gap_zero E x).mpr hx.2])
         _ = _ := by simp
  have hcompl : I \ V = ⋃ i, Ioo (G.left i) (G.right i) := by rw [G.cover]; dsimp [I,V]; ext; simp only [mem_diff,mem_inter_iff];tauto
  have hi := integral_diff (measurableSet_Icc.inter E.closed.measurableSet) hI (inter_subset_left : V⊆I)
  rw [hcompl,hzero,sub_zero] at hi
  change HasSum _ (∫ x in I, f x)
  rw [←hi]
  convert hs using 1
  ext i
  exact (sine_integral_on_gap G i).symm

theorem variation_eq_chords {E : AngularSet} {ι : Type*} [Countable ι] (G : Gaps E ι) (R : ℝ) :
    R^2/2*variationIntegral E arcMeasure =
      (∑' i, sqDistance (vertex R (G.left i)) (vertex R (G.right i)))/4 := by
  have h := (sum_gap_variations G).mul_left (2*R^2)
  have hch (i : ι) : sqDistance (vertex R (G.left i)) (vertex R (G.right i)) =
        2*R^2*(1-Real.cos (G.right i-G.left i)) := by
    have h := chord_coordinates R (G.left i) (G.right i-G.left i)
    rw [show G.left i+(G.right i-G.left i)=G.right i by ring] at h
    exact h
  simp_rw [hch]
  rw [h.tsum_eq]
  ring

/-- Differentiating the compact expansion requires only a finite measure. -/
theorem area_derivative (E : AngularSet) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    HasDerivWithinAt (fun t => areaIntegral (turned E t) μ) (variationIntegral E μ) (Ioi 0) 0 := by
  let A := fun t => areaIntegral (turned E t) μ
  let B := fun t => areaIntegral E μ*Real.cos t + variationIntegral E μ*Real.sin t +
      μ.real E.carrier*(1-Real.cos t)
  have hB : HasDerivAt B (variationIntegral E μ) 0 := by
    have hd := (((Real.hasDerivAt_cos 0).const_mul (areaIntegral E μ)).add
      ((Real.hasDerivAt_sin 0).const_mul (variationIntegral E μ))).add
      (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (Real.hasDerivAt_cos 0)).const_mul (μ.real E.carrier))
    simpa [B] using hd
  have hA₀ : A 0 = B 0 := by
    simp [A,B,areaIntegral,gap_turned]
  have hrem : Tendsto (fun t : ℝ => (A t-B t)/t^2) (𝓝[>] 0) (𝓝 0) := by
    apply (compact_expansion E μ).congr
    intro t;dsimp [A,B];ring
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (lt_irrefl (0:ℝ))).mp hB.hasDerivWithinAt
  have he := hsl.add (hrem.mul hid)
  rw [zero_mul,add_zero] at he
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mpr
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change slope B 0 t+(A t-B t)/t^2*t=slope A 0 t
  rw [slope_def_field,slope_def_field,sub_zero,hA₀]
  field_simp [ne_of_gt (show 0<t from ht)]
  ring

theorem compact_chord_derivative {E : AngularSet} {ι : Type*} [Countable ι] (G : Gaps E ι) (R : ℝ) :
    HasDerivWithinAt (fun t => R^2/2*areaIntegral (turned E t) arcMeasure)
      ((∑' i, sqDistance (vertex R (G.left i)) (vertex R (G.right i)))/4) (Ioi 0) 0 := by
  rw [←variation_eq_chords G R]
  exact (area_derivative E arcMeasure).const_mul _

theorem countable_expansion (E : AngularSet) (h : E.carrier.Countable) :
    Tendsto (fun t : ℝ => (areaIntegral (turned E t) arcMeasure-areaIntegral E arcMeasure*Real.cos t-
      variationIntegral E arcMeasure*Real.sin t)/t^2) (𝓝[>] 0) (𝓝 0) :=
  null_vertex_expansion E arcMeasure (h.measure_zero _)

/-- The gap set is intrinsic to the lift. The endpoints 0 and 2π may
coincide on the circle, including the case of a one-point polygon. -/
def gapPairs (E : AngularSet) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 2*Real.pi ∧ z.1 ∈ E.carrier ∧
    z.2 ∈ E.carrier ∧ Disjoint (Ioo z.1 z.2) E.carrier}

private theorem unique_endpoints {E : AngularSet} {z : ℝ × ℝ} (hz : z ∈ gapPairs E)
    {x : ℝ} (hx : x ∈ Ioo z.1 z.2) :
    last E x=z.1 ∧ sInf (E.carrier ∩ Ici x)=z.2 := by
  obtain ⟨_,_,_,hl,hr,hdis⟩ := hz
  have H := last_mem E x
  constructor
  · apply le_antisymm _ (before_last E hl hx.1.le)
    by_contra! h
    exact Set.disjoint_left.mp hdis (show last E x ∈ Ioo z.1 z.2 from ⟨h,lt_of_le_of_lt H.2 hx.2⟩) H.1
  · apply le_antisymm (csInf_le (show BddBelow (E.carrier ∩ Ici x) from ⟨x,fun _ h => h.2⟩)
        (show z.2 ∈ E.carrier ∩ Ici x from ⟨hr,hx.2.le⟩))
    apply le_csInf (show (E.carrier ∩ Ici x).Nonempty from ⟨z.2,hr,hx.2.le⟩)
    intro w hw
    by_contra! h
    exact Set.disjoint_left.mp hdis (show w ∈ Ioo z.1 z.2 from ⟨lt_of_lt_of_le hx.1 hw.2,h⟩) hw.1

private theorem gaps_disjoint (E : AngularSet) :
    (gapPairs E).PairwiseDisjoint (fun z => Ioo z.1 z.2) := by
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have U := unique_endpoints hu hx
  have V := unique_endpoints hv hy
  exact hne (Prod.ext (U.1.symm.trans V.1) (U.2.symm.trans V.2))

instance countable_gapPairs (E : AngularSet) : Countable (gapPairs E) :=
  ((gaps_disjoint E).countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ hz => Set.nonempty_Ioo.mpr hz.2.1)).to_subtype

/-- Construction of the complementary intervals of a closed set, cutting
the angular period at a point of the set. -/
noncomputable def canonicalGaps (E : AngularSet) (h₀ : 0 ∈ E.carrier)
    (hπ : 2*Real.pi ∈ E.carrier) : Gaps E (gapPairs E) where
  left i := i.val.1
  right i := i.val.2
  ordered i := i.property.2.1
  left_mem i := i.property.2.2.2.1
  right_mem i := i.property.2.2.2.2.1
  disjoint := fun i j h => gaps_disjoint E i.property j.property (fun e => h (Subtype.ext e))
  cover := by
    ext x
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      have ⟨h0,_,hπ',_,_,hd⟩ := z.property
      exact ⟨⟨h0.trans hz.1.le,hz.2.le.trans hπ'⟩,Set.disjoint_left.mp hd hz⟩
    · rintro ⟨hx,hnot⟩
      let l := last E x
      let r := sInf (E.carrier ∩ Ici x)
      have L := last_mem E x
      have non : (E.carrier ∩ Ici x).Nonempty := ⟨2*Real.pi,hπ,hx.2⟩
      have bdd : BddBelow (E.carrier ∩ Ici x) := ⟨x,fun _ h => h.2⟩
      have R : r ∈ E.carrier ∩ Ici x := (E.closed.inter isClosed_Ici).csInf_mem non bdd
      have lx : l<x := lt_of_le_of_ne L.2 (fun e => hnot (e ▸ L.1))
      have xr : x<r := lt_of_le_of_ne R.2 (fun e => hnot (e ▸ R.1))
      have hg : (l,r) ∈ gapPairs E := by
        refine ⟨before_last E h₀ hx.1,lx.trans xr,csInf_le bdd ⟨hπ,hx.2⟩,L.1,R.1,Set.disjoint_left.mpr ?_⟩
        intro y hy he
        rcases le_total y x with h|h
        · exact hy.1.not_ge (before_last E he h)
        · exact hy.2.not_ge (csInf_le bdd ⟨he,h⟩)
      exact mem_iUnion.mpr ⟨⟨(l,r),hg⟩,lx,xr⟩

theorem canonical_derivative (E : AngularSet) (h₀ : 0 ∈ E.carrier) (hπ : 2*Real.pi ∈ E.carrier)
    (R : ℝ) :
    HasDerivWithinAt (fun t => R^2/2*areaIntegral (turned E t) arcMeasure)
      ((∑' i : gapPairs E, sqDistance (vertex R i.val.1) (vertex R i.val.2))/4) (Ioi 0) 0 :=
  compact_chord_derivative (canonicalGaps E h₀ hπ) R

private theorem second_sine :
    Tendsto (fun t : ℝ => (Real.sin t-t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun t : ℝ => t/4) _ (𝓝 0) by simpa using hid.div_const 4)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have htpos : 0<t := ht
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos htpos),
    abs_of_nonpos (sub_nonpos.mpr (Real.sin_le htpos.le)),div_le_iff₀ (sq_pos_of_pos htpos)]
  linarith [Real.sin_gt_sub_cube htpos ht'.le]

private theorem second_cosine :
    Tendsto (fun t : ℝ => (Real.cos t-(1-t^2/2))/t^2) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun t : ℝ => t^2*(5/96)) _ (𝓝 0) by simpa using (hid.pow 2).mul_const (5/96))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have htpos : 0<t := ht
  have hc := Real.cos_bound (x := t) (by rw [abs_of_pos htpos]; exact ht'.le)
  rw [abs_of_pos htpos] at hc
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos htpos),div_le_iff₀ (sq_pos_of_pos htpos)]
  nlinarith only [hc]

/-- Recover the angular mass on the set itself from the quadratic coefficient
after removing its first-order area variation. -/
theorem quadratic_coefficient (E : AngularSet) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun t : ℝ => 2*(areaIntegral (turned E t) μ-areaIntegral E μ-variationIntegral E μ*t)/t^2)
      (𝓝[>] 0) (𝓝 (μ.real E.carrier-areaIntegral E μ)) := by
  let A := areaIntegral E μ
  let D := variationIntegral E μ
  let M := μ.real E.carrier
  have he := ((((compact_expansion E μ).const_mul 2).add (second_sine.const_mul (2*D))).add
    (second_cosine.const_mul (2*(A-M)))).add_const (M-A)
  simp only [mul_zero,add_zero,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp [A,D,M]
  field_simp [ne_of_gt (show 0<t from ht)]
  ring

/-- The trigonometric area formula with its squared-chord coefficient for
the countable case of the original question. -/
theorem countable_chord_expansion (E : AngularSet) (hc : E.carrier.Countable)
    (h₀ : 0 ∈ E.carrier) (hπ : 2*Real.pi ∈ E.carrier) (R : ℝ) :
    Tendsto (fun t : ℝ => (R^2/2*areaIntegral (turned E t) arcMeasure-
      (R^2/2*areaIntegral E arcMeasure)*Real.cos t-
      (∑' i : gapPairs E, sqDistance (vertex R i.val.1) (vertex R i.val.2))/4*Real.sin t)/t^2)
      (𝓝[>] 0) (𝓝 0) := by
  have H := (countable_expansion E hc).const_mul (R^2/2)
  rw [mul_zero] at H
  have coeff := variation_eq_chords (canonicalGaps E h₀ hπ) R
  change _ = (∑' i : gapPairs E, sqDistance (vertex R i.val.1) (vertex R i.val.2))/4 at coeff
  rw [←coeff]
  apply H.congr
  intro t
  ring

end MOResearchNotes.TurningGapLengths
