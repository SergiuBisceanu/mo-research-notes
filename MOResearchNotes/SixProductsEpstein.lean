import Mathlib
import MOResearchNotes.SixProductsGroups

/-! Lattice-point growth and the geometric constant of the Epstein series of
an individual positive binary Hermitian form over the Eisenstein integers. -/

noncomputable section

namespace MOResearchNotes.SixProducts.Epstein

open MeasureTheory Metric Set Filter
open scoped Topology Pointwise Matrix

abbrev R4 := Fin 4 → ℝ
abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def ball4 : Set R4 := WithLp.toLp 2 ⁻¹' closedBall (0 : E4) 1

private theorem volume_ball4 : volume ball4 = ENNReal.ofReal (Real.pi^2/2) := by
  rw [ball4, (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet]
  have h := InnerProductSpace.volume_closedBall_of_dim_even (E := E4) (k := 2) (by simp) (0 : E4) 1
  simpa using h

/-- In the basis 1,ω, the off-diagonal entry is p−qω. The diagonal block
entries of the square-completing real map are s,s√3/2,t,t√3/2. -/
def squareMatrix (s t p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s,-s/2,(p+q/2)/s,(q-p)/(2*s);
     0,Real.sqrt 3*s/2,-Real.sqrt 3*q/(2*s),Real.sqrt 3*(p+q)/(2*s);
     0,0,t,-t/2;
     0,0,0,Real.sqrt 3*t/2]

theorem squareMatrix_det (s t p q : ℝ) :
    (squareMatrix s t p q).det = 3*s^2*t^2/4 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [Fin.prod_univ_four,squareMatrix]
    ring_nf
    norm_num; ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [Fin.lt_def] at h)

def matrixOf (F : HermitianCoefficients) :=
  squareMatrix (Real.sqrt F.left) (Real.sqrt ((F.det : ℝ)/F.left)) F.u F.v

private theorem det_matrixOf (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) :
    (matrixOf F).det = 3 * (F.det : ℝ) / 4 := by
  have ha : (0 : ℝ) < F.left := by exact_mod_cast hA
  have hd : (0 : ℝ) < F.det := by exact_mod_cast hD
  rw [matrixOf,squareMatrix_det,Real.sq_sqrt ha.le,Real.sq_sqrt (by positivity)]
  field_simp

def realForm (F : HermitianCoefficients) (x : R4) : ℝ :=
  F.left*(x 0^2-x 0*x 1+x 1^2) + F.right*(x 2^2-x 2*x 3+x 3^2) +
    (2*x 0-x 1)*(F.u*x 2+F.v*x 3) + (2*x 1-x 0)*(-F.v*x 2+(F.u+F.v)*x 3)

theorem hermitian_value (a : Point) (w : Fin 4 → ℤ) :
    realForm (hermitianCoordinates a) (fun i => (w i : ℝ)) =
      (Groups.hermitian a (w 0,w 1) (w 2,w 3) : ℝ) := by
  let N := fun (x y : ℤ) => x^2-x*y+y^2
  change _ = ((a 0*N (w 0+w 2) (w 1+w 3) + a 1*N (w 0-(-w 3)) (w 1-(w 2-w 3)) +
    a 2*N (w 0) (w 1) + a 3*N (w 2) (w 3) : ℤ) : ℝ)
  simp [realForm,hermitianCoordinates,N]
  ring

private theorem squares_aux (s t p q C : ℝ) (hs : s ≠ 0)
    (h : s^2*t^2 = s^2*C-(p^2+p*q+q^2)) (x : R4) :
    (∑ i, ((squareMatrix s t p q).mulVec x i)^2) =
      s^2*(x 0^2-x 0*x 1+x 1^2) + C*(x 2^2-x 2*x 3+x 3^2) +
      (2*x 0-x 1)*(p*x 2+q*x 3) + (2*x 1-x 0)*(-q*x 2+(p+q)*x 3) := by
  have hc : C = (s^2*t^2 + p^2+p*q+q^2) / s^2 := by
    apply (eq_div_iff (pow_ne_zero _ hs)).mpr; linarith [h]
  rw [hc]
  simp [Fin.sum_univ_four, Matrix.mulVec, dotProduct, squareMatrix]
  field_simp [hs]
  ring_nf
  norm_num
  ring

theorem form_squares (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) (x : R4) :
    realForm F x = ∑ i, ((matrixOf F).mulVec x i)^2 := by
  have ha : (0 : ℝ) < F.left := by exact_mod_cast hA
  have hd : (0 : ℝ) < F.det := by exact_mod_cast hD
  have hs := Real.sq_sqrt ha.le
  have ht := Real.sq_sqrt (div_pos hd ha).le
  have he : (F.det : ℝ) = (F.left : ℝ)*F.right-((F.u : ℝ)^2+F.u*F.v+F.v^2) := by
    simp [HermitianCoefficients.det]
  rw [matrixOf,squares_aux _ _ _ _ (F.right : ℝ) (Real.sqrt_pos.mpr ha).ne' (by rw [hs,ht]; rw [mul_div_cancel₀ _ ha.ne']; exact he),hs]
  rfl

private abbrev grid := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

private theorem grid_covolume : ZLattice.covolume grid = 1 := by
  rw [ZLattice.covolume_eq_det grid ((Pi.basisFun ℝ (Fin 4)).restrictScalars ℤ)]
  have he : Matrix.of ((↑) ∘ (Pi.basisFun ℝ (Fin 4)).restrictScalars ℤ) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; simp [Pi.basisFun_apply, Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [he]; simp

private def ellipsoid (F : HermitianCoefficients) : Set R4 := (matrixOf F).toLin' ⁻¹' ball4

private theorem ellipsoid_volume (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) :
    volume.real (ellipsoid F) = 2*Real.pi^2 / (3*F.det) := by
  have hd : (0 : ℝ) < F.det := by exact_mod_cast hD
  have hm : LinearMap.det (matrixOf F).toLin' = 3*(F.det : ℝ)/4 := by
    rw [LinearMap.det_toLin',det_matrixOf F hA hD]
  rw [measureReal_def,ellipsoid,Measure.addHaar_preimage_linearMap volume (by rw [hm]; positivity),
    volume_ball4, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity),hm,abs_of_pos (by positivity)]
  field_simp; ring

private def transform (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) : R4 ≃L[ℝ] E4 :=
  ((matrixOf F).toLin'.equivOfDetNeZero (by
    rw [LinearMap.det_toLin',det_matrixOf F hA hD]; positivity)).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

private theorem norm_sq_transform (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det)
    (x : R4) : ‖transform F hA hD x‖^2 = realForm F x := by
  rw [form_squares F hA hD,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(matrixOf F).mulVec x i‖ ^2 = _
  rw [Real.norm_eq_abs, sq_abs]

private theorem ellipsoid_eq (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) :
    {x : R4 | (realForm F x)^2 ≤ 1} = ellipsoid F := by
  apply Set.ext
  intro x
  change (realForm F x)^2 ≤ 1 ↔
    WithLp.toLp 2 ((matrixOf F).mulVec x) ∈ closedBall (0:E4) 1
  have he := norm_sq_transform F hA hD x
  change ‖WithLp.toLp 2 ((matrixOf F).mulVec x)‖^2 = realForm F x at he
  rw [← he, mem_closedBall_zero_iff]
  set u := ‖WithLp.toLp 2 ((matrixOf F).mulVec x)‖
  have hu : 0 ≤ u := norm_nonneg _
  rw [← show (1:ℝ)^2=1 by norm_num, sq_le_sq₀ (sq_nonneg u) (by norm_num)]
  norm_num
  rw [abs_of_nonneg hu]

private theorem grid_mem (x : R4) : x ∈ grid ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i :=
  (Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ x

private def integralPoints (P : R4 → Prop) :
    {z : Point // P (fun i => (z i : ℝ))} ≃ ({x : R4 | P x} ∩ grid : Set R4) := by
  let f (z : {z : Point // P (fun i => (z i : ℝ))}) :
      ({x : R4 | P x} ∩ grid : Set R4) :=
    ⟨_,z.property,(grid_mem _).mpr (fun i => ⟨z.val i,rfl⟩)⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext; funext i
    have h : ((x.val i : ℤ) : ℝ) = ((y.val i : ℤ) : ℝ) := congrArg (fun z : ({x : R4 | P x} ∩ grid : Set R4) => z.val i) he
    exact_mod_cast h
  · rintro ⟨v,hv,hint⟩
    choose z hz using (grid_mem v).mp hint
    have e : (fun i => (z i : ℝ)) = v := funext hz
    exact ⟨⟨z,e ▸ hv⟩,Subtype.ext e⟩

/-- Count all integral Eisenstein vectors whose squared form value is at most X.
Squaring the value gives a homogeneous function of degree four. -/
def squareCount (F : HermitianCoefficients) (X : ℝ) : ℕ :=
  Nat.card {z : Point // (realForm F (fun i => (z i : ℝ)))^2 ≤ X}

theorem square_count_asymptotic (F : HermitianCoefficients) (hA : 0 < F.left) (hD : 0 < F.det) :
    Tendsto (fun X : ℝ => (squareCount F X : ℝ)/X) atTop (𝓝 (2*Real.pi^2/(3*F.det))) := by
  let T := transform F hA hD
  have hc : IsCompact (ellipsoid F) := T.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0:E4) 1)
  have hv : Convex ℝ (ellipsoid F) := (convex_closedBall (0:E4) 1).linear_preimage T.toLinearMap
  have hset : {x ∈ (univ : Set R4) | (realForm F x)^2 ≤ 1} = ellipsoid F := by
    simpa using ellipsoid_eq F hA hD
  have h := ZLattice.covolume.tendsto_card_le_div grid (X := (univ : Set R4))
    (F := fun x => (realForm F x)^2) (fun _ _ _ _ => trivial)
    (fun x r hr => by simp [realForm, Fintype.card_fin,Pi.smul_apply,smul_eq_mul]; ring)
    (hset ▸ hc.isBounded) (hset ▸ hc.measurableSet) (hset ▸ hv.addHaar_frontier volume)
  rw [hset,grid_covolume,div_one,ellipsoid_volume F hA hD] at h
  refine h.congr (fun X => ?_)
  simp only [mem_univ,true_and]
  rw [squareCount,Nat.card_congr (integralPoints (fun x => (realForm F x)^2 ≤ X))]

/-- The nonnegative integral value of the form. -/
def energy (a w : Point) : ℕ := (Groups.hermitian a (w 0,w 1) (w 2,w 3)).natAbs

theorem energy_value (a w : Point) (hf : Forward a) :
    (energy a w : ℤ) = Groups.hermitian a (w 0,w 1) (w 2,w 3) := by
  obtain ⟨hA,hD⟩ := (forward_iff_hermitian a).mp hf
  have hn := sq_nonneg (‖transform (hermitianCoordinates a) hA hD (fun i => (w i : ℝ))‖)
  rw [norm_sq_transform,hermitian_value] at hn
  simp only [energy,Int.natCast_natAbs,abs_of_nonneg (by exact_mod_cast hn :
    0 ≤ Groups.hermitian a (w 0,w 1) (w 2,w 3))]

private theorem cast_energy_square (a z : Point) :
    ((energy a z ^ 2 : ℕ) : ℝ) = (realForm (hermitianCoordinates a) (fun i => (z i : ℝ)))^2 := by
  rw [hermitian_value]
  simp [energy,Int.cast_abs]

private theorem sublevel_iff (a z : Point) (n : ℕ) :
    (energy a z)^2 ≤ n ↔ (realForm (hermitianCoordinates a) (fun i => (z i : ℝ)))^2 ≤ n := by
  rw [← cast_energy_square]
  exact_mod_cast Iff.rfl

theorem finite_sublevel (a : Point) (hf : Forward a) (n : ℕ) :
    {z : Point | (energy a z)^2 ≤ n}.Finite := by
  let F := hermitianCoordinates a
  obtain ⟨hA,hD⟩ := (forward_iff_hermitian a).mp hf
  let T := transform F hA hD
  let B : Set R4 := T ⁻¹' closedBall 0 (n+2 : ℝ)
  have hc : IsCompact B := T.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let S : Set R4 := {x | (realForm F x)^2 ≤ n}
  have hs : S ⊆ B := by
    intro x hx
    change (realForm F x)^2 ≤ n at hx
    change T x ∈ closedBall (0 : E4) ((n : ℝ)+2)
    rw [mem_closedBall_zero_iff]
    rw [← norm_sq_transform F hA hD x] at hx
    change (‖T x‖^2)^2 ≤ n at hx
    nlinarith [sq_nonneg (‖T x‖-1/2),sq_nonneg (‖T x‖^2-1/2)]
  have hfin := ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin 4)) (hc.isBounded.subset hs)
  let e := (Equiv.subtypeEquivRight (fun z => sublevel_iff a z n)).trans
    (integralPoints (fun x => (realForm F x)^2 ≤ n))
  letI : Finite (S ∩ grid : Set R4) := hfin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)

def energyCoeff (a : Point) (k : ℕ) := Nat.card {z : Point // energy a z = k}
def squareCoeff (a : Point) (k : ℕ) := Nat.card {z : Point // (energy a z)^2 = k}

private theorem sum_squareCoeff (a : Point) (hf : Forward a) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, squareCoeff a k) + squareCoeff a 0 =
      squareCount (hermitianCoordinates a) n := by
  classical
  let B := (finite_sublevel a hf n).toFinset
  have Bmem (z : Point) : z ∈ B ↔ (energy a z)^2 ≤ n := Set.Finite.mem_toFinset _
  have sub (k : ℕ) (hk : k ≤ n) : squareCoeff a k = (B.filter (fun z => (energy a z)^2 = k)).card := by
    rw [squareCoeff,← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun z => by
      simp only [Finset.mem_filter,Bmem]; omega)
  have allsub : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega
  rw [add_comm,← Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 n),← allsub]
  rw [Finset.sum_congr rfl (fun k hk => sub k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem (by
    intro z hz; exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Bmem z).mp hz)))]
  rw [squareCount,← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z => (Bmem z).trans (sublevel_iff a z n)))

theorem square_series_residue (a : Point) (hf : Forward a) :
    Tendsto (fun s : ℝ => (s-1) * LSeries (fun k => (squareCoeff a k : ℂ)) s)
      (𝓝[>] 1) (𝓝 ((2*Real.pi^2/(3*products a) : ℝ) : ℂ)) := by
  obtain ⟨hA,hD⟩ := (forward_iff_hermitian a).mp hf
  apply LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg (fun k => (squareCoeff a k : ℝ))
  · have hh := (square_count_asymptotic (hermitianCoordinates a) hA hD).comp tendsto_natCast_atTop_atTop
    have hz : Tendsto (fun n : ℕ => (squareCoeff a 0 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [coordinates_det] at hh
    simpa only [sub_zero] using ((hh.sub hz).congr (fun n => by
      dsimp
      rw [← sum_squareCoeff a hf n]
      push_cast
      ring))
  · intro _; positivity

theorem series_double_argument (a : Point) (s : ℂ) :
    LSeries (fun k => (squareCoeff a k : ℂ)) s =
      LSeries (fun k => (energyCoeff a k : ℂ)) (2*s) := by
  have inj : Function.Injective (fun k : ℕ => k^2) := fun _ _ h => by nlinarith
  have sq (j : ℕ) : squareCoeff a (j^2) = energyCoeff a j := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun z => inj.eq_iff)
  unfold LSeries
  rw [← inj.tsum_eq]
  · apply tsum_congr; intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk,sq]
      rw [show (2:ℂ) = (2:ℕ) by norm_num,Complex.natCast_cpow_natCast_mul]
  · intro k hk
    by_contra hn
    simp only [Function.mem_support,ne_eq] at hk
    apply hk
    have hn' : IsEmpty {z : Point // (energy a z)^2=k} :=
      ⟨fun z => hn ⟨energy a z.1,z.2⟩⟩
    simp [LSeries.term_def,squareCoeff,Nat.card_of_isEmpty]

/-- The right-hand residue of the Epstein series, grouped by the positive
integral values of the specified form. -/
theorem epstein_residue (a : Point) (hf : Forward a) :
    Tendsto (fun s : ℝ => (s-2) * LSeries (fun k => (energyCoeff a k : ℂ)) s)
      (𝓝[>] 2) (𝓝 ((4*Real.pi^2/(3*products a) : ℝ) : ℂ)) := by
  have ht : Tendsto (fun s : ℝ => s/2) (𝓝[>] 2) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => t/2) := by fun_prop
      simpa using (hcont.continuousAt (x := 2)).continuousWithinAt.tendsto (s := Ioi 2)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 1 < x/2; change 2 < x at hx; linarith
  have h := (square_series_residue a hf).comp ht
  have h' := h.const_mul (2:ℂ)
  convert h' using 1
  · funext s
    dsimp
    rw [series_double_argument]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- All classes at a fixed determinant have the same residue. Finite
stabilizer weights consequently appear only through their total mass. -/
theorem weighted_epstein_residue {ι : Type*} (I : Finset ι) (F : ι → Point) (w : ι → ℂ)
    (n : ℤ) (hf : ∀ i ∈ I, Forward (F i)) (hd : ∀ i ∈ I, products (F i) = n) :
    Tendsto (fun s : ℝ => (s-2) * ∑ i ∈ I, w i * LSeries (fun k => (energyCoeff (F i) k : ℂ)) s)
      (𝓝[>] 2) (𝓝 ((∑ i ∈ I, w i) * ((4*Real.pi^2/(3*n) : ℝ) : ℂ))) := by
  rw [Finset.sum_mul]
  have hi (i : ι) (h : i ∈ I) :
      Tendsto (fun s : ℝ => w i * ((s-2) * LSeries (fun k => (energyCoeff (F i) k : ℂ)) s))
        (𝓝[>] 2) (𝓝 (w i * ((4*Real.pi^2/(3*n) : ℝ) : ℂ))) := by
    simpa only [hd i h] using (epstein_residue (F i) (hf i h)).const_mul (w i)
  have he := tendsto_finset_sum I hi
  refine he.congr (fun s => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

end MOResearchNotes.SixProducts.Epstein
