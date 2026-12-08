import MOResearchNotes.SixProductsEisenstein

/-! Projective substitutions of the binary Eisenstein Hermitian form. -/
namespace MOResearchNotes.SixProducts.Projective

open Groups Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) O
abbrev GL₂ := Matrix.GeneralLinearGroup (Fin 2) O
abbrev Vec := Fin 2 → O

def value (x : Point) (v : Vec) : ℤ := form x (v 0) (v 1)

/-- The pullback is contravariant: a product of coordinate maps pulls back by
the matrices in reverse order. -/
def Represents (g : Maps) (A : GL₂) : Prop :=
  ∀ x v, value (g x) v = value x ((A : Mat) *ᵥ v)

theorem represents_one : Represents 1 1 := by intro x v; simp

theorem Represents.mul {g h : Maps} {A B : GL₂} (ha : Represents g A) (hb : Represents h B) :
    Represents (g*h) (B*A) := by
  intro x v
  change value (g (h x)) v = _
  rw [ha,hb,Matrix.mulVec_mulVec]
  rfl

theorem Represents.inv {g : Maps} {A : GL₂} (ha : Represents g A) : Represents g⁻¹ A⁻¹ := by
  intro x v
  have hh := ha (g⁻¹ x) ((A⁻¹ : GL₂) *ᵥ v)
  simpa [Matrix.mulVec_mulVec,← Matrix.GeneralLinearGroup.coe_mul] using hh.symm

def ordinary : Subgroup Maps where
  carrier := {g | ∃ A : GL₂, Represents g A}
  one_mem' := ⟨1,represents_one⟩
  mul_mem' := by rintro _ _ ⟨A,ha⟩ ⟨B,hb⟩; exact ⟨B*A,ha.mul hb⟩
  inv_mem' := by rintro _ ⟨A,ha⟩; exact ⟨A⁻¹,ha.inv⟩

/-- Literal determinant-one substitutions, as permutations of integral forms. -/
def special : Subgroup Maps where
  carrier := {g | ∃ A : GL₂, A.det = 1 ∧ Represents g A}
  one_mem' := ⟨1,map_one _,represents_one⟩
  mul_mem' := by
    rintro _ _ ⟨A,ha,ra⟩ ⟨B,hb,rb⟩
    exact ⟨B*A,by simp [ha,hb],ra.mul rb⟩
  inv_mem' := by
    rintro _ ⟨A,ha,ra⟩
    exact ⟨A⁻¹,by simp [ha],ra.inv⟩

theorem special_le_ordinary : special ≤ ordinary := by rintro _ ⟨A,_,ha⟩; exact ⟨A,ha⟩

def ωUnit : Oˣ := ⟨ω,ω*ω,by decide,by decide⟩

def coefficients : Fin 5 → Mat
  | 0 => 1
  | 1 => !![0,1;1,0]
  | 2 => !![1,0;0,-ω]
  | 3 => !![1,1;0,1]
  | 4 => !![1,-ω;0,1]

private theorem isUnit_gen (i : Fin 5) : IsUnit (coefficients i).det := by
  fin_cases i <;> simp [coefficients,Matrix.det_fin_two,← show (↑ωUnit : O) = ω from rfl]

noncomputable def generatorMatrix (i : Fin 5) : GL₂ :=
  Matrix.GeneralLinearGroup.mk'' (coefficients i) (isUnit_gen i)

@[simp] theorem generatorMatrix_val (k : Fin 5) : (generatorMatrix k : Mat) = coefficients k := rfl

theorem ordinary_generator (k : Fin 5) (hk : k ≠ 0) : Represents (generator k) (generatorMatrix k) := by
  intro x v
  change form (coordinateMap k x) (v 0) (v 1) = form x _ _
  rw [form_pair, Groups.hermitian_substitution, form_pair, generatorMatrix_val]
  fin_cases k <;> first | contradiction | congr 1 <;> ext <;>
    simp [coefficients,Groups.substitute,Groups.omegaMul,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,ω,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

def barVec (v : Vec) : Vec := fun i => bar (v i)

theorem conjugate_generator (x : Point) (v : Vec) : value (generator 0 x) v = value x (barVec v) := by
  change form (coordinateMap 0 x) (v 0) (v 1) = form x _ _
  rw [form_pair, Groups.hermitian_substitution, form_pair]
  rfl

theorem represents_conjugate {g : Maps} {A : GL₂} (h : Represents g A) :
    Represents (generator 0 * g * generator 0) (Matrix.GeneralLinearGroup.map bar.toRingHom A) := by
  intro x v
  change value (generator 0 (g (generator 0 x))) v = _
  rw [conjugate_generator,h,conjugate_generator]
  congr 1
  change (fun i => bar (((A : Mat) *ᵥ (barVec v)) i)) = _
  ext i : 1
  change bar.toRingHom (((A : Mat) *ᵥ (barVec v)) i) = _
  rw [RingHom.map_mulVec]
  simp [barVec,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem component_tests {u v s t : O} (h : ∀ x, form x u v = form x s t) :
    norm u = norm s ∧ norm v = norm t ∧ norm (u+v) = norm (s+t) ∧ norm (u-ω*v) = norm (s-ω*t) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [form] using h ![0,0,1,0]
  · simpa [form] using h ![0,0,0,1]
  · simpa [form] using h ![1,0,0,0]
  · simpa [form] using h ![0,1,0,0]

private theorem norm_parallelogram (u v : O) :
    norm (u-v) + norm (u+v) = 2*norm u + 2*norm v := by
  simp [norm]; ring

/-- The images of (1,0), (0,1), and (1,1) suffice to recognize scalar
substitutions among matrices acting trivially on these three test vectors. -/
theorem scalar_of_three_tests (A : GL₂)
    (ht : ∀ (v : Vec), (v = ![1,0] ∨ v = ![0,1] ∨ v = ![1,1]) →
      ∀ x, value x ((A : Mat) *ᵥ v) = value x v) :
    ∃ t : O, norm t = 1 ∧ (A : Mat) = Matrix.scalar (Fin 2) t := by
  have c₀ := component_tests (ht _ (Or.inl rfl))
  have c₁ := component_tests (ht _ (Or.inr (Or.inl rfl)))
  have c₂ := component_tests (ht _ (Or.inr (Or.inr rfl)))
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two, norm_zero_iff,show norm (0:O) = 0 by rfl,
    show norm (1:O) = 1 by rfl] at c₀ c₁ c₂
  have b : A 0 1 = 0 := c₁.1
  have c : A 1 0 = 0 := c₀.2.1
  have hsum : norm (A 0 0 + A 1 1) = 4 := by
    simpa [b,c,show norm ((1:O)+1) = 4 by decide] using c₂.2.2.1
  have he : A 0 0 = A 1 1 := by
    apply sub_eq_zero.mp
    apply (norm_zero_iff _).mp
    linarith [norm_parallelogram (A 0 0) (A 1 1),c₀.1,c₁.2.1]
  refine ⟨A 0 0,c₀.1,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply,he,b,c,Fin.isValue]

theorem scalar_of_identity {A : GL₂} (h : Represents 1 A) :
    ∃ t : O, norm t = 1 ∧ (A : Mat) = Matrix.scalar (Fin 2) t :=
  scalar_of_three_tests A (fun v _ x => (h x v).symm)

theorem conjugation_not_ordinary : generator 0 ∉ ordinary := by
  rintro ⟨A,h⟩
  obtain ⟨t,hn,hs⟩ := scalar_of_three_tests A (by
    intro v hv x
    rw [← h,conjugate_generator]
    rcases hv with rfl | rfl | rfl <;> rfl)
  let v : Vec := ![ω,1]
  have hw (x : Point) := (conjugate_generator x v).symm.trans (h x v)
  rw [hs] at hw
  have hx := (component_tests hw).2.2.2
  have he : bar ω - ω ≠ 0 := by decide
  apply he
  apply (norm_zero_iff _).mp
  simpa [v,barVec,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.scalar_apply,
    Matrix.diagonal_apply,mul_comm,show norm (0:O) = 0 by rfl] using hx

def scalarUnit (t : Oˣ) : GL₂ :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom t

@[simp] theorem scalarUnit_val (t : Oˣ) :
    (scalarUnit t : Mat) = Matrix.scalar (Fin 2) (t : O) := rfl

theorem scalarUnit_det (t : Oˣ) : (scalarUnit t).det = t^2 := by
  apply Units.ext
  change (Matrix.scalar (Fin 2) (t:O)).det = (↑t : O)^2
  simp [Matrix.scalar_apply,pow_two]

theorem represents_scalarUnit (t : Oˣ) : Represents 1 (scalarUnit t) := by
  intro x v
  change form x (v 0) (v 1) = form x _ _
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.scalar_apply,form_scale,norm_unit]

def determinantSign : GL₂ →* Sign :=
  (Units.map reduction.toMonoidHom).comp Matrix.GeneralLinearGroup.det

theorem special_of_positive {A : GL₂} {g : Maps} (h : Represents g A)
    (hp : determinantSign A = 1) : g ∈ special := by
  obtain ⟨t,ht⟩ := square_of_reduction_one A.det (congrArg Units.val hp)
  refine ⟨A * scalarUnit t⁻¹,?_,?_⟩
  · simp [scalarUnit_det,← ht]
  · simpa using (represents_scalarUnit t⁻¹).mul h

private theorem swap_square : generator 1 * generator 1 = 1 := by
  ext x i : 2
  change coordinateMap 1 (coordinateMap 1 x) i = x i
  fin_cases i <;> dsimp [coordinateMap] <;> ring

private theorem conjugation_square : generator 0 * generator 0 = 1 := by
  ext x i : 2
  change coordinateMap 0 (coordinateMap 0 x) i = x i
  fin_cases i <;> dsimp [coordinateMap] <;> ring

theorem swap_sign : determinantSign (generatorMatrix 1) = -1 := by
  apply Units.ext
  change reduction (coefficients 1).det = -1
  simp [coefficients,Matrix.det_fin_two]

theorem positive_of_identity {A : GL₂} (h : Represents 1 A) : determinantSign A = 1 := by
  obtain ⟨t,_,he⟩ := scalar_of_identity h
  have hn : (A.det : O) = t^2 := by
    change (A : Mat).det = _
    rw [he]; simp [Matrix.scalar_apply,pow_two]
  apply Units.ext
  change reduction (A.det : O) = 1
  rw [hn,map_pow]
  have hu : IsUnit (reduction (A.det : O)) := A.det.isUnit.map reduction
  rw [hn,map_pow] at hu
  rcases (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu with ⟨u,hu⟩
  simpa [← hu] using congrArg Units.val (sign_square u)

theorem swap_not_special : generator 1 ∉ special := by
  rintro ⟨A,hd,h⟩
  have hr := h.mul (ordinary_generator 1 (by decide))
  rw [swap_square] at hr
  have hh := positive_of_identity hr
  rw [map_mul,swap_sign,show determinantSign A = 1 from
    (show Units.map reduction.toMonoidHom A.det = 1 by rw [hd]; exact map_one _),mul_one] at hh
  exact (by decide : (-1 : Sign) ≠ 1) hh

private theorem gen_mem (k : Fin 5) : generator k ∈ Gamma := Subgroup.subset_closure ⟨k,rfl⟩

private theorem two_cosets {T : Type*} [Group T] (H G : Subgroup T) (e : T)
    (he : e ∈ G) (hne : e ∉ H) (h : ∀ g ∈ G, g ∈ H ∨ g*e ∈ H) : H.relIndex G = 2 := by
  apply Subgroup.index_eq_two_iff.mpr
  refine ⟨⟨e,he⟩,fun b => xor_iff_iff_not.mpr ?_⟩
  change ((b : T)*e ∈ H ↔ (b : T) ∉ H)
  constructor
  · intro hm hb; exact hne ((H.mul_mem_cancel_left hb).mp hm)
  · intro hb; exact (h b b.property).resolve_left hb

/-- Adjoining a normalizing involution to a subgroup gives two candidate cosets. -/
private def cosetCover {T : Type*} [Group T] (H : Subgroup T) (e : T) (he : e*e=1)
    (hn : ∀ a ∈ H, e*a*e ∈ H) : Subgroup T where
  carrier := {a | a ∈ H ∨ a*e ∈ H}
  one_mem' := Or.inl H.one_mem
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact Or.inl (H.mul_mem ha hb)
    · exact Or.inr (by simpa [mul_assoc] using H.mul_mem ha hb)
    · exact Or.inr (by simpa [mul_assoc,← mul_assoc e e,he] using H.mul_mem ha (hn b hb))
    · exact Or.inl (by simpa [mul_assoc,← mul_assoc e e,he] using H.mul_mem ha (hn (b*e) hb))
  inv_mem' := by
    intro a ha
    rcases ha with ha|ha
    · exact Or.inl (H.inv_mem ha)
    · have hie : e⁻¹ = e := inv_eq_of_mul_eq_one_left he
      exact Or.inr (by simpa [mul_assoc,hie,← mul_assoc e e,he] using hn _ (H.inv_mem ha))

theorem ordinary_index : ordinary.relIndex Gamma = 2 := by
  apply two_cosets ordinary Gamma (generator 0) (gen_mem 0) conjugation_not_ordinary
  let H := cosetCover ordinary (generator 0) conjugation_square (by
    rintro a ⟨A,ha⟩; exact ⟨_,represents_conjugate ha⟩)
  suffices hh : Gamma ≤ H from fun g hg => hh hg
  apply (Subgroup.closure_le (K := H)).mpr
  rintro _ ⟨k,rfl⟩
  by_cases hk : k=0
  · subst k; exact Or.inr (conjugation_square ▸ ordinary.one_mem)
  · exact Or.inl ⟨_,ordinary_generator k hk⟩

theorem special_index_in_ordinary : special.relIndex (ordinary ⊓ Gamma) = 2 := by
  apply two_cosets special (ordinary ⊓ Gamma) (generator 1) ⟨⟨_,ordinary_generator 1 (by decide)⟩,gen_mem 1⟩ swap_not_special
  rintro g ⟨⟨A,ha⟩,_⟩
  rcases sign_cases (determinantSign A) with hp|hm
  · exact Or.inl (special_of_positive ha hp)
  · apply Or.inr
    apply special_of_positive (ha.mul (ordinary_generator 1 (by decide)))
    simp [map_mul,swap_sign,hm]

/-- The projective determinant-one substitutions have index four amongst the
five substitutions of the integral coordinate lattice. -/
theorem projective_index : special.relIndex Gamma = 4 := by
  have ht := Subgroup.relIndex_mul_relIndex (special ⊓ Gamma) (ordinary ⊓ Gamma) Gamma
    (inf_le_inf_right _ special_le_ordinary) inf_le_right
  have he : (special ⊓ Gamma).subgroupOf (ordinary ⊓ Gamma) =
      special.subgroupOf (ordinary ⊓ Gamma) := by
    ext x; exact ⟨fun h => h.1,fun h => ⟨h,x.property.2⟩⟩
  have hf : (special ⊓ Gamma).relIndex (ordinary ⊓ Gamma) = 2 := by
    change ((special ⊓ Gamma).subgroupOf (ordinary ⊓ Gamma)).index = 2
    rw [he]; exact special_index_in_ordinary
  rw [hf,Subgroup.inf_relIndex_right,ordinary_index,Subgroup.inf_relIndex_right] at ht
  exact ht.symm

end MOResearchNotes.SixProducts.Projective
