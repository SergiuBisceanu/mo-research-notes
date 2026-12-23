import ShortGroups.Vendor.GroupApproximation.Kazhdan.Kazhdan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
Property (T) at finite index. Induce an orthogonal representation by
putting one copy of the space over each coset. A constant vector in the
induced representation records all the displacements of the original
vector by the corresponding Schreier generators.
-/
namespace ShortGroups.Kazhdan
noncomputable section

open GroupApproximation
universe v

variable {G : Type} [Group G] {H : Subgroup G}

/-- Change of representative on a left coset. -/
def step (g : G) (q : G ⧸ H) : H :=
  ⟨q.out⁻¹ * (g * (g⁻¹ • q).out), by
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk q.out = g • (QuotientGroup.mk (g⁻¹ • q).out : G ⧸ H)
    rw [QuotientGroup.out_eq',QuotientGroup.out_eq',smul_inv_smul]⟩

theorem step_one (q : G ⧸ H) : step 1 q = 1 := by
  apply Subtype.ext
  simp [step]

theorem step_mul (g h : G) (q : G ⧸ H) :
    step (g*h) q = step g q * step h (g⁻¹ • q) := by
  apply Subtype.ext
  simp [step,mul_inv_rev,mul_smul,mul_assoc]

theorem step_at (q : G ⧸ H) (h : H) :
    let g : G := q.out * h * q.out⁻¹
    g⁻¹ • q = q ∧ step g q = h := by
  let g : G := q.out * h * q.out⁻¹
  have fix : g • q = q := by
    calc
      g • q = g • (QuotientGroup.mk q.out : G ⧸ H) := by rw [QuotientGroup.out_eq']
      _ = (QuotientGroup.mk (g * q.out) : G ⧸ H) := rfl
      _ = q := by rw [show g * q.out = q.out * h by unfold g; group,
        QuotientGroup.mk_mul_of_mem _ h.property,QuotientGroup.out_eq']
  have back : g⁻¹ • q = q := by rw [←fix, inv_smul_smul,fix]
  refine ⟨back,Subtype.ext ?_⟩
  change q.out⁻¹ * (g * (g⁻¹ • q).out) = h
  rw [back]
  unfold g
  group

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ρ : H →* (E ≃ₗᵢ[ℝ] E))

abbrev Space (H : Subgroup G) (E : Type v) := PiLp 2 (fun _ : G ⧸ H => E)

def move (g : G) (x : Space H E) : Space H E :=
  WithLp.toLp 2 (fun q => ρ (step g q) (x (g⁻¹ • q)))

theorem move_one (x : Space H E) : move ρ 1 x = x := by
  apply PiLp.ext
  intro q
  simp [move,step_one]
  rw [inv_one,one_smul]

theorem move_mul (g h : G) (x : Space H E) :
    move ρ (g*h) x = move ρ g (move ρ h x) := by
  apply PiLp.ext
  intro q
  simp only [move,PiLp.toLp_apply,step_mul,map_mul]
  rw [mul_inv_rev,mul_smul]
  rfl

variable [Fintype (G ⧸ H)]

theorem move_norm (g : G) (x : Space H E) :
    ‖move ρ g x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [move,PiLp.toLp_apply,LinearIsometryEquiv.norm_map]
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H))
    (fun q => ‖x q‖ ^ 2)

def action (g : G) : Space H E ≃ₗᵢ[ℝ] Space H E where
  toFun := move ρ g
  invFun := move ρ g⁻¹
  left_inv x := by rw [←move_mul,inv_mul_cancel,move_one]
  right_inv x := by rw [←move_mul,mul_inv_cancel,move_one]
  map_add' x y := by
    apply PiLp.ext
    intro q
    simp [move]
  map_smul' c x := by
    apply PiLp.ext
    intro q
    simp [move]
  norm_map' := move_norm ρ g

def induce : G →* (Space H E ≃ₗᵢ[ℝ] Space H E) where
  toFun := action ρ
  map_one' := LinearIsometryEquiv.ext (move_one ρ)
  map_mul' g h := LinearIsometryEquiv.ext (move_mul ρ g h)

theorem induced_apply (g : G) (x : Space H E) (q : G ⧸ H) :
    induce ρ g x q = ρ (step g q) (x (g⁻¹ • q)) := rfl

theorem no_fixed (hn : IsKazhdanPair.HasNoInvariantVectors H ρ) :
    IsKazhdanPair.HasNoInvariantVectors G (induce ρ) := by
  intro x hx
  apply PiLp.ext
  intro q
  apply hn
  intro h
  have he := congrArg (fun y : Space H E => y q) (hx (q.out*h*q.out⁻¹))
  dsimp only at he
  rw [induced_apply,(step_at q h).1,(step_at q h).2] at he
  exact he

/-- The union of the Schreier generators for a Kazhdan set is a
Kazhdan set with the same tolerance. -/
theorem restrict_pair {Q : Finset G} {ε : ℝ} (h : IsKazhdanPair.{0,v} G Q ε) :
    HasKazhdanPropertyT.{0,v} H := by
  classical
  let S := (Q ×ˢ (Finset.univ : Finset (G ⧸ H))).image (fun t => step t.1 t.2)
  refine ⟨S,ε,h.1,?_⟩
  intro F _ _ _ σ z hz close
  by_contra bad
  have hn : IsKazhdanPair.HasNoInvariantVectors H σ := by
    intro w hw
    by_contra ne
    exact bad ⟨w,ne,hw⟩
  let x : Space H F := WithLp.toLp 2 (fun _ => z)
  have nx : x ≠ 0 := by
    intro e
    have e' : z = 0 := congrArg (fun y : Space H F => y (QuotientGroup.mk 1)) e
    simp [e'] at hz
  obtain ⟨g,hg,hlarge⟩ :=
    h.exists_moved_mul_norm_of_noInvariant (induce σ) (no_fixed σ hn) x nx
  apply (not_lt.mpr hlarge)
  apply (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg h.1.le (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro q _
  have mem : step g q ∈ S :=
    Finset.mem_image.mpr ⟨(g,q),Finset.mem_product.mpr ⟨hg,Finset.mem_univ _⟩,rfl⟩
  change ‖σ (step g q) z - z‖ ^ 2 < ε ^ 2 * ‖z‖ ^ 2
  rw [hz,one_pow,mul_one]
  exact (sq_lt_sq₀ (norm_nonneg _) h.1.le).mpr (close _ mem)

omit [Fintype (G ⧸ H)] in
theorem finite_index [H.FiniteIndex] (h : HasKazhdanPropertyT.{0,v} G) :
    HasKazhdanPropertyT.{0,v} H := by
  letI := Fintype.ofFinite (G ⧸ H)
  obtain ⟨_,_,p⟩ := h
  exact restrict_pair p


end
end ShortGroups.Kazhdan
