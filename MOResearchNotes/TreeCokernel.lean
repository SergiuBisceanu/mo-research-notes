import MOResearchNotes.RootedTreeParity

/-! Integer classes of the actual reduced incoming Laplacian. -/
namespace MOResearchNotes.TreeCokernel
open RootedTreeParity
set_option autoImplicit false
noncomputable section
open Classical in
def lap {V : Type} [Fintype V] (G : RootedTreeParity.Digraph V) (x : V → ℤ) (i : V) : ℤ :=
  ∑ p : Option V, if G i p then x i - p.elim 0 x else 0

def base (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![3*x 0-x 1-x 2-x 3, 2*x 1-x 0, 2*x 2-x 3, 3*x 3-x 0-x 1-x 2]

def block (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![2*x 0-x 1, 2*x 1-x 0]

theorem lap_base (x : Fin 4 → ℤ) : lap (fun i p => baseEdge i p = true) x = base x := by
  funext i; fin_cases i <;>
    simp [lap, Fintype.sum_option, Fin.sum_univ_succ, base, baseEdge, code] <;> ring

theorem lap_block (x : Fin 2 → ℤ) : lap (fun i p => blockEdge i p = true) x = block x := by
  funext i; fin_cases i <;>
    simp [lap, Fintype.sum_option, Fin.sum_univ_succ, block, blockEdge, code] <;> ring

theorem lap_wedge {A B : Type} [Fintype A] [Fintype B] (G : RootedTreeParity.Digraph A) (H : RootedTreeParity.Digraph B)
    (x : A ⊕ B → ℤ) : lap (wedge G H) x =
      Sum.elim (lap G (x ∘ Sum.inl)) (lap H (x ∘ Sum.inr)) := by
  classical
  funext i; cases i <;> simp [lap, Fintype.sum_option, Fintype.sum_sum_type, wedge, Function.comp_def]

/-- Column elimination on the base block. After eliminating vertices 2 and
3, the relations on 1 and 4 are 5a - 3b and 5b - 3a. Taking these
with coefficients -2 and -1 reduces the second generator to 7 times the first. -/
theorem base_relations {A : Type*} [AddCommGroup A] (a b c d : A)
    (h₁ : 3 • a - b - d = 0) (h₂ : -a + 2 • b - d = 0)
    (h₃ : -a + 2 • c - d = 0) (h₄ : -a - c + 3 • d = 0) :
    d = 7 • a ∧ b = -(4 • a) ∧ c = 20 • a ∧ 16 • a = 0 := by
  have r : 5 • a - 3 • d = 0 := by
    calc
      _ = 2 • (3 • a - b - d) + (-a + 2 • b - d) := by abel
      _ = 0 := by rw [h₁,h₂]; simp
  have s : 5 • d - 3 • a = 0 := by
    calc
      _ = 2 • (-a - c + 3 • d) + (-a + 2 • c - d) := by abel
      _ = 0 := by rw [h₄,h₃]; simp
  have hd : d = 7 • a := by
    apply sub_eq_zero.mp
    calc
      _ = -(2 • (5 • a - 3 • d)) - (5 • d - 3 • a) := by abel
      _ = 0 := by rw [r,s]; simp
  subst d
  refine ⟨rfl,?_,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [show b - -(4 • a) = -(3 • a - b - 7 • a) by abel, h₁,neg_zero]
  · apply sub_eq_zero.mp
    rw [show c - 20 • a = -(-a - c + 3 • (7 • a)) by abel,h₄,neg_zero]
  · rw [show (16 • a : A) = -(5 • a - 3 • (7 • a)) by abel,r,neg_zero]

def weight (x : Fin 4 → ℤ) := x 0 + 12*x 1 + 4*x 2 + 7*x 3
def shortWeight (x : Fin 2 → ℤ) := x 0 + 2*x 1

theorem base_image (x : Fin 4 → ℤ) : (∃ z, base z = x) ↔ 16 ∣ weight x := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨-z 0+z 1+z 3, ?_⟩
    simp [base,weight]; ring
  · rintro ⟨t,ht⟩
    unfold weight at ht
    refine ⟨![10*t-7*x 1-2*x 2-4*x 3,5*t-3*x 1-x 2-2*x 3,
      3*t-2*x 1-x 3,6*t-4*x 1-x 2-2*x 3], ?_⟩
    funext i; fin_cases i <;> simp [base] <;> omega

theorem block_image (x : Fin 2 → ℤ) : (∃ z, block z = x) ↔ 3 ∣ shortWeight x := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z 1, ?_⟩; simp [block,shortWeight]; ring
  · rintro ⟨t,ht⟩
    unfold shortWeight at ht
    refine ⟨![2*t-x 1,t], ?_⟩
    funext i; fin_cases i <;> simp [block]
    omega

abbrev Config (k : ℕ) := vertices k → ℤ
def Classes : ℕ → Type | 0 => ZMod 16 | k+1 => Classes k × ZMod 3
instance (k : ℕ) : AddCommGroup (Classes k) := by
  induction k with
  | zero => exact inferInstanceAs (AddCommGroup (ZMod 16))
  | succ k ih => exact inferInstanceAs (AddCommGroup (Classes k × ZMod 3))

def residue : (k : ℕ) → Config k → Classes k
  | 0, x => (weight x : ZMod 16)
  | k+1, x => (residue k (x ∘ Sum.inl), (shortWeight (x ∘ Sum.inr) : ZMod 3))

private theorem zero_iff {n : ℕ} (a : ℤ) : (a : ZMod n) = 0 ↔ (n : ℤ) ∣ a := by
  simpa using ZMod.intCast_eq_intCast_iff_dvd_sub a 0 n

theorem residue_kernel (k : ℕ) (x : Config k) :
    (∃ z, lap (family k) z = x) ↔ residue k x = 0 := by
  induction k with
  | zero =>
    change (∃ z, lap (fun i p => baseEdge i p = true) z = x) ↔ (weight x : ZMod 16) = 0
    simp only [lap_base,base_image,zero_iff]
    rfl
  | succ k ih =>
    change (∃ z, lap (wedge (family k) (fun i p => blockEdge i p = true)) z = x) ↔
      (residue k (x ∘ Sum.inl), (shortWeight (x ∘ Sum.inr) : ZMod 3)) = (0,0)
    rw [Prod.mk.injEq, zero_iff, ← ih]
    change _ ↔ _ ∧ (3 : ℤ) ∣ _
    rw [← block_image]
    constructor
    · rintro ⟨z,h⟩
      rw [lap_wedge,lap_block] at h
      exact ⟨⟨z ∘ Sum.inl,congrArg (fun f => f ∘ Sum.inl) h⟩,
        ⟨z ∘ Sum.inr,congrArg (fun f => f ∘ Sum.inr) h⟩⟩
    · rintro ⟨⟨z,hz⟩,⟨w,hw⟩⟩
      refine ⟨Sum.elim z w, ?_⟩
      rw [lap_wedge,lap_block]
      funext i; cases i with
      | inl i => exact congrFun hz i
      | inr i => exact congrFun hw i

def invariant (k : ℕ) : Config k →+ Classes k where
  toFun := residue k
  map_zero' := by
    induction k with
    | zero => change (↑(weight 0) : ZMod 16) = 0; simp [weight]
    | succ k ih => exact Prod.ext ih (by change (↑(shortWeight 0) : ZMod 3) = 0; simp [shortWeight])
  map_add' x y := by
    induction k with
    | zero => change (↑(weight (x+y)) : ZMod 16) = _ + _; simp [residue,weight]; ring
    | succ k ih =>
      apply Prod.ext (ih (x ∘ Sum.inl) (y ∘ Sum.inl))
      change (↑(shortWeight ((x+y) ∘ Sum.inr)) : ZMod 3) = _ + _
      simp [residue,shortWeight,Function.comp_def]; ring

theorem invariant_surjective (k : ℕ) : Function.Surjective (invariant k) := by
  induction k with
  | zero =>
    intro t; change ZMod 16 at t
    refine ⟨![(t.val : ℤ),0,0,0], ?_⟩
    change (↑(weight _) : ZMod 16) = t; simp [weight]
  | succ k ih =>
    rintro ⟨s,t⟩
    obtain ⟨x,h⟩ := ih s
    refine ⟨Sum.elim x ![(t.val : ℤ),0], Prod.ext h ?_⟩
    change (↑(shortWeight ![(t.val : ℤ),0]) : ZMod 3) = t; simp [shortWeight]

/-- Configurations modulo the image of the reduced Laplacian. -/
def principal (k : ℕ) : AddSubgroup (Config k) := (invariant k).ker

theorem mem_principal (k : ℕ) (x : Config k) :
    x ∈ principal k ↔ ∃ z, lap (family k) z = x := (residue_kernel k x).symm

def cokernelEquiv (k : ℕ) : (Config k ⧸ principal k) ≃+ Classes k :=
  QuotientAddGroup.quotientKerEquivOfSurjective (invariant k) (invariant_surjective k)

end
end MOResearchNotes.TreeCokernel
