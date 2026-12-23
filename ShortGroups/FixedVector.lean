import ShortGroups.PowerWitness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
For a product x of nonempty prescribed symbols, each monomial in x^d
has bottom length d times the input length. A left inverse of 1-x would
have nonzero coefficients at all these lengths unless x is nilpotent.
The left quotient by C(1-x) then supplies a fixed line.
-/

noncomputable section

namespace ShortGroups.FixedVector

open PowerWitness

local notation "𝕜" => ZMod 2

section Length

variable {A R L : Type} [Ring R] [Fintype A] (v : A → R) (symbol : A → L)

/-- A bottom word shorter than s cannot occur in a left multiple of its packet. -/
theorem short_read (a : Rows A R) {s : List L} {w : List A} (len : w.length < s.length) :
    read w (a * packet v symbol s) = 0 := by
  classical
  change (a * packet v symbol s) (FreeMonoid.ofList w) = 0
  rw [MonoidAlgebra.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro b hb
  have hn : packet v symbol s b ≠ 0 := Finsupp.mem_support_iff.mp hb
  change read b.toList (packet v symbol s) ≠ 0 at hn
  rw [read_packet] at hn
  split at hn
  · rename_i h
    have e := congrArg List.length h
    rw [List.length_map] at e
    dsimp only
    rw [if_neg]
    intro eq
    have he := congrArg (fun m : FreeMonoid A => m.toList.length) eq
    dsimp only at he
    rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, List.length_append, e] at he
    omega
  · exact (hn rfl).elim

omit [Fintype A] in
private theorem read_bound (a : Rows A R) :
    ∃ n, ∀ w : List A, n ≤ w.length → read w a = 0 := by
  let f : FreeMonoid A →₀ R := a
  let ℓ := fun m : FreeMonoid A => m.toList.length
  refine ⟨f.support.sup ℓ + 1, ?_⟩
  intro w h
  by_contra hn
  have mem : FreeMonoid.ofList w ∈ f.support := Finsupp.mem_support_iff.mpr hn
  have le : w.length ≤ f.support.sup ℓ := Finset.le_sup (f := ℓ) mem
  omega

private theorem step {C : Type} [Ring C] {x a : C} (ha : a*(1-x) = 1) (d : ℕ) :
    a*x^d = x^d + a*x^(d+1) := by
  have e : a = 1 + a*x := sub_eq_iff_eq_add.mp (by simpa only [mul_sub,mul_one] using ha)
  conv_lhs => rw [e, add_mul, one_mul, mul_assoc, ← pow_succ']

omit [Fintype A] in
private theorem iterate {x a : Rows A R} (ha : a*(1-x) = 1) (w : List A) (d : ℕ)
    (low : ∀ i < d, read w (x^i) = 0) : read w a = read w (a*x^d) := by
  induction d with
  | zero => rw [pow_zero,mul_one]
  | succ d ih =>
    rw [ih (fun i hi => low i (by omega))]
    rw [step ha, map_add, low d (by omega), zero_add]

/-- At the length of a surviving power, the equation a = 1 + a*x
would force a to contain exactly that power. -/
theorem no_left_inverse {s : List L} (hs : 0 < s.length)
    (live : ¬ IsNilpotent (packet v symbol s)) (a : Rows A R) :
    a * (1 - packet v symbol s) ≠ 1 := by
  intro ha
  obtain ⟨d,bound⟩ := read_bound a
  have nz : packet v symbol s ^ d ≠ 0 := fun h => live ⟨d,h⟩
  rw [packet_pow] at nz
  obtain ⟨w,hw,hit⟩ := (packet_ne_zero v symbol _).mp nz
  have len : w.length = d*s.length := by simpa [turns_length] using congrArg List.length hw
  have low (i : ℕ) (hi : i < d) : read w (packet v symbol s ^ i) = 0 := by
    rw [packet_pow,read_packet,if_neg]
    intro e
    have eq := congrArg List.length e
    rw [List.length_map,len,turns_length] at eq
    exact (Nat.mul_lt_mul_of_pos_right hi hs).ne eq.symm
  have far : read w (a * packet v symbol s ^ (d+1)) = 0 := by
    rw [packet_pow]
    apply short_read
    rw [len,turns_length]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) hs
  have e := iterate ha w d low
  rw [bound w (len.symm ▸ Nat.le_mul_of_pos_right d hs), step ha, map_add,
    far, add_zero, packet_pow, read_packet, if_pos hw] at e
  exact hit e.symm

end Length

section Representation

variable {C : Type} [Ring C] [_root_.Algebra 𝕜 C]

/-- The nonzero idempotent q projects onto a fixed line. -/
def HasProjection (x : C) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V)
    (ρ : C →ₐ[𝕜] Module.End 𝕜 V) (q : Module.End 𝕜 V),
    q ≠ 0 ∧ q*q = q ∧ ρ x * q = q

theorem projection {x : C} (h : ∀ a : C, a*(1-x) ≠ 1) : HasProjection x := by
  let I := Submodule.span C ({1-x} : Set C)
  let V := C ⧸ I
  let ξ : V := Submodule.Quotient.mk (1:C)
  have ne : ξ ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp he)
    exact h a ha
  let ρ : C →ₐ[𝕜] Module.End 𝕜 V := Algebra.lsmul 𝕜 𝕜 V
  have fixed : ρ x ξ = ξ := by
    change x • (Submodule.Quotient.mk (1:C) : C ⧸ I) = Submodule.Quotient.mk (1:C)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact ((Submodule.Quotient.eq I).mpr (Submodule.subset_span (Set.mem_singleton (1-x)))).symm
  let f := LinearMap.toSpanSingleton 𝕜 V ξ
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton 𝕜 V ne)
  have line (r : 𝕜) : g (f r) = r := LinearMap.congr_fun hg r
  let q := f.comp g
  refine ⟨V, inferInstance, inferInstance, ρ, q, ?_, ?_, ?_⟩
  · intro z
    have eq := LinearMap.congr_fun z (f 1)
    change f (g (f 1)) = 0 at eq
    rw [line, show f 1 = ξ by simp [f]] at eq
    exact ne eq
  · apply LinearMap.ext
    intro v
    exact congrArg f (line (g v))
  · apply LinearMap.ext
    intro v
    change ρ x (g v • ξ) = g v • ξ
    rw [map_smul, fixed]

/-- Forgetting idempotence gives the operator required by the marker equations. -/
theorem HasProjection.representation {x : C} (h : HasProjection x) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V)
      (ρ : C →ₐ[𝕜] Module.End 𝕜 V) (q : Module.End 𝕜 V),
      q ≠ 0 ∧ ρ x * q = q := by
  obtain ⟨V,v,m,ρ,q,nz,_,fix⟩ := h
  exact ⟨V,v,m,ρ,q,nz,fix⟩

theorem HasProjection.not_nilpotent {x : C} (h : HasProjection x) : ¬ IsNilpotent x := by
  obtain ⟨V,v,m,ρ,q,nz,_,fix⟩ := h
  have every (n : ℕ) : ρ (x^n) * q = q := by
    induction n with
    | zero => rw [pow_zero,map_one,one_mul]
    | succ n ih => rw [pow_succ',map_mul,mul_assoc,ih,fix]
  rintro ⟨n,hn⟩
  have e := every n
  rw [hn,map_zero,zero_mul] at e
  exact nz e.symm

end Representation


section Applications

variable {A R L : Type} [Ring R] [_root_.Algebra 𝕜 R] [Fintype A]
  (v : A → R) (symbol : A → L)

theorem packet_projection_iff {s : List L} (hs : 0 < s.length) :
    HasProjection (packet v symbol s) ↔ ¬ IsNilpotent (packet v symbol s) :=
  ⟨HasProjection.not_nilpotent, fun live => projection (no_left_inverse v symbol hs live)⟩

theorem packet_representation {s : List L} (hs : 0 < s.length)
    (live : ¬ IsNilpotent (packet v symbol s)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V)
      (ρ : Rows A R →ₐ[𝕜] Module.End 𝕜 V) (q : Module.End 𝕜 V),
      q ≠ 0 ∧ ρ (packet v symbol s) * q = q :=
  ((packet_projection_iff v symbol hs).mpr live).representation

variable {M : Machine} (r : Rules M) (p : List Bool) (k : ℕ)

theorem program_no_left_inverse (live : ¬ IsNilpotent (program r p k))
    (a : PowerWitness.Algebra r) : a * (1-program r p k) ≠ 1 := by
  letI := r.finite 0
  apply no_left_inverse (letter (r.T 0)) (fun a => r.view 0 a 0) _ live
  rw [period_length]
  positivity

theorem program_projection_iff :
    HasProjection (program r p k) ↔ ¬ IsNilpotent (program r p k) :=
  ⟨HasProjection.not_nilpotent, fun live => projection (program_no_left_inverse r p k live)⟩

theorem witness_nilpotent_iff :
    IsNilpotent (witness p) ↔ ∃ t, Interpreter.U p = some t := by
  have fit : p.length+2 ≤ 2^(p.length+4) :=
    le_trans (by omega : p.length+2 ≤ p.length+4) Nat.lt_two_pow_self.le
  have h : universalRules.M p = none ↔ Interpreter.U p = none :=
    Raw.Standard.Wiring.exists_rules.choose_spec p
  have e : (∃ t, Interpreter.U p = some t) ↔ ∃ t, universalRules.M p = some t := by
    cases e : universalRules.M p <;> cases f : Interpreter.U p <;> simp_all
  rw [e]
  exact program_nilpotent universalRules.implements fit (by omega)

/-- A fixed line exists precisely on programs which run forever. -/
theorem witness_projection_iff :
    HasProjection (witness p) ↔ Interpreter.U p = none := by
  rw [witness, program_projection_iff, ← witness, witness_nilpotent_iff]
  cases Interpreter.U p <;> simp

theorem witness_representation (live : Interpreter.U p = none) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module 𝕜 V)
      (ρ : PowerWitness.Algebra universalRules.levels →ₐ[𝕜] Module.End 𝕜 V)
      (q : Module.End 𝕜 V), q ≠ 0 ∧ ρ (witness p) * q = q :=
  ((witness_projection_iff p).mpr live).representation

end Applications

end ShortGroups.FixedVector
