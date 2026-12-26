import Gauss.PaperPolar

/-!
Proposition 2 for the coefficients of inverse powers of an actual unit
of ℤ[ν]. The norm, the adjoint, and both corrections are computed on
these very inputs. The normalization is η^(9j/2)/ν. All angle ranges
here are parameterized by real numbers.
-/

namespace Gauss.PaperPowers
open Real Filter Topology Descent Bridge Limit WeightLimit Optimal
noncomputable section

private theorem range_angles {B : Type} (f : Real.Angle → B) (g : ℝ → B)
    (he : ∀ φ : ℝ, g φ = f φ) : Set.range f = Set.range g := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.toReal,by rw [he,Real.Angle.coe_toReal]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,(he a).symm⟩

variable {n : ℤ} {ν : ℝ} {η : (cubicOrder ν)ˣ} {T : ℕ → Triple} {u v w : ℝ}

/-- The maximum is over the phase, with the placement of u,v,w held
fixed. Both the unsquared and squared limsups are identified. -/
theorem weighted (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0) (hs : u+v+w = 1) :
    let e := fun k : ℕ => scaled ν (unitValue η) n T u v w (m*k+N)
    let L := limsup (fun k => |e k|) atTop
    clusters e = Set.range (curve u v w) ∧
    IsGreatest (Set.range (fun φ : ℝ => |curve u v w φ|)) L ∧
    limsup (fun k => (e k)^2) atTop = L^2 ∧
    2*√3 ≤ L ∧ (L = 2*√3 ↔ u = 1/3 ∧ v = 1/3 ∧ w = 1/3) ∧
    ∀ ζ : ℂ, IsPrimitiveRoot ζ 3 →
      12 + 54*‖phasor ζ u v w‖^2 ≤ L^2 ∧ 2*√3 + 3*√3*‖phasor ζ u v w‖ ≤ L := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  rw [← ht] at hη hT ⊢
  obtain ⟨hr,φ,hφ,hreg⟩ := progression_data hν hi hη hu m N hm
  let e := fun k : ℕ => scaled ν (eval ν t) n T u v w (m*k+N)
  let L := limsup (fun k => |e k|) atTop
  let G := fun k : ℕ => response u v w (radius (eval ν t) (m*k+N),φ k)
  have he : e =ᶠ[atTop] G := by
    filter_upwards [hreg] with k hk
    exact (scaled_eq hν hi hη hu hT u v w _).trans (exact_response hk hs)
  have hc : clusters e = Set.range (curve u v w) := by
    rw [clusters_congr he]
    refine (compact_image hr hφ (response u v w) (response_cont u v w)).trans ?_
    exact range_angles _ _ fun a => by rw [response_zero,curve_eq hs]
  have hL : IsGreatest (Set.range (fun a => |profile u v w a|)) L := by
    have H := circle_maximum hr hφ (fun s => |response u v w s|)
      (fun a => (response_cont u v w a).abs) (fun _ => abs_nonneg _)
    have h' : L = limsup (fun k => |G k|) atTop :=
      limsup_congr (he.mono fun _ hk => congrArg abs hk)
    rw [h']
    simpa only [response_zero,G] using H
  have hM := WeightLimit.maximum hν hi hη hu m N hm hs
  obtain ⟨a,ha⟩ := hL.1
  have h0 : 0 ≤ L := ha ▸ abs_nonneg _
  have hsquare : powerLimsup ν n t m N u v w = L^2 := by
    apply hM.unique
    refine ⟨⟨a,by rw [← ha,sq_abs]⟩,?_⟩
    rintro _ ⟨b,rfl⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL.2 ⟨b,rfl⟩) 2
  have hm' := optimal_weights hν hi hη hu m N hm hs
  dsimp only at hm'
  rw [hsquare] at hm'
  have h12 : (2*√(3:ℝ))^2 = 12 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have heq : L = 2*√3 ↔ L^2 = 12 := by
    rw [← h12,sq_eq_sq₀ h0 (by positivity)]
  refine ⟨hc,?_,?_,?_,heq.trans hm'.2,?_⟩
  · rwa [← range_angles (fun a => |profile u v w a|) _ (fun a => congrArg abs (curve_eq hs a))]
  · refine Eq.trans ?_ hsquare
    apply limsup_congr
    exact Eventually.of_forall fun k => by dsimp only; rw [scaled_eq hν hi hη hu hT,sq_abs]
  · apply (sq_le_sq₀ (by positivity) h0).mp
    rw [h12]
    linarith only [hm'.1,spread_nonneg u v w]
  · intro ζ hζ
    constructor
    · rw [← peak_mean_square hζ hs]
      let b : Real.Angle := ((π/18:ℝ):Real.Angle)
      have hd (c : Real.Angle) : profile u v w c ^ 2 ≤ L^2 :=
        (hM.2 ⟨c,rfl⟩).trans_eq hsquare
      linarith only [hd b,hd (turn b),hd (turn (turn b))]
    · obtain ⟨b,hb,hgain⟩ := peak_gain hζ u v w
      have hd := (le_abs_self (profile u v w b)).trans (hL.2 ⟨b,rfl⟩)
      rw [profile_eq hs,hb] at hd
      linarith only [hd,hgain]

theorem joint (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0) :
    clusters (fun k : ℕ =>
      (scaled ν (unitValue η) n T 1 0 0 (m*k+N),
       scaled ν (unitValue η) n T (1/3) (1/3) (1/3) (m*k+N))) =
      Set.range (fun φ : ℝ => (J φ,H φ)) := by
  obtain ⟨t,ht,hu⟩ := unit_coefficients hν hi hη
  rw [← ht] at hη hT ⊢
  have hn : (n:ℝ) ≠ 0 := hν ▸ pow_ne_zero 3 hi.ne_zero
  obtain ⟨_,_,_,hr⟩ := progression_data hν hi hη hu m N hm
  refine Eq.trans ?_ ((error_curve hν hi hη hu m N hm).trans ?_)
  · apply clusters_congr
    filter_upwards [hr] with k hk
    rw [scaled_eq hν hi hη hu hT,scaled_eq hν hi hη hu hT,estimate_first,
      estimate_equal hn hk.coeff]
  · exact range_angles _ _ fun a => Prod.ext (J_eq a) (H_eq a)

theorem absolute_limsups (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0) :
    limsup (fun k : ℕ => |scaled ν (unitValue η) n T 1 0 0 (m*k+N)|) atTop = 12 ∧
    limsup (fun k : ℕ => |scaled ν (unitValue η) n T (1/3) (1/3) (1/3) (m*k+N)|) atTop =
      2*√3 := by
  have hmarg := weighted hν hi hη hT m N hm (u := 1) (v := 0) (w := 0) (by norm_num)
  have hav := weighted hν hi hη hT m N hm (u := 1/3) (v := 1/3) (w := 1/3) (by norm_num)
  refine ⟨hmarg.2.1.unique ?_,hav.2.2.2.2.1.mpr ⟨rfl,rfl,rfl⟩⟩
  refine ⟨⟨0,by norm_num [curve_first,J]⟩,?_⟩
  rintro _ ⟨φ,rfl⟩
  dsimp only
  rw [curve_first,J_eq]
  exact g_bound φ

theorem rational_correction_ne (hi : Irrational ν) (n : ℤ) (x : Triple) (p q r : ℚ) :
    corrected n x p q r ≠ ν := by
  let y := adj n x
  let A : ℚ := y.c
  let B : ℚ := y.b
  let C : ℚ := y.a
  let D : ℚ := Descent.norm n x
  let Q : ℚ := (B/A + C/B + n*A/C) / 3 -
    (p*(D^2/(9*B*C^2)) + q*(D^2/(9*n*A*B^2)) + r*(D^2/(9*n*C*A^2)))
  have he : corrected n x p q r = (Q:ℝ) := by
    unfold corrected Q A B C D y
    push_cast
    rfl
  rw [he]
  exact (hi.ne_rat Q).symm

/-- Neither absolute error ever vanishes. The two axis crossings give
unbounded gains in each direction even before normalization. -/
theorem relative_gains (hν : ν^3 = n) (hi : Irrational ν) (hη : 1 < unitValue η)
    (hT : InverseTable ν (unitValue η) T) (m N : ℕ) (hm : m ≠ 0) (K : ℝ) :
    let a := fun k : ℕ => |corrected n (T (m*k+N)) 1 0 0 - ν|
    let b := fun k : ℕ => |corrected n (T (m*k+N)) (1/3) (1/3) (1/3) - ν|
    (∀ k, 0 < a k ∧ 0 < b k) ∧
    (∃ᶠ k in atTop, K < b k / a k) ∧ (∃ᶠ k in atTop, K < a k / b k) := by
  let a := fun k : ℕ => |corrected n (T (m*k+N)) 1 0 0 - ν|
  let b := fun k : ℕ => |corrected n (T (m*k+N)) (1/3) (1/3) (1/3) - ν|
  have hp (k : ℕ) : 0 < a k ∧ 0 < b k := by
    constructor <;> apply abs_pos.mpr <;> apply sub_ne_zero.mpr
    · simpa only [Rat.cast_one,Rat.cast_zero] using rational_correction_ne hi n (T (m*k+N)) 1 0 0
    · simpa only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using
        rational_correction_ne hi n (T (m*k+N)) (1/3) (1/3) (1/3)
  let f := fun k : ℕ =>
    (scaled ν (unitValue η) n T 1 0 0 (m*k+N),
     scaled ν (unitValue η) n T (1/3) (1/3) (1/3) (m*k+N))
  have hc (α : Real.Angle) : MapClusterPt (g α,h α) atTop f := by
    change _ ∈ clusters f
    rw [show clusters f = _ from joint hν hi hη hT m N hm]
    exact ⟨α.toReal,by dsimp only; rw [J_eq,H_eq,Real.Angle.coe_toReal]⟩
  let s := fun k : ℕ => |unitValue η ^ (9*((m*k+N:ℕ):ℝ)/2) / ν|
  have hf (k : ℕ) : |(f k).1| = s k * a k ∧ |(f k).2| = s k * b k :=
    ⟨abs_mul _ _,abs_mul _ _⟩
  refine ⟨hp,?_,?_⟩
  · obtain ⟨α,hα⟩ := show (0:ℝ) ∈ Set.range g by rw [range_g]; norm_num
    have hh : h α ≠ 0 := no_common_zero α hα
    have hfreq := (hc α).frequently (p := fun x => K*|x.1| < |x.2|)
      ((show IsOpen {x : ℝ × ℝ | K*|x.1| < |x.2|} from
        isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa [hα] using abs_pos.mpr hh))
    refine hfreq.mono ?_
    intro k hk
    dsimp only at hk
    rw [(hf k).1,(hf k).2,mul_left_comm] at hk
    exact (lt_div_iff₀ (hp k).1).mpr (lt_of_mul_lt_mul_left hk (abs_nonneg _))
  · obtain ⟨α,hα⟩ := show (0:ℝ) ∈ Set.range h by
      rw [range_h,Set.mem_Icc]
      constructor <;> linarith [Real.sqrt_nonneg (3:ℝ)]
    have hh : g α ≠ 0 := fun h' => no_common_zero α h' hα
    have hfreq := (hc α).frequently (p := fun x => K*|x.2| < |x.1|)
      ((show IsOpen {x : ℝ × ℝ | K*|x.2| < |x.1|} from
        isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa [hα] using abs_pos.mpr hh))
    refine hfreq.mono ?_
    intro k hk
    dsimp only at hk
    rw [(hf k).1,(hf k).2,mul_left_comm] at hk
    exact (lt_div_iff₀ (hp k).2).mpr (lt_of_mul_lt_mul_left hk (abs_nonneg _))

/-- The input rows exist and are unique for every unit of the order
under the hypotheses of Proposition 2. -/
theorem canonical_table (hν : ν^3 = n) (hnc : ¬ ∃ m : ℤ, m^3 = n)
    (hη : 1 < unitValue η) : ∃! T, InverseTable ν (unitValue η) T :=
  table_exists hν (PaperOpening.irrational_root hν hnc) hη

/-- Proposition 2, the quantitative penalty and the two relative gains.
Here N may be zero since a finite initial segment has no bearing on the
assertions at infinity. The denominator assertion starts at j = 1. -/
theorem proposition_two (hν : ν^3 = n) (hn : 0 < n) (hnc : ¬ ∃ m : ℤ, m^3 = n)
    (hη : 1 < unitValue η) (hT : InverseTable ν (unitValue η) T)
    (m N : ℕ) (hm : m ≠ 0) :
    let i := fun k : ℕ => m*k+N
    let E := fun u v w k => scaled ν (unitValue η) n T u v w (i k)
    let L := fun u v w => limsup (fun k => |E u v w k|) atTop
    let a := fun k => |corrected n (T (i k)) 1 0 0 - ν|
    let b := fun k => |corrected n (T (i k)) (1/3) (1/3) (1/3) - ν|
    (∀ j : ℕ, 0 < j → let y := adj n (T j)
      Descent.norm n (T j) = 1 ∧ eval ν y = unitValue η ^ j ∧
      0 < y.a ∧ 0 < y.b ∧ 0 < y.c ∧ 1 + ν + ν^2 ≤ unitValue η ^ j) ∧
    clusters (fun k => (E 1 0 0 k,E (1/3) (1/3) (1/3) k)) =
      Set.range (fun φ : ℝ => (12*cos φ^3-4*√3*sin φ^3,3*cos (3*φ)+√3*sin (3*φ))) ∧
    L 1 0 0 = 12 ∧ L (1/3) (1/3) (1/3) = 2*√3 ∧
    (∀ u v w : ℝ, u+v+w = 1 →
      IsGreatest (Set.range (fun φ : ℝ => |curve u v w φ|)) (L u v w) ∧
      2*√3 ≤ L u v w ∧ (L u v w = 2*√3 ↔ u = 1/3 ∧ v = 1/3 ∧ w = 1/3) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ 3 →
        12 + 54*‖phasor ζ u v w‖^2 ≤ limsup (fun k => (E u v w k)^2) atTop ∧
        2*√3 + 3*√3*‖phasor ζ u v w‖ ≤ L u v w) ∧
    (∀ K : ℝ, (∃ᶠ k in atTop, K < b k / a k) ∧ (∃ᶠ k in atTop, K < a k / b k)) := by
  have hi := PaperOpening.irrational_root hν hnc
  obtain ⟨h₁,h₂⟩ := absolute_limsups hν hi hη hT m N hm
  refine ⟨fun _ hj => all_rows hν hi (root_ge_one hν hn) hη hT hj,
    joint hν hi hη hT m N hm,h₁,h₂,?_,fun K => (relative_gains hν hi hη hT m N hm K).2⟩
  intro u v w hs
  obtain ⟨_,hmax,hsquare,hmin,heq,hpen⟩ := weighted hν hi hη hT m N hm hs
  exact ⟨hmax,hmin,heq,fun ζ hζ =>
    ⟨(hpen ζ hζ).1.trans_eq hsquare.symm,(hpen ζ hζ).2⟩⟩

end
end Gauss.PaperPowers
