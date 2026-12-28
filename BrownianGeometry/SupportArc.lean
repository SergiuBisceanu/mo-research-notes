import BrownianGeometry.SupportJordan

/-! # The two open semicircles in Schoenflies coordinates -/

open Filter MeasureTheory ProbabilityTheory Set Metric Real Topology

namespace BrownianGeometry
namespace Jordan

variable (e : ℂ ≃ₜ ℂ) {z : ℂ} {a : ℝ}

theorem point_continuous (a : ℝ) : Continuous (point e a) := by
  have hn : ∀ t : ℝ, (↑(Real.sqrt (1 + t^2)) : ℂ) ≠ 0 :=
    fun t => Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : Continuous (fun t : ℝ => (⟨a,t⟩ : ℂ)) := by
    have eq : (fun t : ℝ => (⟨a,t⟩ : ℂ)) = fun t : ℝ => ↑a + ↑t * Complex.I := by
      funext t
      exact (Complex.re_add_im (⟨a,t⟩ : ℂ)).symm
    rw [eq]
    fun_prop
  exact e.symm.continuous.comp (hc.div (by fun_prop) hn)

theorem point_re (a t : ℝ) :
    (e (point e a t)).re = a / √(1+t^2) := by simp [point,Complex.div_ofReal_re]

theorem point_im (a t : ℝ) :
    (e (point e a t)).im = t / √(1+t^2) := by simp [point,Complex.div_ofReal_im]

theorem point_edge (ha : |a| = 1) (t : ℝ) : point e a t ∈ frontier (region e) := by
  have he : a*a = 1 := by rw [← sq,← sq_abs,ha,one_pow]
  rw [frontier_iff,point,e.apply_symm_apply,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Complex.norm_def,Complex.normSq_apply]
  change √(a*a+t*t) / √(1+t^2) = 1
  rw [he,← sq, div_self (by positivity)]

theorem point_left (t : ℝ) : point e (-1) t ∈ leftArc e :=
  ⟨point_edge e (by norm_num) t,by rw [point_re]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩

theorem point_right (t : ℝ) : point e 1 t ∈ rightArc e :=
  ⟨point_edge e (by norm_num) t,by rw [point_re];positivity⟩

theorem position_point (ha : |a| = 1) (t : ℝ) : position e (point e a t) = t := by
  rw [position,point_re,point_im,abs_div,ha,abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp

theorem edge_sq (hz : z ∈ frontier (region e)) :
    (e z).re^2 + (e z).im^2 = 1 := by
  have he := (frontier_iff e).mp hz
  have h := Complex.normSq_eq_norm_sq (e z)
  rw [Complex.normSq_apply,he,one_pow,← sq,← sq] at h
  exact h

theorem point_position (hz : z ∈ frontier (region e)) (nz : (e z).re ≠ 0)
    (ha : a * |(e z).re| = (e z).re) : point e a (position e z) = z := by
  have pos := abs_pos.mpr nz
  have eq : √(1 + position e z ^ 2) = 1 / |(e z).re| := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [position,div_pow,div_pow,sq_abs]
    field_simp
    linarith [edge_sq e hz]
  apply e.injective
  apply Complex.ext
  · rw [point_re,eq,one_div,div_inv_eq_mul,ha]
  rw [point_im,eq,one_div,div_inv_eq_mul,position,div_mul_cancel₀ _ pos.ne']

theorem point_position_left (hz : z ∈ leftArc e) :
    point e (-1) (position e z) = z :=
  point_position e hz.1 hz.2.ne (by rw [abs_of_neg hz.2,neg_one_mul,neg_neg])

theorem point_position_right (hz : z ∈ rightArc e) :
    point e 1 (position e z) = z :=
  point_position e hz.1 hz.2.ne' (by rw [abs_of_pos hz.2,one_mul])

theorem position_measurable : Measurable (position e) :=
  (Complex.continuous_im.comp e.continuous).measurable.div
    (Complex.continuous_re.comp e.continuous).abs.measurable

theorem position_continuous (h : (e z).re ≠ 0) : ContinuousAt (position e) z :=
  (Complex.continuous_im.comp e.continuous).continuousAt.div
    (Complex.continuous_re.comp e.continuous).abs.continuousAt (abs_ne_zero.mpr h)

theorem arcs_cover (hz : z ∈ frontier (region e)) (hp : z ≠ e.symm (-Complex.I))
    (hq : z ≠ e.symm Complex.I) : z ∈ leftArc e ∪ rightArc e := by
  rcases lt_trichotomy (e z).re 0 with lt | eq | gt
  · exact Or.inl ⟨hz,lt⟩
  · have hi : (e z).im ^ 2 = (1:ℝ)^2 := by
      have hh := edge_sq e hz
      rw [eq] at hh
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with u | u
    · exact (hq (e.eq_symm_apply.mpr (Complex.ext eq u))).elim
    exact (hp (e.eq_symm_apply.mpr (Complex.ext (by simp [eq]) (by simp [u])))).elim
  exact Or.inr ⟨hz,gt⟩

theorem left_open (hz : z ∈ leftArc e) : leftArc e ∈ 𝓝[frontier (region e)] z :=
  inter_mem_nhdsWithin _ ((isOpen_lt (Complex.continuous_re.comp e.continuous)
    (continuous_const (y := 0))).mem_nhds hz.2)

theorem right_open (hz : z ∈ rightArc e) : rightArc e ∈ 𝓝[frontier (region e)] z :=
  inter_mem_nhdsWithin _ ((isOpen_lt (continuous_const (y := 0))
    (Complex.continuous_re.comp e.continuous)).mem_nhds hz.2)

theorem measurable_right : MeasurableSet (rightArc e) := isClosed_frontier.measurableSet.inter
  (isOpen_lt (continuous_const (y := 0)) (Complex.continuous_re.comp e.continuous)).measurableSet

theorem measurable_left : MeasurableSet (leftArc e) := isClosed_frontier.measurableSet.inter
  (isOpen_lt (Complex.continuous_re.comp e.continuous) (continuous_const (y := 0))).measurableSet

end Jordan

end BrownianGeometry
