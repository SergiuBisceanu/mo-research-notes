import MOResearchNotes.SixProductsForms

/-! The integral isometries of the six-product form preserving its positive
cone. Reduction of (1,1,1,1) leaves a finite permutation calculation. -/
namespace MOResearchNotes.SixProducts.Groups

private def ones : Point := fun _ => 1
private def axis (i : Fin 4) : Point := fun j => if i=j then 1 else 0
private def polar (x y : Point) := products (x+y)-products x-products y

private theorem at_ones (x : Point) : polar ones x = 3*height x := by
  simp [polar,products,ones,height]; ring

private theorem at_axis (x : Point) (i : Fin 4) : polar x (axis i) = height x-x i := by
  fin_cases i <;> simp +decide [polar,products,axis,height,Fin.isValue] <;> ring

def latticeIsometries : Subgroup Maps where
  carrier := {g | (∀ x y : Point, g (x+y) = g x + g y) ∧ ∀ x, products (g x) = products x}
  one_mem' := ⟨fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨fun x y => by change g (h (x+y)) = g (h x) + g (h y); rw [hh.1,hg.1],
    fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  inv_mem' {g} hg := ⟨fun x y => by apply g.injective; simp [hg.1], fun x => by
    simpa using (hg.2 (g⁻¹ x)).symm⟩

private theorem w_iso : W ≤ latticeIsometries := by
  apply (Subgroup.closure_le (K := _)).mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨fun x y => ?_, reflect_products i⟩
  funext j
  by_cases h : i=j <;> simp [R,reflect,h] <;> ring

private theorem preserves_polar {g : Maps} (hg : g ∈ latticeIsometries) (x y : Point) :
    polar (g x) (g y) = polar x y := by
  obtain ⟨ha,hp⟩ := hg
  rw [polar,← ha,hp,hp,hp]; rfl

private theorem fixed_ones {g : Maps} (hg : g ∈ latticeIsometries) (hc : Chamber (g ones)) :
    g ones = ones := by
  let y := g ones
  have hp : products y = 6 := (hg.2 ones).trans (by decide)
  have hc' (i : Fin 4) := hc i
  have hd (i : Fin 4) : (3 : ℤ) ∣ height y-y i := by
    refine ⟨height (g.symm (axis i)), ?_⟩
    rw [← at_axis, ← at_ones]
    simpa [y] using preserves_polar hg ones (g.symm (axis i))
  have pos (i : Fin 4) : 0 < y i := by
    by_contra! h
    have hz : y i = 0 := le_antisymm h (hc i)
    have hdiv : (3 : ℤ) ∣ height y := by simpa [hz] using hd i
    have allD (j : Fin 4) : (3 : ℤ) ∣ y j := by
      have hh := dvd_sub hdiv (hd j)
      simpa using hh
    obtain ⟨a,ha⟩ := allD 0
    obtain ⟨b,hb⟩ := allD 1
    obtain ⟨c,hc⟩ := allD 2
    obtain ⟨d,hd'⟩ := allD 3
    have eq : (9 : ℤ)*(a*b+a*c+a*d+b*c+b*d+c*d) = 6 := by
      rw [← hp]; simp only [products,ha,hb,hc,hd']; ring
    omega
  have all1 (a b c d : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (hp : a*b+a*c+a*d+b*c+b*d+c*d = 6) : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
    have ab : a ≤ a*b := by nlinarith [mul_nonneg ha.le (show 0 ≤ b-1 by omega)]
    have bc : b ≤ b*c := by nlinarith [mul_nonneg hb.le (show 0 ≤ c-1 by omega)]
    have cd : c ≤ c*d := by nlinarith [mul_nonneg hc.le (show 0 ≤ d-1 by omega)]
    have ad : d ≤ a*d := by nlinarith [mul_nonneg hd.le (show 0 ≤ a-1 by omega)]
    have ac : 0 < a*c := mul_pos ha hc
    have bd : 0 < b*d := mul_pos hb hd
    omega
  obtain ⟨a,b,c,d⟩ := all1 _ _ _ _ (pos 0) (pos 1) (pos 2) (pos 3) hp
  change y = ones
  funext i; fin_cases i <;> assumption

private theorem axis_characterization {x : Point} (hh : height x = 1) (hp : products x = 0) :
    ∃ i, x = axis i := by
  have f (i : Fin 4) : 0 ≤ x i * (x i - 1) := by
    rcases le_or_gt (x i) 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have eq : x 0*(x 0-1)+x 1*(x 1-1)+x 2*(x 2-1)+x 3*(x 3-1)=0 := by
    unfold height at hh; unfold products at hp; nlinarith [congrArg (fun z : ℤ => z^2) hh]
  have zeroone (i : Fin 4) : x i = 0 ∨ x i = 1 := by
    have h0 := f 0; have h1 := f 1; have h2 := f 2; have h3 := f 3
    have hz : x i * (x i-1) = 0 := by fin_cases i <;> dsimp <;> omega
    rcases mul_eq_zero.mp hz with h|h <;> omega
  rcases zeroone 0 with h0|h0 <;> rcases zeroone 1 with h1|h1 <;>
    rcases zeroone 2 with h2|h2 <;> rcases zeroone 3 with h3|h3 <;>
    simp_all [height] <;> first
    | solve | refine ⟨0,?_⟩; funext i; fin_cases i <;> simp_all [axis]
    | solve | refine ⟨1,?_⟩; funext i; fin_cases i <;> simp_all [axis]
    | solve | refine ⟨2,?_⟩; funext i; fin_cases i <;> simp_all [axis]
    | solve | refine ⟨3,?_⟩; funext i; fin_cases i <;> simp_all [axis]

private theorem stabilizer_ones {g : Maps} (hg : g ∈ latticeIsometries) (h1 : g ones = ones) : g ∈ S := by
  classical
  have hh (x : Point) : height (g x) = height x := by
    have eq := preserves_polar hg ones x
    rw [h1,at_ones,at_ones] at eq
    omega
  have axes (i : Fin 4) : ∃ j, g (axis i) = axis j := by
    apply axis_characterization
    · rw [hh]; fin_cases i <;> decide
    · rw [hg.2]; fin_cases i <;> decide
  choose p hp using axes
  have inject : Function.Injective p := by
    intro i j h
    have ha := g.injective ((hp i).trans ((congrArg axis h).trans (hp j).symm))
    by_contra ne
    exact ne (Eq.symm (by simpa [axis] using congrFun ha i))
  let s := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inject)
  refine ⟨s,Equiv.ext fun x => funext fun j => ?_⟩
  obtain ⟨i,rfl⟩ := s.surjective j
  have eq := preserves_polar hg x (axis i)
  rw [hp,at_axis,at_axis,hh] at eq
  change x (s.symm (s i)) = g x (p i)
  rw [s.symm_apply_apply]
  omega

/-- All integral additive automorphisms preserving the six-product quadratic
form and the forward cone belong to the five-generator substitution group. -/
theorem mem_gamma_of_isometry {g : Maps} (hg : g ∈ latticeIsometries)
    (hf : Forward (g (fun _ => 1))) : g ∈ Gamma := by
  obtain ⟨y,⟨p,hc⟩,_⟩ := unique_orbit_representative _ hf
  obtain ⟨w,hw⟩ := group_of_path p
  let t : Maps := w.val.val*g
  have ht : t ∈ latticeIsometries := latticeIsometries.mul_mem (w_iso w.property) hg
  have hy : t ones = y := hw
  have hs := stabilizer_ones ht (fixed_ones ht (hy ▸ hc))
  have ht' : t ∈ Gamma := gamma_eq ▸ (show S ≤ S ⊔ W from le_sup_left) hs
  have hh := Gamma.mul_mem (Gamma.inv_mem w.val.property) ht'
  simpa [t] using hh

end MOResearchNotes.SixProducts.Groups
