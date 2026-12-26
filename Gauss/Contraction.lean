import Gauss.Transcription

/-!
Erasing the norm at 26 and requiring real contraction at 25 gives
four arithmetic readings, two more than the bounded-norm theorem.
All four reconverge at 27. The extra readings use smaller divisors
at 25 than those indicated by the normalized table.
-/

namespace Gauss.Reconstruction
open Gauss.Descent Gauss.Ledger

/-- Positive magnitudes are used for both divisors in this predicate. -/
def Four (v : Triple) (D : ℤ) (w : Triple) (E : ℤ) : Prop :=
  (v = ⟨-9,1,1⟩ ∧ D = 10 ∧ w = ⟨-38,5,1⟩ ∧ E = 21) ∨
  (v = ⟨-19,1,1⟩ ∧ D = 10 ∧ w = ⟨-12,3,1⟩ ∧ E = 14) ∨
  (v = ⟨-19,1,1⟩ ∧ D = 5 ∧ w = ⟨-12,3,1⟩ ∧ E = 28) ∨
  (v = ⟨-9,-1,1⟩ ∧ D = 2 ∧ w = ⟨1,6,1⟩ ∧ E = 35)

instance (v : Triple) (D : ℤ) (w : Triple) (E : ℤ) : Decidable (Four v D w E) := by
  unfold Four
  infer_instance

private structure Bridge where
  v : Triple
  D : ℤ
  t : Triple
  M : ℤ
  s : ℤ
  u : ℤ
  A : ℤ
  B : ℤ

private def bridges : List Bridge := [
  ⟨⟨-12,0,1⟩,1,⟨196799896915,-82162537769,7276106944⟩,470,1,61,341,211⟩,
  ⟨⟨-11,0,1⟩,1,⟨193686017207,-78273919710,6410274723⟩,3500,1,2459,2461,3281⟩,
  ⟨⟨-9,-1,1⟩,2,⟨111478689426,-33691401942,394996111⟩,245,1,222,71,111⟩,
  ⟨⟨-7,-1,1⟩,2,⟨108364809718,-29802783883,-470836110⟩,545,1,269,311,86⟩,
  ⟨⟨-17,1,1⟩,2,⟨88435087197,-52359753886,7746943054⟩,1375,1,522,961,156⟩,
  ⟨⟨-15,1,1⟩,2,⟨85321207489,-48471135827,6881110833⟩,240,8,29,188,28⟩,
  ⟨⟨-19,1,1⟩,5,⟨36619586762,-22499348778,3445110110⟩,224,8,27,16,24⟩,
  ⟨⟨-14,1,1⟩,5,⟨33505707054,-18610730719,2579277889⟩,56,1,43,1,41⟩,
  ⟨⟨-19,1,1⟩,10,⟨18309793381,-11249674389,1722555055⟩,28,2,13,4,6⟩,
  ⟨⟨-9,1,1⟩,10,⟨15195913673,-7361056330,856722834⟩,21,1,10,4,5⟩ ]

private def starts : Bool :=
  (List.range 10).all fun j =>
    let D := (j:ℤ)+1
    if 10 % D = 0 then
    (List.range 11).all fun k =>
      let b := (k:ℤ)-5
      if 2*|b| ≤ D ∧ ((adj 41 alt25.t).c * b - (adj 41 alt25.t).b) % D = 0 then
      (List.range 81).all fun i =>
        let a := (i:ℤ)-40
        if (alt25.t.a + alt25.t.b*b + alt25.t.c*a)%D = 0 ∧
           |10000*a+34482*b+118902| < 10000*D+(|b|+1) then
          bridges.any fun p => decide (⟨a,b,1⟩ = p.v ∧ D = p.D)
        else true
      else true
    else true

private def follow (p : Bridge) : Bool :=
  (List.range p.M.toNat).all fun j =>
    let E := (j:ℤ)+1
    if p.M % E = 0 ∧ E^3 * 56 % p.M = 0 then
    (List.range (2*p.s+1).toNat).all fun k =>
      let b := (p.B%E + E*((k:ℤ)-p.s))/p.s
      if 2*|b| ≤ E ∧ ((adj 41 p.t).c * b - (adj 41 p.t).b) % E = 0 then
      (List.range (32*p.s+1).toNat).all fun i =>
        let a := (p.A%E + E*((i:ℤ)-16*p.s))/p.s
        if (p.t.a + p.t.b*b + p.t.c*a)%E = 0 then
          let w : Triple := ⟨a,b,1⟩
          if p.M * |norm 41 w| = E^3 * 56 then decide (Four p.v p.D w E)
          else true
        else true
      else true
    else true

private def checkBridge (p : Bridge) : Bool :=
  let q := adj 41 p.t
  decide (mul 41 alt25.t p.v = scale (-p.D) p.t ∧ 0 < p.t.a ∧
    |norm 41 p.t| = p.M ∧ 21 ≤ p.M ∧ 0 < p.s ∧ p.M ∣ p.u*q.c - p.s ∧
    p.M ∣ p.u*q.a - p.A ∧ p.M ∣ p.u*q.b - p.B) && follow p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 15000 in
private theorem certify_starts : starts = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 15000 in
private theorem certify_bridges : bridges.all checkBridge = true := by decide +kernel

variable {x y z v w : Triple} {d e : ℤ} {ν : ℝ}

private theorem first_choices (hν : ν^3 = 41) (h : Step alt25.t y v d)
    (hl : |eval ν v| < |(d:ℝ)|) : ∃ p ∈ bridges, v = p.v ∧ |d| = p.D := by
  have hd := h.dvd
  rw [show |norm 41 alt25.t| = 10 by decide] at hd
  have hd' := Int.le_of_dvd (by decide : (0:ℤ)<10) hd
  have hb := h.centered
  have hb' : |v.b| ≤ 5 := by omega
  have H := enclosure hν ⟨alt25.t,10,1,d,v.b,v.a⟩
  simp only [Entry.v, mid, err, show (⟨v.a,v.b,1⟩ : Triple) = v by
    exact Triple.ext rfl rfl h.monic.symm] at H
  rw [abs_sub_comm] at H
  have hmid := (abs_sub_abs_le_abs_sub _ _).trans H
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10000)] at hmid
  have hbound : |10000*v.a+34482*v.b+118902| < 10000*|d|+(|v.b|+1) := by
    have H' : |((10000*v.a+34482*v.b+118902:ℤ):ℝ)| <
        10000*|(d:ℝ)| + ((|v.b|+1:ℤ):ℝ) := by linarith
    exact_mod_cast H'
  have hab := abs_lt.mp hbound
  have hbb := abs_le.mp hb'
  have ha : -40 ≤ v.a ∧ v.a ≤ 40 := by omega
  have hd0 := abs_pos.mpr h.ne
  let j := (|d|-1).toNat
  have hj : (j:ℤ)+1 = |d| := by unfold j; omega
  have hj' := List.all_eq_true.mp certify_starts j (List.mem_range.mpr (by unfold j; omega))
  dsimp only at hj'
  rw [hj,if_pos (Int.emod_eq_zero_of_dvd hd)] at hj'
  let k := (v.b + 5).toNat
  have hk : (k:ℤ)-5 = v.b := by unfold k; omega
  have hk' := List.all_eq_true.mp hj' k (List.mem_range.mpr (by unfold k; omega))
  rw [hk, if_pos ⟨hb, Int.emod_eq_zero_of_dvd h.slope⟩] at hk'
  let i := (v.a + 40).toNat
  have hi : (i:ℤ)-40 = v.a := by unfold i; omega
  have hi' := List.all_eq_true.mp hk' i (List.mem_range.mpr (by unfold i; omega))
  rw [hi,if_pos ⟨Int.emod_eq_zero_of_dvd h.constant,hbound⟩,
    show (⟨v.a,v.b,1⟩ : Triple) = v by exact Triple.ext rfl rfl h.monic.symm] at hi'
  simpa only [List.any_eq_true, decide_eq_true_eq] using hi'

private theorem Step.constant_residue (h : Step x y v d) :
    |d| ∣ (adj 41 x).c * v.a - (adj 41 x).a := by
  rw [abs_dvd]
  refine ⟨x.b*y.b-x.a*y.c, ?_⟩
  have hb := congrArg Triple.b h.product
  have hc := congrArg Triple.c h.product
  simp only [mul, scale, h.monic] at hb hc
  simp only [adj]
  linear_combination x.b * hb - x.a * hc

private theorem residue {P Q D M u s A a : ℤ} (hD : D ∣ M)
    (h : D ∣ P*a-Q) (hc : M ∣ u*P-s) (ha : M ∣ u*Q-A) : (s*a)%D = A%D := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have ht := dvd_sub (dvd_add (dvd_mul_of_dvd_right h u) (hD.trans ha))
    (dvd_mul_of_dvd_left (hD.trans hc) a)
  convert ht using 1
  ring

private theorem index {a D A s L : ℤ} (hD : 0 < D) (hs : 0 < s)
    (hb : |a| ≤ L*D) (he : (s*a)%D = A%D) :
    ∃ i : ℕ, i < (2*L*s+1).toNat ∧ (A%D+D*((i:ℤ)-L*s))/s = a := by
  have h₁ : -(L*s) ≤ (s*a)/D := by
    apply (Int.le_ediv_iff_mul_le hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hs.le]
  have h₂ : (s*a)/D ≤ L*s := by
    apply Int.ediv_le_of_le_mul hD
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hs.le]
  let i := ((s*a)/D + L*s).toNat
  have hi : (i:ℤ)-L*s = (s*a)/D := by unfold i; omega
  refine ⟨i, ?_, ?_⟩
  · rw [show 2*L*s = 2*(L*s) by ring]
    unfold i
    omega
  · rw [hi, ← he, Int.emod_add_mul_ediv, Int.mul_ediv_cancel_left a hs.ne']

private theorem last_bound (h : Step y z w e) (hy : 21 ≤ |norm 41 y|)
    (hz : |norm 41 z| = 56) : |w.a| ≤ 16*|e| := by
  have he := abs_pos.mpr h.ne
  have he1 : 1 ≤ |e| := by omega
  have he3 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) he1 3
  have hb : |w.b| ≤ |e| := by linarith [h.centered, abs_nonneg w.b]
  have hb3 := pow_le_pow_left₀ (abs_nonneg _) hb 3
  have hn : |norm 41 w| ≤ 3*|e|^3 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < |norm 41 y|)
    rw [norm_step h.product,hz]
    nlinarith [mul_le_mul_of_nonneg_right hy (show 0 ≤ |e|^3 by positivity)]
  have hid : w.a^3 = norm 41 w + (-(41*w.b^3)) + (-1681) + 123*w.a*w.b := by
    simp only [Descent.norm,h.monic]
    ring
  have hu : |w.a|^3 ≤ 3*|e|^3 + 41 * |e|^3 + 1681 + 123*|w.a| * |e| := by
    rw [← abs_pow,hid]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (abs_add_le ..).trans (add_le_add ?_ (by norm_num))
      refine (abs_add_le ..).trans (add_le_add hn ?_)
      rw [abs_neg,abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<41)]
      exact mul_le_mul_of_nonneg_left hb3 (by decide)
    · rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ)<123)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
  by_contra! hgt
  have hpos : 0 ≤ |w.a|^2 + 16*|e| * |w.a| + 256*|e|^2 - 123*|e| := by
    nlinarith [mul_nonneg he.le (abs_nonneg w.a)]
  have hsq := mul_le_mul_of_nonneg_right he1 (show 0 ≤ |e|^2 by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hgt.le) hpos]

private theorem certified {p : Bridge} (hp : p ∈ bridges) (h : Step p.t z w e)
    (hz : |norm 41 z| = 56) : Four p.v p.D w |e| := by
  have H := List.all_eq_true.mp certify_bridges p hp
  simp only [checkBridge, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨_,_,hy,hm,hs,hc,ha,hb⟩,cert⟩ := H
  have hD := h.dvd
  rw [hy] at hD
  have he := norm_step h.product
  rw [hy,hz] at he
  have he0 := abs_pos.mpr h.ne
  have hD' := Int.le_of_dvd (by omega : 0 < p.M) hD
  have ha' := last_bound h (by omega) hz
  have hb' : |w.b| ≤ 1*|e| := by linarith [h.centered,abs_nonneg w.b]
  obtain ⟨i,hi,hi'⟩ := index he0 hs ha' (residue hD h.constant_residue hc ha)
  obtain ⟨k,hk,hk'⟩ := index he0 hs hb' (residue hD h.slope hc hb)
  norm_num only [one_mul, Nat.reduceMul, Int.reduceMul] at hi hk hk'
  let j := (|e|-1).toNat
  have hj : (j:ℤ)+1 = |e| := by unfold j; omega
  have hj' := List.all_eq_true.mp cert j (List.mem_range.mpr (by unfold j; omega))
  dsimp only at hj'
  have hd : p.M ∣ |e|^3 * 56 := ⟨_,he.symm⟩
  rw [hj,if_pos ⟨Int.emod_eq_zero_of_dvd hD, Int.emod_eq_zero_of_dvd hd⟩] at hj'
  have Hk := List.all_eq_true.mp hj' k (List.mem_range.mpr hk)
  rw [hk',if_pos ⟨h.centered, Int.emod_eq_zero_of_dvd h.slope⟩] at Hk
  have Hi := List.all_eq_true.mp Hk i (List.mem_range.mpr hi)
  rw [hi',if_pos (Int.emod_eq_zero_of_dvd h.constant),
    show (⟨w.a,w.b,1⟩ : Triple) = w by exact Triple.ext rfl rfl h.monic.symm,if_pos he] at Hi
  exact of_decide_eq_true Hi

/-- All contracting first links followed by a centered monic link
to norm 56. No upper bound on the intermediate norm is used. -/
theorem contracting_four (hν : ν^3 = 41) (h : Step alt25.t y v d)
    (hp : 0 < y.a) (hl : |eval ν v| < |(d:ℝ)|) (h' : Step y z w e)
    (hz : |norm 41 z| = 56) : Four v |d| w |e| := by
  obtain ⟨p,hp',hv,hd⟩ := first_choices hν h hl
  have H := List.all_eq_true.mp certify_bridges p hp'
  simp only [checkBridge, Bool.and_eq_true, decide_eq_true_eq] at H
  subst v
  have Hs := signs (h.product.symm.trans H.1.1) (by rw [← hd, abs_neg, abs_abs]) h.ne hp H.1.2.1
  rw [Hs.2] at h'
  rw [hd]
  exact certified hp' h' hz

private theorem joined (h : Step alt25.t y v d) (h' : Step y z w e)
    (hz : 0 < z.a) (hc : Four v |d| w |e|) : z = (record false 27).t := by
  have H : mul 41 (mul 41 alt25.t v) w = scale (d*e) z := by
    rw [h.product]
    calc
      _ = scale d (mul 41 y w) := by ext <;> simp only [mul,scale] <;> ring
      _ = _ := by rw [h'.product]; ext <;> simp only [scale] <;> ring
  have H' : mul 41 (mul 41 alt25.t v) w = scale (|d| * |e|) (record false 27).t := by
    rcases hc with ⟨rfl,h₁,rfl,h₂⟩ | ⟨rfl,h₁,rfl,h₂⟩ | ⟨rfl,h₁,rfl,h₂⟩ | ⟨rfl,h₁,rfl,h₂⟩ <;>
      rw [h₁,h₂] <;> decide
  exact (signs (H.symm.trans H') (by rw [← abs_mul,abs_abs])
    (mul_ne_zero h.ne h'.ne) hz (by decide)).2

private theorem next_norm (h : Step alt25.t y v d) (hc : Four v |d| w |e|) :
    (|norm 41 y| = 21 ∧ |d| = 10) ∨ (|norm 41 y| = 28 ∧ |d| = 10) ∨
    (|norm 41 y| = 224 ∧ |d| = 5) ∨ (|norm 41 y| = 245 ∧ |d| = 2) := by
  have H := norm_step h.product
  rw [show |norm 41 alt25.t| = 10 by decide] at H
  rcases hc with ⟨rfl,h₁,rfl,_⟩ | ⟨rfl,h₁,rfl,_⟩ | ⟨rfl,h₁,rfl,_⟩ | ⟨rfl,h₁,rfl,_⟩ <;>
    rw [h₁] at H <;> norm_num [Descent.norm] at H ⊢ <;> omega

/-- All supplied norms except that at index 26, with just the real
contraction inequality at index 25. -/
structure Contracting (ν : ℝ) (T V : ℕ → Triple) (D : ℕ → ℤ) : Prop extends Chain T V D where
  norms : ∀ i, 1 ≤ i → i ≤ 30 → i ≠ 25 → |norm 41 (T (i+1))| = (record false (i+1)).M
  small : |eval ν (V 25)| < |(D 25:ℝ)|

variable {T V : ℕ → Triple} {D : ℕ → ℤ}

private theorem Contracting.first (h : Contracting ν T V D) :
    Step alt25.t (T 26) (V 25) (D 25) := by
  have H := recover_prefix (alt := false) h.toChain (by decide : 25 ≤ 31)
    (fun j ha hb => h.norms j ha (by omega) (by omega)) (by decide : 1 ≤ 25) (le_refl 25)
  have he : T 25 = alt25.t := H.trans (by decide)
  have hs := h.step 25 (by decide) (by decide)
  rw [he] at hs
  exact hs

/-- A contraction in place of the norm bound admits exactly two
additional divisor pairs. Even these meet the table at line 27. -/
theorem contracted (hν : ν^3 = 41) (h : Contracting ν T V D) :
    Four (V 25) |D 25| (V 26) |D 26| ∧
    ((|norm 41 (T 26)| = 21 ∧ |D 25| = 10) ∨ (|norm 41 (T 26)| = 28 ∧ |D 25| = 10) ∨
    (|norm 41 (T 26)| = 224 ∧ |D 25| = 5) ∨ (|norm 41 (T 26)| = 245 ∧ |D 25| = 2)) ∧
    T 27 = (record false 27).t ∧ T 31 = scale (-1) FortyOne.w := by
  have hs := h.step 26 (by decide) (by decide)
  have hz : |norm 41 (T 27)| = 56 :=
    (h.norms 26 (by decide) (by decide) (by decide)).trans (by decide)
  have hc := contracting_four hν h.first (h.positive 25 (by decide) (by decide)) h.small hs hz
  have hj := joined h.first hs (h.positive 26 (by decide) (by decide)) hc
  refine ⟨hc,next_norm h.first hc,hj,?_⟩
  have tail (i : ℕ) (hi : 27 ≤ i) (hj' : i ≤ 31) : T i = (record false i).t := by
    induction i, hi using Nat.le_induction with
    | base => exact hj
    | succ i hi ih =>
      have H := h.step i (by omega) (by omega)
      rw [ih (by omega)] at H
      exact (recover false (by omega : 1 ≤ i) (by omega) H (h.positive i (by omega) (by omega))
        (h.norms i (by omega) (by omega) (by omega))).2.2
  exact (tail 31 (by decide) (by decide)).trans (by decide)

/-- With the lower divisor bound used in Gap and primitive intermediate
output, the original dichotomy holds without any bound on the norm. -/
theorem contracting_two (hν : ν^3 = 41) (h : Contracting ν T V D)
    (hd : 3 ≤ |D 25|) (hp : Primitive (T 26)) :
    Reads false T V D ∨ Reads true T V D := by
  refine two_readings h.toChain ⟨?_,h.norms⟩
  obtain ⟨hc,hm,_⟩ := contracted hν h
  have hd5 : |D 25| ≠ 5 := by
    intro he
    have hv : V 25 = ⟨-19,1,1⟩ := by
      rcases hc with ⟨_,h₁,_⟩ | ⟨_,h₁,_⟩ | ⟨h₁,_⟩ | ⟨_,h₁,_⟩
      · omega
      · omega
      · exact h₁
      · omega
    have hs := h.first.product
    rw [hv] at hs
    have he' : mul 41 alt25.t ⟨-19,1,1⟩ = scale (-5) (scale 2 alt26.t) := by decide
    have ht := (signs (hs.symm.trans he') (by rw [he]; decide) h.first.ne
      (h.positive 25 (by decide) (by decide)) (by decide)).2
    rw [ht,primitive_iff_content] at hp
    exact (by decide : content (scale 2 alt26.t) ≠ 1) hp
  omega

private theorem small_multiplier (hν : ν^3 = 41) (a b d : ℤ)
    (h : |10000*a+34482*b+118902|+(|b|+1) < 10000 * |d|) :
    |eval ν ⟨a,b,1⟩| < |(d:ℝ)| := by
  have H := (abs_sub_abs_le_abs_sub _ _).trans (enclosure hν ⟨alt25.t,10,1,d,b,a⟩)
  simp only [Entry.v,mid,err] at H
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10000)] at H
  have H' : |((10000*a+34482*b+118902:ℤ):ℝ)| + ((|b|+1:ℤ):ℝ) < 10000 * |(d:ℝ)| := by
    exact_mod_cast h
  linarith

/-- Both extra readings give contraction at *every* step. The path
through 224 has content two at 26. The path through 245 is primitive
there but uses divisor magnitude two at 25. -/
theorem additional_readings (hν : ν^3 = 41) (k : Bool) :
    ∃ (T V : ℕ → Triple) (D : ℕ → ℤ),
      Contracting ν T V D ∧ (∀ i, 1 ≤ i → i ≤ 30 → |eval ν (V i)| < |(D i:ℝ)|) ∧
      |norm 41 (T 26)| = (if k then 245 else 224) ∧
      content (T 26) = (if k then 1 else 2) ∧
      D 25 = (if k then -2 else -5) ∧ D 26 = (if k then -35 else -28) ∧
      V 25 = (if k then ⟨-9,-1,1⟩ else ⟨-19,1,1⟩) ∧
      V 26 = (if k then ⟨1,6,1⟩ else ⟨-12,3,1⟩) ∧
      (∀ alt, ¬Reads alt T V D) := by
  let T (i : ℕ) := if i = 26 then
    (if k then (⟨111478689426,-33691401942,394996111⟩ : Triple) else scale 2 alt26.t)
    else (record false i).t
  let V (i : ℕ) := if i = 25 then (if k then (⟨-9,-1,1⟩ : Triple) else ⟨-19,1,1⟩)
    else if i = 26 then (if k then (⟨1,6,1⟩ : Triple) else ⟨-12,3,1⟩) else (record false i).v
  let D (i : ℕ) := if i = 25 then (if k then (-2:ℤ) else -5)
    else if i = 26 then (if k then (-35:ℤ) else -28) else (record false i).d
  have small (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 30) : |eval ν (V i)| < |(D i:ℝ)| := by
    by_cases h : i = 25
    · subst i
      cases k
      · exact small_multiplier hν (-19) 1 (-5) (by decide)
      · exact small_multiplier hν (-9) (-1) (-2) (by decide)
    by_cases m : i = 26
    · subst i
      cases k
      · exact small_multiplier hν (-12) 3 (-28) (by decide)
      · exact small_multiplier hν 1 6 (-35) (by decide)
    simpa only [V,D,if_neg h,if_neg m] using ((checked false hi hj).real hν).1
  refine ⟨T,V,D,⟨⟨by cases k <;> decide,?_,?_⟩,?_,small 25 (by decide) (by decide)⟩,small,
    by cases k <;> decide,by cases k <;> decide,rfl,rfl,rfl,rfl,?_⟩
  · intro i hi hj
    by_cases h : i = 25
    · subst i; cases k <;> exact ⟨by decide,rfl,by decide,by decide⟩
    by_cases m : i = 26
    · subst i; cases k <;> exact ⟨by decide,rfl,by decide,by decide⟩
    simpa only [T,V,D,if_neg h,if_neg m,if_neg (by omega : i+1 ≠ 26)] using
      (checked false hi hj).link
  · intro i hi hj
    by_cases h : i = 25
    · subst i; cases k <;> decide
    simpa only [T,if_neg (by omega : i+1 ≠ 26)] using (checked false hi hj).positive
  · intro i hi hj h
    simpa only [T,if_neg (by omega : i+1 ≠ 26)] using (checked false hi hj).output
  · intro alt H
    exact (by cases alt <;> cases k <;> decide : T 26 ≠ (record alt 26).t)
      (H 26 (by decide) (by decide)).1

end Gauss.Reconstruction
