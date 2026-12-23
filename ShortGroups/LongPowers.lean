import ShortGroups.WordSystem

/-!
Arbitrarily high nilpotence indices from positions. Multiply the sum
of consecutive pieces on the left by an initial word. At every step
there is precisely one piece that can follow it.
-/

namespace ShortGroups.WordGrading
noncomputable section
open Transfer PowerWitness OddPhases Steinberg.Congruence Steinberg.Congruence.Offsets
variable {A : Type} {T : Table A}

theorem long_powers (ph : HasPhases T) (long : ¬ Bounded T) (n : ℕ) :
    ∃ a : Base T, aug T a = 0 ∧ a^n ≠ 0 := by
  obtain ⟨b,hb,_,⟨s⟩⟩ := ph (n+1)
  haveI : NeZero b := ⟨by omega⟩
  let L := s.n * b + 1
  have large : s.n ≤ L := (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans (Nat.le_succ _)
  have pos : 0 < L := s.positive.trans_le large
  have step : (L : ZMod b) = 1 := by simp [L]
  unfold Bounded at long
  push_neg at long
  obtain ⟨w,hw,hsize⟩ := long ((n+1)*L)
  let u := fun i : ℕ => w.take ((i+1)*L)
  let v := fun i : ℕ => (w.drop ((i+1)*L)).take L
  let W := value (letter T)
  have fits (i : ℕ) (hi : i ≤ n) : (i+1)*L ≤ w.length :=
    (Nat.mul_le_mul_right L (Nat.succ_le_succ hi)).trans hsize
  have len (i : ℕ) (hi : i ≤ n) : (u i).length = (i+1)*L :=
    List.length_take_of_le (fits i hi)
  have size (i : ℕ) (hi : i ≤ n) : s.n ≤ (u i).length := by
    rw [len i hi]
    exact large.trans (Nat.le_mul_of_pos_left L (Nat.succ_pos _))
  have piece (i : ℕ) (hi : i < n) : (v i).length = L := by
    have := fits (i+1) hi
    rw [Nat.succ_mul] at this
    apply List.length_take_of_le
    rw [List.length_drop]
    omega
  have join (i : ℕ) : u i ++ v i = u (i+1) := by
    unfold u v
    conv_rhs => rw [Nat.succ_mul (i+1),List.take_add]
  have live (i : ℕ) : T.Survives (u i) := by
    apply Table.Survives.prefix (y := w.drop ((i+1)*L))
    simpa [u] using hw
  have start (i : ℕ) (hi : i ≤ n) : s.start (u i) = s.start w := by
    have e : ([] : List A) ++ u i ++ w.drop ((i+1)*L) = w := by simp [u]
    simpa only [e,List.length_nil,Nat.cast_zero,add_zero] using
      s.inside [] (u i) (w.drop ((i+1)*L)) (by rw [e]; exact hw) (size i hi)
  have off (i j : ℕ) (hi : i < n) (hj : j < n) (ne : j ≠ i) : W (u i) * W (v j) = 0 := by
    have big : s.n ≤ (v j).length := by rw [piece _ hj]; exact large
    have matchj := (s.toLiteral.product (size j hj.le) big
      (by rw [join]; exact live _)).2.1
    have bad : s.toLiteral.finish (u i) ≠ s.start (v j) := by
      rw [← matchj,Literal.finish,Literal.finish,start _ hi.le,start _ hj.le,
        len _ hi.le,len _ hj.le,Nat.cast_mul,Nat.cast_mul,step,mul_one,mul_one]
      intro h
      have e := congrArg ZMod.val (add_left_cancel h)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e
      omega
    have zero := s.toLiteral.mismatch (size i hi.le) big bad
    have eq : W (u i ++ v j) = 0 := by
      exact by_contradiction fun e => zero ((letter_product T _).mp e)
    simpa only [W,value,List.map_append,List.prod_append] using eq
  let a := ∑ j ∈ Finset.range n, W (v j)
  have follow (i : ℕ) (hi : i ≤ n) : W (u 0) * a^i = W (u i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,←mul_assoc,ih (by omega)]
      unfold a
      rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · rw [←join]
        simp [W,value]
      · exact fun j hj ne => off i j hi (Finset.mem_range.mp hj) ne
  refine ⟨a,?_,?_⟩
  · rw [show a = _ from rfl,map_sum]
    exact Finset.sum_eq_zero fun j hj =>
      aug_word _ (by rw [piece _ (Finset.mem_range.mp hj)]; exact pos)
  · intro hn
    have e := follow n le_rfl
    rw [hn,mul_zero] at e
    exact (letter_product T _).mpr (live n) e.symm

end
end ShortGroups.WordGrading
