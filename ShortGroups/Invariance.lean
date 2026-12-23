import ShortGroups.Comparison

/-!
Changing the universal clock costs a constant number of program bits.
The padding in `Interpreter.U` causes no change to the argument of a
busy-beaver bound beyond this constant. The comparison of clocks is
independent of the word construction.
-/

namespace ShortGroups

theorem busy_mono (M : Machine) : Monotone (busy M) := by
  intro a b h
  have self : Executes M M [] := fun _ t ht => ⟨t,ht,le_rfl⟩
  exact self.bound (by simpa using h)

theorem Executes.trans {M A B : Machine} {u v : List Bool}
    (hu : Executes M A u) (hv : Executes A B v) : Executes M B (u ++ v) := by
  intro x t ht
  obtain ⟨s,hs,le⟩ := hv _ _ ht
  obtain ⟨r,hr,le'⟩ := hu _ _ hs
  exact ⟨r,by rwa [List.append_assoc],le.trans le'⟩

namespace Invariance

/-- A partial recursive clock can diverge. Its finite values are natural numbers. -/
def Effective (V : Machine) : Prop := Partrec fun x => Part.ofOption (V x)

/-- A tag depends only on the routine being simulated. The input after the tag
is passed literally, and a successful run lasts at least the reported time. -/
def Universal (V : Machine) : Prop :=
  ∀ A : Machine, Effective A → ∃ tag, Executes V A tag

/-- A sufficient condition in the ordinary output model. Writing a string of
length t takes at least t steps. We only need a lower bound on successful runs. -/
def Prints (V : Machine) : Prop :=
  ∀ f : List Bool → Part (List Bool), Partrec f → ∃ tag : List Bool,
    ∀ x out, out ∈ f x → ∃ t, V (tag ++ x) = some t ∧ out.length ≤ t

variable {V W : Machine}

/-- For step-count clocks it suffices to compute finite simulations.
The first successful bound is the time of the halt. -/
theorem effective_of_bounded (test : List Bool → ℕ → Bool) (hc : Computable₂ test)
    (spec : ∀ x k, test x k = true ↔ ∃ t ≤ k, V x = some t) : Effective V := by
  refine (Partrec.rfind hc.partrec₂).of_eq fun x => ?_
  apply Part.ext
  intro t
  rw [Part.mem_ofOption]
  constructor
  · intro h
    obtain ⟨s,hs,eq⟩ := (spec x t).mp (Part.mem_some_iff.mp (Nat.rfind_spec h)).symm
    rcases Nat.lt_or_eq_of_le hs with lt|rfl
    · have he : test x s = false := (Part.mem_some_iff.mp (Nat.rfind_min h lt)).symm
      rw [(spec x s).mpr ⟨s,le_rfl,eq⟩] at he
      contradiction
    · exact eq
  · intro ht
    refine Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr ((spec x t).mpr ⟨t,le_rfl,ht⟩).symm,?_⟩
    intro k hk
    apply Part.mem_some_iff.mpr
    apply Eq.symm
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨s,hs,eq⟩ := (spec x k).mp e
    have := Option.some.inj (eq.symm.trans ht)
    omega

/-- A routine can force a delay by emitting one bit per unit of the result. -/
theorem Prints.universal (hv : Prints V) : Universal V := by
  intro A ha
  let emit (_ : List Bool) (t : ℕ) := (List.range t).map fun _ => true
  have emit_pr : Computable₂ emit :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec₂.const true)).to_comp.to₂
  have pr : Partrec fun x => (Part.ofOption (A x)).map (emit x) := Partrec.map ha emit_pr
  obtain ⟨tag,h⟩ := hv _ pr
  refine ⟨tag,fun x t ht => ?_⟩
  obtain ⟨s,hs,le⟩ := h x (emit x t) (Part.mem_map _ (Part.mem_ofOption.mpr ht))
  exact ⟨s,hs,by simpa [emit] using le⟩

theorem Universal.prints (hv : Universal V) : Prints V := by
  classical
  intro f hf
  let A : Machine := fun x => ((f x).map List.length).toOption
  have ha : Effective A := by
    refine (hf.map (g := fun _ y => y.length)
      (Computable.list_length.comp Computable.snd).to₂).of_eq fun x => ?_
    apply Part.ext
    intro n
    simp [A]
  obtain ⟨tag,h⟩ := hv _ ha
  exact ⟨tag,fun x out e =>
    h x out.length (Part.toOption_eq_some_iff.mpr (Part.mem_map _ e))⟩

theorem padded_effective : Effective Interpreter.U := Interpreter.partrec

theorem padded_universal : Universal Interpreter.U :=
  fun _ ha => Interpreter.universal ha

/-- For testing universality one fixed routine suffices. -/
theorem universal_iff : Universal V ↔ ∃ tag, Executes V Interpreter.U tag := by
  refine ⟨fun h => h _ padded_effective,?_⟩
  rintro ⟨u,hu⟩ A ha
  obtain ⟨v,hv⟩ := padded_universal A ha
  exact ⟨u ++ v,hu.trans hv⟩

/-- Uniform in the bit budget, including the empty input. -/
theorem additive (ev : Effective V) (uv : Universal V) (ew : Effective W) (uw : Universal W) :
    ∃ d : ℕ, ∀ m : ℕ, busy V m ≤ busy W (m+d) ∧ busy W m ≤ busy V (m+d) := by
  obtain ⟨a,ha⟩ := uv W ew
  obtain ⟨b,hb⟩ := uw V ev
  exact ⟨max a.length b.length,fun _ => ⟨hb.bound (by omega),ha.bound (by omega)⟩⟩

theorem clock_independence (ev : Effective V) (uv : Universal V) :
    ∃ d : ℕ, ∀ m : ℕ, busy V m ≤ busy Interpreter.U (m+d) ∧
      busy Interpreter.U m ≤ busy V (m+d) :=
  additive ev uv padded_effective padded_universal

theorem output_clock (ev : Effective V) (hv : Prints V) :
    ∃ d : ℕ, ∀ m : ℕ, busy V m ≤ busy Interpreter.U (m+d) ∧
      busy Interpreter.U m ≤ busy V (m+d) :=
  clock_independence ev hv.universal

/-- A clock given by bounded simulations and literal output routines
can be used in place of the padded interpreter. -/
theorem bounded_clock (test : List Bool → ℕ → Bool) (hc : Computable₂ test)
    (spec : ∀ x k, test x k = true ↔ ∃ t ≤ k, V x = some t) (hv : Prints V) :
    ∃ d : ℕ, ∀ m : ℕ, busy V m ≤ busy Interpreter.U (m+d) ∧
      busy Interpreter.U m ≤ busy V (m+d) :=
  output_clock (effective_of_bounded test hc spec) hv

/-- The order upper bound needs no local rule construction. -/
theorem upper (uv : Universal V) :
    ∃ d : ℕ, ∀ n ≥ 2, maxOrder n ≤ busy V (d + 12 * n * Nat.log 2 n) := by
  obtain ⟨tag,h⟩ := uv Search.run Search.run_partrec
  exact ⟨tag.length,fun _ => Search.simulated tag h⟩

/-- The two additive offsets can be absorbed at the same letter budget. -/
theorem comparison {R : Rules Interpreter.U} (I : R.Implements)
    (ev : Effective V) (uv : Universal V) :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∃ N, ∀ n ≥ N,
      busy V (n * Nat.log 2 n / c) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy V (C * n * Nat.log 2 n) := by
  obtain ⟨c,C,hc,_,N,hN⟩ := Interpreter.comparison I
  obtain ⟨d,hd⟩ := clock_independence ev uv
  refine ⟨c*2,C+1,by omega,by omega,N+2+d+2*d*c,fun n hn => ?_⟩
  obtain ⟨low,mid,high⟩ := hN n (by omega)
  have size := Nat.le_mul_of_pos_right n (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n))
  refine ⟨(hd _).1.trans ((busy_mono _ ?_).trans low),mid,
    high.trans ((hd _).2.trans (busy_mono _ ?_))⟩
  · have fit : 2*d ≤ n * Nat.log 2 n / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
    rw [← Nat.div_div_eq_div_mul]
    omega
  · rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
    omega

end Invariance
end ShortGroups
