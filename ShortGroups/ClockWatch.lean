import ShortGroups.SlowClock

/-!
Pack the two delimiters, the unpadded length and the computation table in
one witness. Each numbered test uses arithmetic on positions and fixed
relations on finitely many bits. The two outer columns are never updated.
-/

noncomputable section

namespace ShortGroups.Clock.Finite

open Sampling Input Label.Encoding Codec Arithmetic

variable (M : Finite) {g : ℕ}

namespace Packet

abbrev Signs (g : ℕ) := Fin g → Sign
abbrev Witness (g : ℕ) := Vec (10*g)

def sign (u : Signs g) (i : ℕ) := if hi : i < g then u ⟨i,hi⟩ else none

def field (w : Witness g) (k : ℕ) := Codec.value (Env.slice w (k*g) g)

def cols (g : ℕ) := 4 * Nat.log 2 g + 3

def addr (g t x b : ℕ) := 3*g + ((t * cols g + x) * M.width + b)

def square (w : Witness g) (t x : ℕ) : M.Bits :=
  fun i => Env.readBit w (addr M g t x i.val)

def grid (w : Witness g) : M.Grid (Nat.log 2 g) :=
  fun t x => square M w t.val x.val

theorem quota (hg : M.threshold ≤ g) : (Nat.log 2 g + 1) * cols g ≤ g := by
  have pos : 0 < M.width := Fintype.card_pos
  exact (Nat.le_mul_of_pos_right _ pos).trans (M.room hg)

private theorem pair_inj {a b c d n : ℕ} (h : a*n+b = c*n+d) (hb : b < n) (hd : d < n) :
    a = c ∧ b = d := by
  rw [Nat.mul_comm a n,Nat.mul_comm c n] at h
  have eq := congrArg (· / n) h
  simp only [Nat.mul_add_div (show 0 < n by omega),Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hd] at eq
  have ac : a = c := by omega
  subst c
  exact ⟨rfl,Nat.add_left_cancel h⟩

private theorem pair_lt {a b n m : ℕ} (ha : a < m) (hb : b < n) : a*n+b < m*n :=
  (Nat.add_lt_add_left hb (a*n)).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha)

private theorem addr_lt (hg : M.threshold ≤ g)
    (t : Fin (Nat.log 2 g + 1)) (x : Fin (cols g)) (b : Fin M.width) :
    addr M g t x b < 10*g := by
  have bound := (pair_lt (pair_lt t.isLt x.isLt) b.isLt).trans_le (M.room hg)
  unfold addr
  omega

open Classical in
private def pack (i d l : ℕ) (T : M.Grid (Nat.log 2 g)) : Witness g := fun j =>
  if j.val < g then Env.readBit (binary g i) j.val
  else if j.val < 2*g then Env.readBit (binary g d) (j.val-g)
  else if j.val < 3*g then Env.readBit (binary g l) (j.val-2*g)
  else decide (∃ (t : Fin (Nat.log 2 g + 1)) (x : Fin (cols g)) (b : Fin M.width),
    addr M g t x b = j.val ∧ T t x b = true)

theorem realize (hg : M.threshold ≤ g) {i d l : ℕ} (hi : i < g) (hd : d < g) (hl : l < g)
    (T : M.Grid (Nat.log 2 g)) :
    ∃ w : Witness g, field w 0 = i ∧ field w 1 = d ∧ field w 2 = l ∧ grid M w = T := by
  classical
  let w := pack M (g := g) i d l T
  have bound : g < 2^g := Nat.lt_two_pow_self
  refine ⟨w,?_,?_,?_,?_⟩
  · have eq : Env.slice w (0*g) g = binary g i := by
      funext j
      simp [Env.slice,Env.readBit,w,pack,j.isLt,show j.val < 10*g by omega]
    rw [field,eq,value_binary g i (hi.trans bound)]
  · have eq : Env.slice w (1*g) g = binary g d := by
      funext j
      simp [Env.slice,Env.readBit,w,pack,j.isLt,show g+j.val < 10*g by omega,
        show g+j.val < 2*g by omega]
    rw [field,eq,value_binary g d (hd.trans bound)]
  · have eq : Env.slice w (2*g) g = binary g l := by
      funext j
      simp [Env.slice,Env.readBit,w,pack,j.isLt,show 2*g+j.val < 10*g by omega,
        show 2*g+j.val < 3*g by omega,show ¬2*g+j.val < g by omega]
    rw [field,eq,value_binary g l (hl.trans bound)]
  · funext t x b
    have low : 3*g ≤ addr M g t x b := Nat.le_add_right _ _
    simp only [grid,square,Env.readBit,addr_lt M hg t x b,dif_pos,w,pack,
      if_neg (show ¬addr M g t x b < g by omega),
      if_neg (show ¬addr M g t x b < 2*g by omega),if_neg (not_lt.mpr low)]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨u,y,c,e,h⟩
      obtain ⟨e',bc⟩ := pair_inj (Nat.add_left_cancel e) c.isLt b.isLt
      obtain ⟨tu,xy⟩ := pair_inj e' y.isLt x.isLt
      rw [← Fin.ext tu,← Fin.ext xy,← Fin.ext bc]
      exact h
    · exact fun h => ⟨t,x,b,rfl,h⟩

def book (g : ℕ) (u : ℕ → Sign) (i d l j : ℕ) :=
  0 < d ∧ i+d < g ∧ u i = none ∧ u (i+d) = none ∧
  (0 < j → j < d → u (i+j) ≠ none) ∧ l ≤ d-1 ∧
  (0 < l → l < d-1 ∧ payload u i l = true) ∧
  (l < j → j < d-1 → payload u i j = false)

def ends (g : ℕ) (p : List Bool) (w : Witness g) (j : ℕ) :=
  j < cols g →
    square M w 0 j = M.encode (M.seed p (coord (Nat.log 2 g) j)) ∧
    M.final (square M w (Nat.log 2 g) j)

def localCheck (g : ℕ) (w : Witness g) (t x : ℕ) :=
  t < Nat.log 2 g → x+2 < cols g →
    M.window (square M w t x) (square M w t (x+1)) (square M w t (x+2))
      (square M w (t+1) (x+1))

private theorem enough (pos : 0 < g) : g ≤ 20*g*g :=
  (show g ≤ 20*g by omega).trans (Nat.le_mul_of_pos_right _ pos)

theorem span_iff {i d l : ℕ} (u : ℕ → Sign) (pos : 0 < g) :
    Span u g i d l ↔ ∀ j < 20*g*g, book g u i d l j := by
  constructor
  · rintro ⟨a,b,c,e,gap,le,stop,tail⟩ j _
    exact ⟨a,b,c,e,gap j,le,stop,tail j⟩
  · intro test
    have big := enough pos
    obtain ⟨a,b,c,e,_,le,stop,_⟩ := test 0 (by omega)
    refine ⟨a,b,c,e,fun j lo hi => ?_, le,stop,fun j lo hi => ?_⟩
    · exact (test j (by omega)).2.2.2.2.1 lo hi
    · exact (test j (by omega)).2.2.2.2.2.2.2 lo hi

theorem trace_iff (hg : M.threshold ≤ g) (w : Witness g) (p : List Bool) :
    M.Trace p (Nat.log 2 g) (grid M w) ↔
      ∀ j < 20*g*g, ends M g p w j ∧ localCheck M g w (j / cols g) (j % cols g) := by
  have pos := M.large hg
  have big := (quota M hg).trans (enough pos)
  have size := (Nat.le_mul_of_pos_left (cols g) (Nat.succ_pos (Nat.log 2 g))).trans big
  constructor
  · intro h j _
    refine ⟨fun hj => ⟨h.init ⟨j,hj⟩,h.halt ⟨j,hj⟩⟩,fun ht hx => ?_⟩
    exact h.update ⟨_,ht⟩ ⟨j % cols g,by unfold cols at *; omega⟩
  · intro h
    refine ⟨fun i => ((h i.val (i.isLt.trans_le size)).1 i.isLt).1,?_,
      fun i => ((h i.val (i.isLt.trans_le size)).1 i.isLt).2⟩
    intro t i
    have hi : i.val < cols g := by unfold cols; omega
    have hpos : 0 < cols g := by unfold cols; omega
    have hj := pair_lt (Nat.lt_succ_of_lt t.isLt) hi
    have atj := (h (t.val*cols g + i.val) (hj.trans_le big)).2
    rw [Nat.mul_comm t.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at atj
    exact atj t.isLt (by unfold cols; omega)

end Packet

open Packet

/-- Each address tests a delimiter or a padding condition and at most
one window in the tableau, together with the two exterior time rows. -/
def watch (g : ℕ) (u : Signs g) (w : Witness g) (j : ℕ) : Prop :=
  let i := field w 0
  let d := field w 1
  let l := field w 2
  book g (sign u) i d l j ∧
  ends M g (data (payload (sign u) i) l) w j ∧
  localCheck M g w (j / cols g) (j % cols g)

theorem watch_iff (hg : M.threshold ≤ g) (a : Block.Cell g) :
    Trigger (ShortGroups.byTime (run M.slow) g) none g (Block.view a) ↔
      ∃ w, ∀ j < 20*g*g, M.watch g a.1 w j := by
  have criterion (w : Witness g) :
      (∀ j < 20*g*g, M.watch g a.1 w j) ↔
        Span (Block.view a) g (field w 0) (field w 1) (field w 2) ∧
        M.Trace (data (payload (Block.view a) (field w 0)) (field w 2))
          (Nat.log 2 g) (grid M w) := by
    rw [span_iff _ (M.large hg),trace_iff M hg]
    exact ⟨fun h => ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩,
      fun ⟨h,k⟩ j hj => ⟨h j hj,k j hj⟩⟩
  rw [trigger M g (M.large hg)]
  constructor
  · rintro ⟨i,d,l,span,h⟩
    have hd := span.2.1
    have hl := span.2.2.2.2.2.1
    obtain ⟨w,ei,ed,el,eg⟩ := Packet.realize M hg (i:=i) (d:=d) (l:=l)
      (by omega) (by omega) (by omega) (M.genuine _ (Nat.log 2 g))
    refine ⟨w,(criterion w).mpr ?_⟩
    rw [ei,ed,el,eg]
    exact ⟨span,M.trace h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨span,h⟩ := (criterion w).mp hw
    exact ⟨_,_,_,span,M.sound h⟩

end ShortGroups.Clock.Finite
