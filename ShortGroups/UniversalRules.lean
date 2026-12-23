import ShortGroups.Recognize
import ShortGroups.Driver

/-!
Glue from the three-bit tests to the order theorems. Only the word
system uses the clock M. Successful runs of the padded interpreter
supply the lower bound. The upper bound and the blank-tape driver
use the padded interpreter itself.
-/
noncomputable section

namespace ShortGroups.Raw.Standard

open Block Transfer Label Interpreter

/-- Recognition is needed only for even widths beyond one threshold.
The lower level checks rules at double the width, where the monitor
is always switched on. -/
structure UniversalRules where
  M : Machine
  exec : Executes M Interpreter.U []
  B : ℕ
  height : 16 ≤ B
  c : ∀ h, TestsAt h (2*h)
  recognizes : ∀ (h : ℕ) (hb : B ≤ h), Even h →
    Recognizes (c h) (checked M (by omega)
      ((design (by omega) (program (c (2*h)))).tests (by omega)) True)

namespace UniversalRules

variable (u : UniversalRules)

def H := 2*u.B

theorem tall : 16 ≤ u.H := u.height.trans (by unfold H; omega)

def localTable (h : ℕ) : Tests h :=
  if hh : 16 ≤ h then
    (alphabet hh).enforce (padded (alphabet hh) ((design hh (program (u.c h))).tests hh))
  else ⟨fun _ _ => False,fun _ => False⟩

def levels : Rules u.M := system u.M u.tall (fun _ hh => (alphabet hh).tag) u.localTable

def layer (j : ℕ) := design (wide u.tall j) (program (u.c _))

theorem table_eq (j : ℕ) : u.levels.T j =
    checked u.M (wide u.tall j) ((u.layer j).tests (wide u.tall j)) (j ≠ 0) := by
  change table _ _ (u.localTable (width u.H j)) _ = _
  rw [localTable,dif_pos (wide u.tall j)]
  rfl

private theorem next {h g : ℕ} (hh : 16 ≤ h) (hg : 16 ≤ g) (gg : g = 2*h)
    (hb : u.B ≤ h) (ev : Even h) :
    Design.Local hh (design hh (program (u.c h)))
      (checked u.M hg ((design hg (program (u.c g))).tests hg) True) := by
  subst g
  exact (u.recognizes h hb ev).checked hh rfl

theorem checks (j : ℕ) :
    Design.Local (wide u.tall j) (u.layer j) (u.levels.T (j+1)) := by
  rw [table_eq,propext (iff_true_intro (Nat.succ_ne_zero j))]
  exact u.next _ _ (width_succ _ _)
    ((show u.B ≤ u.H by unfold H; omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)))
    ⟨u.B * 2^j,by rw [width,H,Nat.mul_assoc,two_mul]⟩

theorem reflection (j : ℕ) :
    Relabel.Reflect (u.layer j).rules (u.levels.unchecked j) (put (wide u.tall j)) := by
  constructor
  · intro a y e
    change (u.levels.T j).replace _ _ at e
    rw [table_eq] at e
    exact read_back (wide u.tall j) e
  · intro a e
    obtain ⟨t,no⟩ := e
    rw [table_eq] at t
    exact back_zero (wide u.tall j) (M := u.M) (monitor := j ≠ 0) (u.checks j).faults t no

def reading (j : ℕ) : Rules.Plain u.levels j where
  tile := Relabel.tileMap (put (wide u.tall j))
    (Crossing.Piece (blockSize u.H j) (u.layer j).plan (u.levels.T (j+1))
      (Modes.region (spell (wide u.tall j))))
  size := by
    rintro x v ⟨a,rfl,t⟩
    rw [List.length_map]
    exact piece_length (wide u.tall j) t
  reading := (u.checks j).read _ (u.reflection j)



theorem grammar (j : ℕ) :
    Ownership.Grammar (u.levels.T j) (frame u.tall j) (marker u.tall j) := by
  rw [table_eq]
  exact (alphabet (wide u.tall j)).grammar _ _ _

private theorem parse (j : ℕ) {a p b} (ha : (frame u.tall j).cut a)
    (hm : Uncut (frame u.tall j).cut p) (hb : (frame u.tall j).cut b)
    (hz : ¬ (u.levels.T j).Exposed (a :: (p ++ [b])))
    (shape : Ownership.Shape ((a :: p).map (marker u.tall j)))
    (len : (a :: p).length = blockSize u.H j ∨ (a :: p).length = 2 * blockSize u.H j) :
    ∃ y v, Acquire.Spelling (u.levels.T j) (a :: p) y ∧ (u.levels.code j).enc y v := by
  by_cases idle : marker u.tall j a = .idle
  · have allIdle : ∀ b ∈ a :: p, marker u.tall j b = .idle := by
      rcases shape with ⟨n,e⟩|⟨i,r,e⟩|⟨i,r,e⟩
      · intro c hc
        have m := List.mem_map_of_mem (f := marker u.tall j) hc
        rw [e] at m
        exact (List.mem_replicate.mp m).2
      · cases i <;> simp [List.replicate_succ,idle] at e
      · cases i <;> simp [List.replicate_succ,idle] at e
    have no : ¬ (u.levels.T j).Exposed (a :: p) := fun h => hz (h.context [] [b])
    rw [table_eq] at no
    obtain ⟨v,hv⟩ := idle_interval (wide u.tall j) ha hm no allIdle len (width_succ _ _)
    refine ⟨_,[v],.idle _,?_⟩
    have one : u.levels.block j (a :: p) v := hv
    simpa only [List.append_nil] using Blocks.cons one Blocks.nil
  · rw [table_eq] at hz
    change ∃ y v, Acquire.Spelling (u.levels.T j) _ y ∧
        Blocks (spells (alphabet (wide u.tall j)).tag) y (v : List (Cell (width u.H (j+1))))
    rw [table_eq]
    exact (parse_rules (u.checks j) (syntaxOK _ _)).parse idle ha hm hb hz shape len (width_succ _ _)

def implements : u.levels.Implements where
  simulate j := Acquire.simulation (by
    intro x v w enc e
    rw [table_eq]
    exact (u.checks j).map_change enc e) (by
    intro x v enc e
    rw [table_eq]
    exact (u.checks j).map_zero enc e)
  projection p k _ _ j := (u.reading j).projection p k
  cuts j := Acquire.cuts (u.grammar j) (fun ha hm hb h => u.parse j ha hm hb h.unexposed)


open Span.Presentation

def multiplier := scale (@Fintype.card _ (u.levels.finite 0)) + 1

/-- The order bound at an arbitrary final budget, with the size of
the source program stated explicitly. -/
theorem lower {b m n : ℕ} (hm : 16 ≤ m) (size : b ≤ m * Nat.log 2 m)
    (room : u.multiplier * m ≤ n) : busy u.M b ≤ perfectOrder n := by
  apply Finset.sup_le
  intro p _
  have fit : (input p).length ≤ m * Nat.log 2 m := by
    simp only [input,List.length_ofFn]
    exact (Nat.le_of_lt_succ p.1.isLt).trans size
  have room' : scale (@Fintype.card _ (u.levels.finite 0)) * m ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans room
  obtain ⟨D,perfect⟩ := Rules.realize_program u.implements (fits fit) (exponent_large hm).1
    ((linear_charge _ hm).trans room')
  cases halt : u.M (input p) with
  | none => exact Nat.zero_le _
  | some t => exact (D.time_le halt).trans (perfect_le D.presentation D.fits perfect)

private theorem budget {n s d : ℕ} (hs : 0 < s) (hn : (16+2*s+2*d)*s ≤ n) :
    16 ≤ n/s ∧ d + n * Nat.log 2 n / (12*s) ≤ (n/s) * Nat.log 2 (n/s) := by
  let m := n / s
  have large : 16+2*s+2*d ≤ m := (Nat.le_div_iff_mul_le hs).mpr hn
  have hm : 16 ≤ m := by omega
  have span : n ≤ 2*s*m := by
    have le : s ≤ s*m := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    have := Nat.mod_lt n hs
    have eq : n % s + s * m = n := Nat.mod_add_div n s
    omega
  have logpos : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) (by omega)
  have logs : Nat.log 2 n ≤ 3 * Nat.log 2 m := by
    have pos : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by omega) hs) hn
    have small : n ≤ m*m := span.trans (Nat.mul_le_mul_right _ (by omega))
    have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have ls := Nat.mul_lt_mul_of_lt_of_lt lt lt
    rw [← pow_add] at ls
    have := Nat.log_lt_of_lt_pow pos.ne' (lt_of_le_of_lt small ls)
    omega
  have cap : n * Nat.log 2 n / (6*s) ≤ m * Nat.log 2 m :=
    Nat.div_le_of_le_mul ((Nat.mul_le_mul span logs).trans (le_of_eq (by ring)))
  have cap' : m ≤ m * Nat.log 2 m := Nat.le_mul_of_pos_right _ logpos
  rw [show 12*s = (6*s)*2 by ring,← Nat.div_div_eq_div_mul]
  exact ⟨hm,by change d + _ ≤ m * Nat.log 2 m; omega⟩

private theorem upper {V : Machine} (uv : Invariance.Universal V) :
    ∃ b : ℕ, 0 < b ∧ ∀ n ≥ 2, maxOrder n ≤ busy V (b*n*Nat.log 2 n) := by
  obtain ⟨d,h⟩ := Invariance.upper uv
  refine ⟨d+12,by omega,fun n hn => (h n hn).trans (busy_mono _ ?_)⟩
  have le : d ≤ d*n*Nat.log 2 n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans
      (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) hn))
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_right le _

include u

theorem bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      busy V (n * Nat.log 2 n / a) ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ busy V (b * n * Nat.log 2 n) := by
  obtain ⟨tag,h⟩ := Invariance.padded_universal V ev
  obtain ⟨b,hb,hi⟩ := upper uv
  let s := u.multiplier
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨12*s,b,by omega,hb,2+(16+2*s+2*tag.length)*s,fun n hn => ?_⟩
  obtain ⟨hm,hk⟩ := budget (n := n) (d := tag.length) hs (by omega)
  exact ⟨((u.exec.trans h).bound hk).trans (u.lower hm le_rfl (Nat.mul_div_le n s)),
    perfect_le_max n,hi n (by omega)⟩


theorem states :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      Beaver.S (n/a) ≤ perfectOrder n ∧ perfectOrder n ≤ maxOrder n ∧
      maxOrder n ≤ Beaver.S (b*n) := by
  obtain ⟨K,hK,states⟩ := Beaver.state_to_U
  obtain ⟨b,hb,hi⟩ := Beaver.upper Invariance.padded_universal Beaver.driver_U
  let a := u.multiplier*K
  have pos : 0 < a := Nat.mul_pos (Nat.succ_pos _) hK
  refine ⟨a,b,pos,hb,2+16*a,fun n hn => ⟨?_,perfect_le_max n,hi n (by omega)⟩⟩
  let m := n / a
  have hm : 16 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have le : m ≤ K*m := Nat.le_mul_of_pos_left _ hK
  apply (states m (by omega)).trans
  apply (u.exec.bound (a := K*m*Nat.log 2 m) (b := K*m*Nat.log 2 m) (by simp)).trans
  apply u.lower (hm.trans le) (Nat.mul_le_mul_left _ (Nat.log_mono_right le))
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_le n a

theorem degree :
    TuringEquivalent (fun n => Part.some (maxOrder n)) (fun n => Part.some (Search.halts n)) :=
  Rules.degree u.implements (u.exec.trans deadline.choose_spec)

theorem majorant {f : ℕ → ℕ} (bound : ∀ n, maxOrder n ≤ f n) :
    TuringReducible (fun n => Part.some (Search.halts n)) (fun n => Part.some (f n)) :=
  Rules.lower_degree u.implements (u.exec.trans deadline.choose_spec) bound

theorem perfect_majorant :
    ∃ A : ℕ, ∀ n, maxOrder n ≤ perfectOrder (A * (n + 16)) := by
  obtain ⟨b,hb,hi⟩ := upper Invariance.padded_universal
  refine ⟨u.multiplier * b,fun n => ?_⟩
  let m := n+16
  have hm : 16 ≤ m := by omega
  have le : m ≤ b*m := Nat.le_mul_of_pos_left _ hb
  apply (maxOrder_mono (Nat.le_add_right n 16)).trans
  apply (hi m (by omega)).trans
  apply (u.exec.bound (a := b*m*Nat.log 2 m) (b := b*m*Nat.log 2 m) (by simp)).trans
  rw [Nat.mul_assoc u.multiplier b]
  exact u.lower (hm.trans le) (Nat.mul_le_mul_left _ (Nat.log_mono_right le)) le_rfl

theorem perfect_degree :
    TuringEquivalent (fun n => Part.some (perfectOrder n)) (fun n => Part.some (Search.halts n)) := by
  obtain ⟨A,hA⟩ := u.perfect_majorant
  have h : Computable (fun n => A * (n + 16)) :=
    (Primrec.nat_mul.comp (Primrec.const A)
      (Primrec.nat_add.comp .id (Primrec.const 16))).to_comp
  exact ⟨Search.perfect_upper_degree,
    TuringReducible.trans (u.majorant hA) (Search.Relative.oracle.pre h)⟩

theorem dominates {f : ℕ → ℕ} (hf : Computable f) : ∃ N, ∀ n ≥ N, f n < maxOrder n :=
  Rules.eventually_larger u.implements (u.exec.trans deadline.choose_spec) hf

end UniversalRules
end ShortGroups.Raw.Standard
