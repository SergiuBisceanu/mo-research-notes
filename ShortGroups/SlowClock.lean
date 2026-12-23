import ShortGroups.ClockGrid
import ShortGroups.Block
import ShortGroups.WatchOps

/-!
Report 2^t for a first halt at time t. A window of size g now needs only
logarithmically many rows and columns. Indexing the window from an arbitrary
delimiter and stripping its padding use three integers and local sign tests.
-/

noncomputable section

namespace ShortGroups.Clock.Finite

open Sampling Input Label.Encoding Arithmetic

variable (M : Finite)

def slow : Machine := fun p => (M.value p).map (2^·)

theorem slow_executes : Executes M.slow M.value [] := by
  intro p t ht
  exact ⟨2^t,by simp [slow,ht],Nat.lt_two_pow_self.le⟩

theorem slow_effective : Invariance.Effective M.slow := by
  have pow : Primrec fun t : ℕ => 2^t := by
    refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq ?_
    intro t
    change (fun x : ℕ => x*2)^[t] 1 = 2^t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',ih,pow_succ]
  refine (M.effective.map (pow.comp Primrec.snd).to_comp.to₂).of_eq ?_
  intro p
  cases e : M.value p <;> simp [slow,e]

def threshold := 2^(10 + 14*M.width)

private theorem cube {t : ℕ} (ht : 10 ≤ t) : t^3 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have e := Nat.pow_le_pow_left (show 10*(t+1) ≤ 11*t by omega) 3
    rw [mul_pow,mul_pow,show 10^3 = 1000 by decide,show 11^3 = 1331 by decide] at e
    rw [pow_succ 2 t]
    omega

variable {g : ℕ}

theorem large (hg : M.threshold ≤ g) : 0 < g := (Nat.two_pow_pos _).trans_le hg

theorem room (hg : M.threshold ≤ g) :
    (Nat.log 2 g + 1) * (4*Nat.log 2 g + 3) * M.width ≤ g := by
  let t := Nat.log 2 g
  have pos := (M.large hg).ne'
  have bound : 10 + 14*M.width ≤ t := (Nat.le_log_iff_pow_le (by decide) pos).mpr hg
  calc
    _ ≤ (2*t)*(7*t)*M.width := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by change t+1 ≤ _; omega) (by change 4*t+3 ≤ _; omega))
    _ = t^2*(14*M.width) := by ring
    _ ≤ t^2*t := Nat.mul_le_mul_left _ (by omega)
    _ = t^3 := by ring
    _ ≤ 2^t := cube (by omega)
    _ ≤ g := Nat.pow_log_le_self _ pos

namespace Packet

def data (f : ℕ → Bool) (n : ℕ) := (List.range n).map f

def Padding (f : ℕ → Bool) (n l : ℕ) :=
  l ≤ n ∧ (0 < l → l < n ∧ f l = true) ∧ ∀ j, l < j → j < n → f j = false

private theorem next (f : ℕ → Bool) (n : ℕ) :
    strip (data f (n+1)) = if f n then data f n else strip (data f n) := by
  cases e : f n <;> simp [data,List.range_succ,e,strip]

theorem exists_pad (f : ℕ → Bool) (n : ℕ) : ∃ l, Padding f n l := by
  induction n with
  | zero => exact ⟨0,le_rfl,by omega,by omega⟩
  | succ n ih =>
    cases e : f n with
    | true => exact ⟨n,by omega,fun _ => ⟨by omega,e⟩,by omega⟩
    | false =>
      obtain ⟨l,h1,h2,h3⟩ := ih
      refine ⟨l,by omega,fun hl => ⟨by omega,(h2 hl).2⟩,?_⟩
      intro j hj hj'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with lt|rfl
      · exact h3 j hj lt
      · exact e

theorem strip_pad (f : ℕ → Bool) {n l : ℕ} (h : Padding f n l) :
    strip (data f n) = data f l := by
  induction n with
  | zero => obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h.1; rfl
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := h
    have le : l ≤ n := by by_contra e; have := (h2 (by omega)).1; omega
    rw [next]
    cases e : f n with
    | true =>
      have : l = n := by by_contra e'; have := h3 n (by omega) (by omega); simp [e] at this
      rw [this,if_pos rfl]
    | false =>
      rw [if_neg Bool.false_ne_true]
      refine ih ⟨le,?_,fun j a b => h3 j a (by omega)⟩
      intro hl
      obtain ⟨lt,atL⟩ := h2 hl
      have : l ≠ n := by rintro rfl; simp [e] at atL
      exact ⟨by omega,atL⟩

def payload (u : ℕ → Sign) (i j : ℕ) := (u (i+(j+1))).getD false

def Span (u : ℕ → Sign) (g i d l : ℕ) :=
  0 < d ∧ i+d < g ∧ u i = none ∧ u (i+d) = none ∧
  (∀ j, 0 < j → j < d → u (i+j) ≠ none) ∧ Padding (payload u i) (d-1) l

theorem filtered {u : ℕ → Sign} {i d : ℕ}
    (gap : ∀ j, 0 < j → j < d → u (i+j) ≠ none) :
    (between u i d).filterMap id = data (payload u i) (d-1) := by
  have eq : between u i d = (data (payload u i) (d-1)).map some := by
    rw [between,data,List.map_map]
    apply List.map_congr_left
    intro j hj
    have ne := gap (j+1) (by omega) (by rw [List.mem_range] at hj; omega)
    simp only [Function.comp_apply,payload]
    cases e : u (i+(j+1)) <;> simp_all
  rw [eq]
  generalize data _ _ = w
  induction w <;> simp_all

theorem trigger (g : ℕ) (hg : 0 < g) (u : ℕ → Sign) :
    Trigger (ShortGroups.byTime (run M.slow) g) none g u ↔
      ∃ i d l, Span u g i d l ∧ M.stopped (data (payload u i) l) (Nat.log 2 g) = true := by
  have test (p : List Bool) :
      (∃ t, M.slow p = some t ∧ t ≤ g) ↔ M.stopped p (Nat.log 2 g) = true := by
    rw [M.byTime]
    simp only [slow,Option.map_eq_some_iff,Nat.le_log_iff_pow_le (by decide : 1 < 2) hg.ne']
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,le⟩
      exact ⟨t,le,ht⟩
    · rintro ⟨t,le,ht⟩
      exact ⟨_,⟨t,ht,rfl⟩,le⟩
  constructor
  · rintro ⟨i,d,pos,fit,a,b,gap,halt⟩
    obtain ⟨l,pad⟩ := exists_pad (payload u i) (d-1)
    refine ⟨i,d,l,⟨pos,fit,a,b,gap,pad⟩,?_⟩
    unfold ShortGroups.byTime Input.run at halt
    rwa [filtered gap,strip_pad _ pad,test] at halt
  · rintro ⟨i,d,l,⟨pos,fit,a,b,gap,pad⟩,halt⟩
    refine ⟨i,d,pos,fit,a,b,gap,?_⟩
    unfold ShortGroups.byTime Input.run
    rwa [filtered gap,strip_pad _ pad,test]

end Packet

end ShortGroups.Clock.Finite
