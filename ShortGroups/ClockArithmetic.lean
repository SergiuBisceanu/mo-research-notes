import ShortGroups.ClockWatch

/-!
Arithmetisation of the monitor. Each window uses the same finite
truth table. All varying addresses are obtained by arithmetic on the
window size, the test number and the first three fields of the witness.
-/

noncomputable section

namespace ShortGroups.Clock.Finite

open Arithmetic Input Label.Encoding Packet

variable {X : Type} {E : Env X} {g j i d l : X → ℕ}
    {u : ∀ x, Signs (g x)} {w : ∀ x, Witness (g x)} (M : Finite)

private theorem allTests {A : Type} [Fintype A] {p : X → A → Prop}
    (h : ∀ a, E.Test fun x => p x a) : E.Test fun x => ∀ a, p x a := by
  classical
  have aux (s : Finset A) : E.Test fun x => ∀ a ∈ s, p x a := by
    induction s using Finset.induction_on with
    | empty => exact (E.fixed True).congr fun x => by simp
    | @insert a s _ ih => exact ((h a).and ih).congr fun x => by simp
  exact (aux Finset.univ).congr fun x => by simp

private theorem finiteTable {A : Type} [Fintype A] (p : A → Prop) (a : X → A)
    (h : ∀ b, E.Test fun x => a x = b) : E.Test fun x => p (a x) := by
  refine (allTests (fun b => (h b).imp (E.fixed (p b)))).congr ?_
  intro x
  exact ⟨fun h => h _ rfl,fun h b e => e ▸ h⟩

private def Reads (E : Env X) (f : X → M.Bits) := ∀ i, E.Bit fun x => f x i

private theorem reads_eq {f h : X → M.Bits} (a : M.Reads E f) (b : M.Reads E h) :
    E.Test fun x => f x = h x :=
  (allTests (fun i => (a i).eq (b i))).congr fun _ => funext_iff.symm

private theorem readConst (b : M.Bits) : M.Reads E (fun _ => b) := fun _ => E.bool _

private theorem accept_test {a : X → M.Bits} (ha : M.Reads E a) :
    E.Test fun x => M.final (a x) :=
  finiteTable M.final a fun b => M.reads_eq ha (M.readConst b)

private theorem window_test {a b c d : X → M.Bits}
    (ha : M.Reads E a) (hb : M.Reads E b) (hc : M.Reads E c) (hd : M.Reads E d) :
    E.Test fun x => M.window (a x) (b x) (c x) (d x) := by
  refine finiteTable (fun u : M.Bits × M.Bits × M.Bits × M.Bits =>
    M.window u.1 u.2.1 u.2.2.1 u.2.2.2) (fun x => (a x,b x,c x,d x)) ?_
  rintro ⟨e,f,r,s⟩
  exact ((M.reads_eq ha (M.readConst e)).and ((M.reads_eq hb (M.readConst f)).and
    ((M.reads_eq hc (M.readConst r)).and (M.reads_eq hd (M.readConst s))))).congr
      fun x => by simp

private theorem cols_test (hg : E.Num g) : E.Num fun x => cols (g x) :=
  ((E.const 4).mul hg.logTwo).add (E.const 3)

private theorem square_test {t y : X → ℕ}
    (hg : E.Num g) (ht : E.Num t) (hy : E.Num y) (cap : ∀ x, 20*g x ≤ E.cap x)
    (guess : E.Word w) : M.Reads E (fun x => square M (w x) (t x) (y x)) := by
  intro b
  have adr := ((E.const 3).mul hg).add
    ((((ht.mul (cols_test hg)).add hy).mul (E.const M.width)).add (E.const b.val))
  exact guess.atBit adr ((E.const 10).mul hg) (fun x => by have := cap x; omega)

private theorem local_test {t y : X → ℕ}
    (hg : E.Num g) (ht : E.Num t) (hy : E.Num y) (cap : ∀ x, 20*g x ≤ E.cap x)
    (guess : E.Word w) : E.Test fun x => localCheck M (g x) (w x) (t x) (y x) :=
  (ht.lt hg.logTwo).imp (((hy.add (E.const 2)).lt (cols_test hg)).imp
    (M.window_test (M.square_test hg ht hy cap guess)
      (M.square_test hg ht (hy.add (E.const 1)) cap guess)
      (M.square_test hg ht (hy.add (E.const 2)) cap guess)
      (M.square_test hg (ht.add (E.const 1)) (hy.add (E.const 1)) cap guess)))

private theorem absent (hg : E.Num g) (hj : E.Num j) (cap : ∀ x, 20*g x ≤ E.cap x)
    (pres : E.Word fun x i => (u x i).isSome) :
    E.Test fun x => sign (u x) (j x) = none := by
  refine ((pres.atBit hj hg (fun x => by have := cap x; omega)).eq (E.bool false)).congr ?_
  intro x
  by_cases h : j x < g x <;> simp [sign,Env.readBit,h]

private theorem payload_test (hg : E.Num g) (hi : E.Num i) (hj : E.Num j)
    (cap : ∀ x, 20*g x ≤ E.cap x) (bits : E.Word fun x i => (u x i).getD false) :
    E.Bit fun x => payload (sign (u x)) (i x) (j x) := by
  refine (bits.atBit (hi.add (hj.add (E.const 1))) hg
    (fun x => by have := cap x; omega)).congr ?_
  intro x
  by_cases h : i x + (j x + 1) < g x <;> simp [Packet.payload,sign,Env.readBit,h]

private theorem book_test (hg : E.Num g) (hi : E.Num i) (hd : E.Num d)
    (hl : E.Num l) (hj : E.Num j) (cap : ∀ x, 20*g x ≤ E.cap x)
    (pres : E.Word fun x i => (u x i).isSome)
    (bits : E.Word fun x i => (u x i).getD false) :
    E.Test fun x => book (g x) (sign (u x)) (i x) (d x) (l x) (j x) := by
  have k := hd.sub (E.const 1)
  have z := E.const 0
  have gap := (z.lt hj).imp ((hj.lt hd).imp (absent hg (hi.add hj) cap pres).not)
  have mark := (z.lt hl).imp ((hl.lt k).and (payload_test hg hi hl cap bits).toTest)
  have tail := (hl.lt hj).imp ((hj.lt k).imp ((payload_test hg hi hj cap bits).eq (E.bool false)))
  exact (z.lt hd).and (((hi.add hd).lt hg).and ((absent hg hi cap pres).and
    ((absent hg (hi.add hd) cap pres).and (gap.and ((hl.le k).and (mark.and tail))))))

private def origin (g : ℕ) := 2*Nat.log 2 g + 1

private theorem seed_eq (n j l : ℕ) (f : ℕ → Bool) (bit : Fin M.width) :
    M.encode (M.seed (data f l) (coord (Nat.log 2 n) j)) bit =
      let k := j - (origin n + 2)
      if j < origin n then M.encode (default,none) bit
      else if j = origin n then M.encode (M.a,some default) bit
      else if j = origin n + 1 then M.encode (M.b,none) bit
      else if k < l then
        if f k then M.encode (M.digit true,none) bit else M.encode (M.digit false,none) bit
      else M.encode (default,none) bit := by
  have eq : coord (Nat.log 2 n) j = (j : ℤ) - origin n := by simp [coord,origin]
  rw [eq]
  dsimp only
  split
  next h =>
    obtain ⟨i,e⟩ : ∃ i : ℕ, (j : ℤ) - origin n = Int.negSucc i :=
      ⟨origin n - j - 1,by omega⟩
    rw [e]; rfl
  next h =>
    split
    next e => rw [e,sub_self]; rfl
    next e =>
      split
      next a =>
        rw [show (j : ℤ) - origin n = 1 by omega]
        rfl
      next a =>
        let k := j-(origin n+2)
        rw [show (j : ℤ) - origin n = Int.ofNat (k+2) by change _ = ((k+2 : ℕ) : ℤ); omega]
        change M.encode (((data f l)[k]?.map M.digit).iget,none) bit = _
        by_cases small : k < l
        · rw [List.getElem?_eq_getElem (by simp [data,small]),if_pos small]
          simp only [data,List.getElem_map,List.getElem_range,Option.map_some]
          cases f k <;> rfl
        · rw [List.getElem?_eq_none (by simp [data,not_lt.mp small]),if_neg small]
          rfl

private theorem seed_test (hg : E.Num g) (hi : E.Num i) (hl : E.Num l) (hj : E.Num j)
    (cap : ∀ x, 20*g x ≤ E.cap x) (bits : E.Word fun x i => (u x i).getD false) :
    M.Reads E fun x => M.encode
      (M.seed (data (payload (sign (u x)) (i x)) (l x)) (coord (Nat.log 2 (g x)) (j x))) := by
  have base : E.Num fun x => origin (g x) :=
    ((E.const 2).mul hg.logTwo).add (E.const 1)
  have k := hj.sub (base.add (E.const 2))
  have lit := payload_test hg hi k cap bits
  intro b
  simp only [seed_eq]
  exact Env.Bit.choice (hj.lt base) (E.bool _) (Env.Bit.choice (hj.eq base) (E.bool _)
    (Env.Bit.choice (hj.eq (base.add (E.const 1))) (E.bool _)
      (Env.Bit.choice (k.lt hl) (Env.Bit.choice lit.toTest (E.bool _) (E.bool _)) (E.bool _))))

private theorem ends_test (hg : E.Num g) (hi : E.Num i) (hl : E.Num l)
    (hj : E.Num j) (cap : ∀ x, 20*g x ≤ E.cap x)
    (bits : E.Word fun x i => (u x i).getD false) (guess : E.Word w) :
    E.Test fun x => ends M (g x) (data (payload (sign (u x)) (i x)) (l x)) (w x) (j x) :=
  (hj.lt (cols_test hg)).imp
    ((M.reads_eq (M.square_test hg (E.const 0) hj cap guess)
      (M.seed_test hg hi hl hj cap bits)).and
    (M.accept_test (M.square_test hg hg.logTwo hj cap guess)))

private theorem field_test (hg : E.Num g) (cap : ∀ x, 20*g x ≤ E.cap x)
    (guess : E.Word w) (k : ℕ) (small : k < 3) : E.Num fun x => field (w x) k := by
  have le (x : X) : k * g x + g x ≤ 10*g x := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact guess.cut ((E.const k).mul hg) hg le (fun x => by have := cap x; omega)

theorem watch_test (u : ∀ x, Fin (g x) → Sign) (w : ∀ x, Fin (10*g x) → Bool)
    (hg : E.Num g) (hj : E.Num j) (_large : ∀ x, M.threshold ≤ g x)
    (cap : ∀ x, 20*g x ≤ E.cap x)
    (present : E.Num fun x => Codec.value fun i => (u x i).isSome)
    (bits : E.Num fun x => Codec.value fun i => (u x i).getD false)
    (guess : E.Num fun x => Codec.value (w x)) :
    E.Test fun x => M.watch (g x) (u x) (w x) (j x) := by
  have i0 := field_test hg cap guess 0 (by decide)
  have d0 := field_test hg cap guess 1 (by decide)
  have l0 := field_test hg cap guess 2 (by decide)
  have cols := cols_test hg
  exact (book_test hg i0 d0 l0 hj cap present bits).and
    ((M.ends_test hg i0 l0 hj cap bits guess).and
      (M.local_test hg (hj.div cols) (hj.mod cols) cap guess))

end ShortGroups.Clock.Finite
