import ShortGroups.Length
import Mathlib.Data.Nat.Log

/-! A dictionary of short products in a monoid. The letters may already
stand for group elements, or for entries in a Steinberg presentation. -/

namespace ShortGroups.Dictionary
noncomputable section

variable {M X : Type} [Monoid M] {S T : Set M} {n : ℕ}

/-- Adjoin one binary product at a time, keeping all earlier names. -/
inductive Chain (S : Set M) : ℕ → Set M → Prop
  | start : Chain S 0 S
  | mul {m U a b} : Chain S m U → a ∈ U → b ∈ U → Chain S (m+1) (insert (a*b) U)
  | budget {m k U} : Chain S m U → m ≤ k → Chain S k U

private theorem layer (h : Chain S n T) (s : Finset X) (f g : X → M)
    (hf : ∀ i, f i ∈ T) (hg : ∀ i, g i ∈ T) :
    ∃ U, Chain S (n+s.card) U ∧ T ⊆ U ∧ ∀ i ∈ s, f i * g i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨T,by simpa using h,Set.Subset.rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hu,inc,hU⟩ := ih
    rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
    refine ⟨_,hu.mul (inc (hf i)) (inc (hg i)),inc.trans (Set.subset_insert _ _),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hU j hj)

variable [Fintype X]

private theorem table (f : X → M) (ho : 1 ∈ S) (hf : ∀ x, f x ∈ S)
    {q : ℕ} (size : Fintype.card X ≤ q) (large : 2 ≤ q) (d : ℕ) :
    ∃ T, Chain S (2*q^d) T ∧ S ⊆ T ∧
      ∀ w : List X, w.length ≤ d → (w.map f).prod ∈ T := by
  induction d with
  | zero =>
    refine ⟨S,Chain.start.budget (Nat.zero_le _), Set.Subset.rfl,?_⟩
    intro w hw
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hw
    simpa [hw] using ho
  | succ d ih =>
    obtain ⟨T,hT,sub,prev⟩ := ih
    let a (g : Fin (d+1) → X) := f (g 0)
    let b (g : Fin (d+1) → X) := ((List.ofFn (fun j : Fin d => g j.succ)).map f).prod
    obtain ⟨U,hU,inc,new⟩ := layer hT Finset.univ a b (fun g => sub (hf (g 0)))
      (fun _ => prev _ (by simp))
    refine ⟨U,hU.budget ?_,sub.trans inc,?_⟩
    · rw [Finset.card_univ,Fintype.card_pi_const]
      have h := Nat.pow_le_pow_left size (d+1)
      have e : 2*q^d ≤ q^(d+1) := by
        rw [pow_succ,Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ large
      omega
    · intro w hw
      by_cases h : w.length ≤ d
      · exact inc (prev w h)
      have len : w.length = d+1 := by omega
      obtain ⟨g,rfl⟩ : ∃ g : Fin (d+1) → X, w = List.ofFn g := by
        rw [← len]
        exact ⟨_,(List.ofFn_get _).symm⟩
      rw [List.ofFn_succ,List.map_cons,List.prod_cons]
      exact new g (Finset.mem_univ _)

omit [Fintype X] in
private theorem append (f : X → M) (h : Chain S n T) {d : ℕ}
    (ready : ∀ w : List X, w.length ≤ d → (w.map f).prod ∈ T)
    (k : ℕ) (w : List X) (hw : w.length ≤ d*k) :
    ∃ U, Chain S (n+k) U ∧ T ⊆ U ∧ (w.map f).prod ∈ U := by
  induction k generalizing w with
  | zero => exact ⟨T,h,Set.Subset.rfl,ready w (by simpa using hw.trans (by simp : d*0 ≤ d))⟩
  | succ k ih =>
    rw [Nat.mul_succ] at hw
    obtain ⟨U,hu,inc,tail⟩ := ih (w.drop d) (by rw [List.length_drop]; omega)
    rw [← List.take_append_drop d w,List.map_append,List.prod_append,← Nat.add_assoc]
    exact ⟨_,hu.mul (inc (ready _ (by simp))) tail,inc.trans (Set.subset_insert _ _),
      Set.mem_insert _ _⟩

private theorem estimate {b m c : ℕ} (hb : 0 < b) (hm : 2 ≤ m)
    (a : ℕ) (ha : a ≤ c*m) :
    let L := Nat.log 2 m
    let d := L/(2*b)+1
    (2*(2^b)^d + (a/d + 1))*L ≤ (4*2^b+2*b*c+1)*m := by
  let L := Nat.log 2 m
  let j := L/(2*b)
  have e : b*j ≤ L/2 := by
    have := Nat.mul_div_le L (2*b)
    change 2*b*j ≤ L at this
    rw [Nat.mul_assoc] at this
    omega
  have square : 2^(L/2) * 2^(L/2) ≤ m := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L/2 + L/2 ≤ L)).trans
      (Nat.pow_log_le_self _ (by omega))
  have small : (2^b)^j * L ≤ 2*m := by
    rw [← pow_mul]
    have h : L ≤ 2 * 2^(L/2) := by have := Nat.lt_two_pow_self (n := L/2); omega
    calc
      _ ≤ 2^(L/2) * (2 * 2^(L/2)) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) e) h
      _ = 2 * (2^(L/2) * 2^(L/2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 square
  have block : a/(j+1)*L ≤ 2*b*c*m := by
    have ll : L ≤ 2*b*(j+1) := (Nat.lt_mul_div_succ L (by omega : 0 < 2*b)).le
    calc
      _ ≤ a/(j+1)*(2*b*(j+1)) := Nat.mul_le_mul_left _ ll
      _ = 2*b*(a/(j+1)*(j+1)) := by ring
      _ ≤ 2*b*(c*m) := Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans ha)
      _ = _ := by ring
  change (2*(2^b)^(j+1) + (a/(j+1)+1))*L ≤ _
  rw [pow_succ]
  calc
    _ = 2*2^b*((2^b)^j*L) + (a/(j+1)*L + L) := by ring
    _ ≤ 2*2^b*(2*m) + (2*b*c*m + m) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ small)
        (Nat.add_le_add block (Nat.log_le_self _ _))
    _ = _ := by ring

/-- Uniform in the monoid and in the interpretation of the alphabet. -/
theorem compress (X : Type) [Fintype X] (c : ℕ) :
    ∃ C : ℕ, ∀ {M : Type} [Monoid M] {S : Set M} (f : X → M), 1 ∈ S →
      (∀ x, f x ∈ S) → ∀ {m : ℕ}, 2 ≤ m → ∀ w : List X, w.length ≤ c*m →
      ∃ n U, Chain S n U ∧ S ⊆ U ∧ (w.map f).prod ∈ U ∧ n * Nat.log 2 m ≤ C*m := by
  let b := Fintype.card X + 1
  refine ⟨4*2^b+2*b*c+1,?_⟩
  intro M _ S f ho hf m hm w hw
  let d := Nat.log 2 m/(2*b)+1
  have small : Fintype.card X ≤ 2^b :=
    (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have two : 2 ≤ 2^b := (show 2^1 ≤ 2^b from Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  obtain ⟨T,hT,st,ready⟩ := table f ho hf small two d
  obtain ⟨U,hU,tu,done⟩ := append f hT ready (w.length/d + 1) w
    (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le
  exact ⟨_,U,hU,st.trans tu,done,estimate (Nat.succ_pos _) hm _ hw⟩

open Paper Steinberg

variable {G : Type} [Group G]

/-- The initial dictionary is fixed, so its cost is absorbed in a constant. -/
theorem initial {p : SyntaxAt n} (e : G ≃* groupOf p)
    {U : Set (Root 5 → G)} (hu : U.Finite) : ∃ b, HasNames b U := by
  classical
  letI : Fintype U := hu.fintype
  let r := fun i => List.ofFn (p.2.2.2 i)
  let s := Set.range fun i => FreeGroup.mk (r i)
  let g : Fin p.1.val → groupOf p := @PresentedGroup.of _ s
  let f := e.symm ∘ g
  have P : Sheet g r := canonical r
  have Q : Sheet f r := by
    refine ⟨?_,?_,?_⟩
    · intro i
      change value (e.symm.toMonoidHom ∘ g) _ = _
      rw [← map_value,P.valid,map_one]
    · intro D inst a h
      obtain ⟨φ,hφ⟩ := P.lift a h
      exact ⟨φ.comp e.toMonoidHom,fun i => by simp [f,hφ]⟩
    · intro D inst φ ψ h
      have hh := P.unique (φ.comp e.symm.toMonoidHom) (ψ.comp e.symm.toMonoidHom) h
      ext x
      simpa using DFunLike.congr_fun hh (e x)
  have every (x : G) : ∃ w, x = value f w := by
    obtain ⟨z,hz⟩ := PresentedGroup.mk_surjective s (e x)
    obtain ⟨u,rfl⟩ := Quot.exists_rep z
    refine ⟨u,?_⟩
    change x = value (e.symm.toMonoidHom ∘ g) _
    rw [← map_value]
    have he : value g u = e x := by
      unfold value
      rw [← FreeGroup.lift_mk,
        ← FreeGroup.lift_unique (f := g) (PresentedGroup.mk s) (fun _ => rfl)]
      exact hz
    rw [he]
    exact (e.symm_apply_apply _).symm
  let x := fun i : U × Root 5 => i.1.val i.2
  choose w hw using fun i => every (x i)
  let k := p.1.val + p.2.1.val + ∑ i, (r i).length
  have cap : Fits r k := by
    constructor
    · rw [Fintype.card_fin]; unfold k; omega
    · rw [Fintype.card_fin]; unfold k; omega
    · unfold k; omega
  exact ⟨_,_ ⊕ U × Root 5,_ ⊕ U × Root 5,inferInstance,inferInstance,_,_,
    Q.extend w x hw,cap.extend w,fun y hy j => ⟨.inr (⟨y,hy⟩,j),rfl⟩⟩

/-- Only one root is imposed. All other new relators are definitions. -/
theorem impose_one {U : Set (Root 5 → G)} (D : HasNames n U) {x : Root 5 → G}
    (hx : x ∈ U) (j : Root 5) :
    ∃ p : SyntaxAt (n+1), cost p ≤ n+1 ∧
      Nonempty ((G ⧸ Subgroup.normalClosure {x j}) ≃* groupOf p) := by
  obtain ⟨A,I,fa,fi,g,r,P,cap,key⟩ := D
  obtain ⟨a,ha⟩ := key x hx j
  let z : Unit → A := fun _ => a
  let N := Subgroup.normalClosure {x j}
  have eq : Set.range (g ∘ z) = {x j} := by
    ext y
    simp [z,ha,eq_comm]
  have Q := P.quotient z (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (by rw [eq,QuotientGroup.ker_mk'])
  have C := cap.impose z
  rw [Fintype.card_unit] at C
  exact toSyntax Q C

private def allRoots (x : G) : Root 5 → G := fun _ => x

private theorem group_names {S T : Set G} (h : Chain S n T) :
    Named (allRoots '' S) (n*60) (allRoots '' T) := by
  induction h with
  | start => exact .start
  | budget _ h ih => exact ih.budget (Nat.mul_le_mul_right _ h)
  | @mul m U a b _ ha hb ih =>
    let x : ↥(allRoots '' U) := ⟨_,Set.mem_image_of_mem _ ha⟩
    let y : ↥(allRoots '' U) := ⟨_,Set.mem_image_of_mem _ hb⟩
    let w : Root 5 → List (Steinberg.Letter (allRoots '' U)) :=
      fun p => [(x,p,false),(y,p,false)]
    have cost : gateCost w = 60 := by simp [gateCost,w,root_count]
    rw [Set.image_insert_eq,Nat.succ_mul]
    have h := ih.step (allRoots (a*b)) w (fun p => by
      change [a,b].prod = a*b
      simp)
    rw [cost] at h
    exact h

theorem scaled {a b k n C m : ℕ}
    (size : n * Nat.log 2 m ≤ C*m) :
    (b + (n+k)*a + 1) * Nat.log 2 m ≤ (b + (C+k)*a + 1)*m := by
  have lg := Nat.log_le_self 2 m
  have l : (n+k)*Nat.log 2 m ≤ (C+k)*m := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add size (Nat.mul_le_mul_left k lg)
  rw [Nat.add_mul _ 1, Nat.add_mul b, Nat.add_mul _ 1 m, Nat.add_mul b _ m]
  rw [Nat.mul_right_comm (n+k),Nat.mul_right_comm (C+k)]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ lg) (Nat.mul_le_mul_right _ l))
    (Nat.mul_le_mul_left _ lg)

/-- Adding a signed word of length at most cm to a fixed finite
presentation costs O(m / log m) letters, counting every definition. -/
theorem signed {p : SyntaxAt n} (e : G ≃* groupOf p) (g : X → G) (c : ℕ) :
    ∃ C : ℕ, ∀ {m}, 2 ≤ m → ∀ w : Paper.Word X, w.length ≤ c*m →
      ∃ b, b * Nat.log 2 m ≤ C*m ∧ ∃ q : SyntaxAt b, cost q ≤ b ∧
        Nonempty ((G ⧸ Subgroup.normalClosure {value g w}) ≃* groupOf q) := by
  let f : X × Bool → G := fun x => bif x.2 then g x.1 else (g x.1)⁻¹
  let S := insert (1 : G) (Set.range f)
  have fs : S.Finite := (Set.finite_range f).insert _
  obtain ⟨b,hb⟩ := initial e (fs.image allRoots)
  obtain ⟨C,hC⟩ := compress (X × Bool) c
  refine ⟨b+C*60+1,?_⟩
  intro m hm w hw
  obtain ⟨t,U,hU,_,y,sz⟩ := hC (S := S) f (Set.mem_insert _ _)
    (fun x => Set.mem_insert_of_mem _ (Set.mem_range_self x)) hm w hw
  have D := definitions hb (group_names hU)
  exact ⟨_,scaled (a:=60) (k:=0) (b:=b) sz,
    impose_one D (Set.mem_image_of_mem _ y) ⟨0,1,by decide⟩⟩

variable {R : Type} [Ring R]

private theorem built {S T : Set R} (h : Chain S n T) : Selector.Built S n T := by
  induction h with
  | start => exact .start
  | mul _ ha hb ih => exact ih.mul ha hb
  | budget _ h ih => exact ih.budget h

/-- The same dictionary for the entry 1 + L s(w) M of one transvection. -/
theorem root {p : SyntaxAt n} (e : G ≃* groupOf p) (F : Family 5 R G)
    (j : Root 5) (L M : R) (s : X → R) (c : ℕ) :
    ∃ C : ℕ, ∀ {m}, 2 ≤ m → ∀ w : List X, w.length ≤ c*m →
      ∃ b, b * Nat.log 2 m ≤ C*m ∧ ∃ q : SyntaxAt b, cost q ≤ b ∧
        Nonempty ((G ⧸ Subgroup.normalClosure {F.x j (1 + L * (w.map s).prod * M)}) ≃* groupOf q) := by
  let S := insert (1 : R) (insert L (insert M (Set.range s)))
  have fs : S.Finite := (((Set.finite_range s).insert M).insert L).insert _
  obtain ⟨b,hb⟩ := initial e (fs.image F.wire)
  obtain ⟨C,hC⟩ := compress X c
  refine ⟨b+(C+3)*100+1,?_⟩
  intro m hm w hw
  obtain ⟨t,U,hU,sub,y,sz⟩ := hC (S := S) s (Set.mem_insert _ _)
    (fun x => by simp [S]) hm w hw
  have B := (built hU).mul (sub (show L ∈ S by simp [S])) y
  have B' := B.mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (sub (show M ∈ S by simp [S])))
  have E := B'.add (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (sub (Set.mem_insert _ _))))
    (Set.mem_insert _ _)
  have D := definitions hb (F.name_circuit (by decide) E)
  exact ⟨_,scaled (a:=100) (k:=3) (b:=b) sz,
    impose_one D (Set.mem_image_of_mem _ (Set.mem_insert _ _)) j⟩


end
end ShortGroups.Dictionary
