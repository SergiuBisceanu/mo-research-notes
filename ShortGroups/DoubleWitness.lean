import ShortGroups.PowerWitness

/-!
The maximum order of an individual named generator. Keep a second
word of the same length as the first, and rewrite only the first word.
Reading the bottom row in a free monoid gives a coefficient test on
the actual quotient. The proof follows the name of the product of two
transvections through the presentation isomorphism. The last sections
derive both growth comparisons and the degree calculation.
-/

noncomputable section

namespace ShortGroups.PowerWitness
open Steinberg

section Double

open Transfer Span.Presentation
variable {A : Type} {k : ℕ} (T : Table A) (ok : ZMod (2^k) → A → Prop)

/-- For finite quotients the second row has exactly the length of the
top row. All choices of the untouched letters occur in the table. -/
def double : Table (A × A) where
  replace x y := T.replace (x.map Prod.fst) (y.map Prod.fst) ∧ x.map Prod.snd = y.map Prod.snd
  zero x := T.zero (x.map Prod.fst)
  reverse h := ⟨T.reverse h.1,h.2.symm⟩
  size h := by simpa using T.size h.1
  zero_size h := by simpa using T.zero_size h

def top (s : ZMod (2^k)) (a : A × A) := ok s a.1

theorem top_compatible (s : ZMod (2^k)) (w : List (A × A)) :
    Paths.compatible (top ok) s w ↔ Paths.compatible ok s (w.map Prod.fst) := by
  induction w generalizing s with
  | nil => simp [Paths.compatible]
  | cons a w ih => simp only [List.map_cons,Paths.compatible,top,ih]

variable {T ok}

theorem top_preserves (h : Preserves T ok) : Preserves (double T) (top ok) := by
  intro u v e s
  rw [top_compatible,top_compatible,h _ _ e.1]

private theorem lift_step {w : List (A × A)} {y : List A} (e : T.Step (w.map Prod.fst) y) :
    ∃ z, (double T).Step w z ∧ z.map Prod.fst = y := by
  obtain ⟨p,a,b,s,eq,rfl,h⟩ := e
  obtain ⟨u,t,rfl,hu,ht⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨q,v,rfl,hq,hv⟩ := List.map_eq_append_iff.mp hu
  have len : b.length = (v.map Prod.snd).length := by
    rw [← (T.size h).2.2,← hv,List.length_map,List.length_map]
  refine ⟨q ++ b.zip (v.map Prod.snd) ++ t,⟨q,v,_,t,rfl,rfl,?_,?_⟩,?_⟩
  · rwa [hv,List.map_fst_zip len.le]
  · exact (List.map_snd_zip len.ge).symm
  · rw [List.map_append,List.map_append,List.map_fst_zip len.le,hq,ht]

theorem survives_top {w : List (A × A)} (hw : (double T).Survives w) :
    T.Survives (w.map Prod.fst) := by
  intro y e
  have lifts : ∃ z, (double T).Reach w z ∧ z.map Prod.fst = y := by
    induction e with
    | refl => exact ⟨w,.refl,rfl⟩
    | tail _ step ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      obtain ⟨u,hu,eq⟩ := lift_step step
      exact ⟨u,hz.tail hu,eq⟩
  obtain ⟨z,hz,rfl⟩ := lifts
  rintro ⟨p,a,s,eq,h⟩
  obtain ⟨u,t,rfl,hu,_⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨q,v,rfl,_,hv⟩ := List.map_eq_append_iff.mp hu
  exact hw _ hz ⟨q,v,t,rfl,show T.zero (v.map Prod.fst) by rwa [hv]⟩

theorem visible_top {l : ℕ} (h : Paper.visible (double T) (top ok) l) :
    Paper.visible T ok l := by
  obtain ⟨w,hw,⟨s,hc⟩,hs⟩ := h
  exact ⟨w.map Prod.fst,by simpa,⟨s,(top_compatible ok s w).mp hc⟩,survives_top hs⟩

private def row {R : Type} [Ring R] (v : A → R) (a : A × A) : Rows A R :=
  MonoidAlgebra.single (FreeMonoid.of a.2) (v a.1)

private theorem row_product {S : Type} [Ring S] (v : A → S) (w : List (A × A)) :
    (w.map (row v)).prod = MonoidAlgebra.single (FreeMonoid.ofList (w.map Prod.snd))
      ((w.map Prod.fst).map v).prod := by
  induction w with
  | nil => simp [MonoidAlgebra.one_def]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [row,MonoidAlgebra.single_mul_single,List.map_cons,List.prod_cons,
      FreeMonoid.ofList_cons]

private theorem row_rules (T : Table A) (ok : ZMod (2^k) → A → Prop) :
    Span.Rules (double T) (row (letters T ok)) where
  replace e := by rw [row_product,row_product,e.2,(rules T ok).replace e.1]
  zero e := by rw [row_product,(rules T ok).zero e,MonoidAlgebra.single_zero]

private theorem map_atom {S B : Type} [Ring S] [Ring B] (f : S →+* B)
    (x : Fin k → Bool → S) (w : Selector.Bits k) :
    f (Selector.atom x w) = Selector.atom (fun i b => f (x i b)) w := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [Selector.atom,Selector.atom,map_mul,ih]; rfl

private theorem map_mask {S B : Type} [Ring S] [Ring B] (f : S →+* B)
    (x : ℕ → S) (a : A × A) :
    f (Span.mask x ok a.1) = Span.mask (f ∘ x) (top ok) a := by
  classical
  rw [Span.mask,Span.mask,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold top
  split
  · rw [Phases.phase,Phases.phase,map_atom]
    congr 1
    funext j b
    cases b <;> simp [Phases.choice]
  · exact map_zero f

/-- Reading the bottom row in the free monoid gives simultaneous
coefficient tests on the actual presented quotient. -/
theorem row_model (h : Preserves T ok) :
    ∃ f : Q (double T) (top ok) →+* Rows A (Q T ok),
      ∀ a, f (letters (double T) (top ok) a) =
        MonoidAlgebra.single (FreeMonoid.of a.2) (letters T ok a.1) := by
  letI := characteristic h
  letI : CharP (Rows A (Q T ok)) 2 := rows_char
  let f : Q T ok →+* Rows A (Q T ok) := MonoidAlgebra.singleOneRingHom
  let z := f ∘ Span.Presentation.bits T ok
  have hz : Phases.Projections k z := by
    constructor
    · intro i hi j hj
      exact ((projections T ok).commute i hi j hj).map f
    · intro i hi
      simp only [z,Function.comp_apply,← map_mul,(projections T ok).idem i hi]
  have ha : Span.Increments k z (row (letters T ok)) := by
    intro a i hi
    have low : Phases.lower z i = f (Phases.lower (Span.Presentation.bits T ok) i) := by
      rw [Phases.lower,Phases.lower,map_list_prod,List.map_map]
    rw [low,show z i = f (Span.Presentation.bits T ok i) from rfl,← map_add]
    simp only [row,f,MonoidAlgebra.singleOneRingHom_apply,MonoidAlgebra.single_mul_single,
      mul_one,one_mul,increments T ok _ i hi]
  have hok : Span.Allowed z (row (letters T ok)) (top ok) := by
    intro a
    rw [← map_mask f]
    simp only [row,f,MonoidAlgebra.singleOneRingHom_apply,MonoidAlgebra.single_mul_single,
      one_mul,allowed T ok a.1]
  exact ⟨lift (row_rules T ok) hz ha hok,lift_letter (row_rules T ok) hz ha hok⟩

variable [Fintype A]

def diagonalSum (T : Table A) (ok : ZMod (2^k) → A → Prop) : Q (double T) (top ok) :=
  ∑ a : A, letters (double T) (top ok) (a,a)

theorem diagonal_hit (h : Preserves T ok) {t : ℕ} (ht : Paper.visible T ok t) :
    ∃ f : Q (double T) (top ok) →+ Q T ok,
      (∀ i < t, f (diagonalSum T ok ^ i) = 0) ∧ f (diagonalSum T ok ^ t) ≠ 0 := by
  obtain ⟨s,w,rfl,hw⟩ := (bottom h t).mp ht
  obtain ⟨f,hf⟩ := row_model h
  let tag := fun _ : A => ()
  have e : f (diagonalSum T ok) = packet (letters T ok) tag [()] := by
    simp [diagonalSum,map_sum,hf,tag,packet,choose]
  have eq : w.map tag = turns [()] w.length := by
    simp [tag,turns]
  refine ⟨(read w).comp f.toAddMonoidHom,?_,?_⟩
  · intro i hi
    change read w (f (diagonalSum T ok ^ i)) = 0
    rw [map_pow,e,packet_pow,read_packet,if_neg]
    intro he
    have he' := congrArg List.length he
    simp [turns_length] at he'
    omega
  · change read w (f (diagonalSum T ok ^ w.length)) ≠ 0
    rw [map_pow,e,packet_pow,read_packet,if_pos eq]
    intro he
    exact hw (by simp [term,he])

/-- The diagonal sum detects exactly the surviving lengths.
For the reverse implication expand one letter at a time, keeping
the current prefix and its starting phase fixed. -/
theorem diagonal_ne_zero_iff (h : Preserves T ok) (t : ℕ) :
    diagonalSum T ok ^ t ≠ 0 ↔ Paper.visible T ok t := by
  constructor
  · intro hn
    by_contra absent
    let V := double T
    let f := top ok
    letI := characteristic (top_preserves h)
    let z := Phases.phase (k := k) (Span.Presentation.bits V f)
    have vanish (s : ZMod (2^k)) (n : ℕ) (u : List (A × A)) (len : u.length+n=t) :
        term z (letters V f) (s,u) * diagonalSum T ok ^ n = 0 := by
      induction n generalizing u with
      | zero =>
        rw [pow_zero,mul_one]
        by_contra ne
        exact absent (visible_top ((bottom (top_preserves h) t).mpr ⟨s,u,by omega,ne⟩))
      | succ n ih =>
        rw [pow_succ',← mul_assoc]
        conv_lhs => lhs; rhs; unfold diagonalSum
        rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_eq_zero
        intro a _
        have step := ih (u ++ [(a,a)]) (by simp; omega)
        simpa only [term,List.map_append,List.map_cons,List.map_nil,List.prod_append,
          List.prod_cons,List.prod_nil,mul_one,← mul_assoc,V,f] using step
    apply hn
    have e : ∑ s, z s = 1 := Phases.sum_phases _ k
    rw [← one_mul (diagonalSum T ok ^ t),← e,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro s _
    simpa [term] using vanish s t [] (by simp)
  · intro ht zero
    obtain ⟨f,_,hit⟩ := diagonal_hit h ht
    exact hit (by rw [zero,map_zero])

theorem diagonal_no_return (h : Preserves T ok) {t d : ℕ} (ht : Paper.visible T ok t)
    (hd : 0 < d) (le : d ≤ t) : element (diagonalSum T ok) ^ d ≠ 1 := by
  obtain ⟨f,low,hit⟩ := diagonal_hit h ht
  exact no_return f low hit hd le

/-- Each surviving length gives an order bound in the finite case.
In the infinite case the same designated element has infinite order. -/
theorem diagonal_order (h : Preserves T ok) :
    (Finite (St 5 (Q (double T) (top ok))) ↔ ∃ B, ∀ n, Paper.visible T ok n → n ≤ B) ∧
    (IsOfFinOrder (element (diagonalSum T ok)) ↔ Finite (St 5 (Q (double T) (top ok)))) ∧
    ∀ t, Paper.visible T ok t → IsOfFinOrder (element (diagonalSum T ok)) →
      t < orderOf (element (diagonalSum T ok)) := by
  have large (t) (ht : Paper.visible T ok t) (fin : IsOfFinOrder (element (diagonalSum T ok))) :
      t < orderOf (element (diagonalSum T ok)) :=
    lt_of_not_ge fun le => diagonal_no_return h ht fin.orderOf_pos le (pow_orderOf_eq_one _)
  have bd (fin : IsOfFinOrder (element (diagonalSum T ok))) :
      ∃ B, ∀ n, Paper.visible T ok n → n ≤ B :=
    ⟨_,fun t ht => (large t ht fin).le⟩
  have finite : (∃ B, ∀ n, Paper.visible T ok n → n ≤ B) →
      Finite (St 5 (Q (double T) (top ok))) := by
    rintro ⟨B,hB⟩
    haveI : Finite (Q (double T) (top ok)) :=
      finite_span _ _ (spanning (top_preserves h)) B (fun q hq =>
        hB _ (visible_top ((bottom (top_preserves h) _).mpr ⟨q.1,q.2,rfl,hq⟩)))
    exact finite_ring (by decide)
  exact ⟨⟨fun _ => bd (isOfFinOrder_of_finite _),finite⟩,
    ⟨fun h => finite (bd h),fun _ => isOfFinOrder_of_finite _⟩,large⟩

end Double

section Names

open Paper Span.Presentation
variable {n : ℕ} {G A I : Type} [Group G] {f : A → G} {r : I → Paper.Word A}

/-- The indicated generator in the ordinary finite presentation. -/
def generator (p : SyntaxAt n) (a : Fin p.1.val) : groupOf p := PresentedGroup.of a

/-- Retain the images of the generators in the presentation isomorphism. -/
private theorem named_equiv (P : Sheet f r) :
    ∃ e : G ≃* PresentedGroup (Set.range fun i => FreeGroup.mk (r i)),
      ∀ a, e (f a) = PresentedGroup.of a := by
  let S := Set.range fun i => FreeGroup.mk (r i)
  let u := @PresentedGroup.of A S
  have v (i : I) : value u (r i) = 1 := by
    unfold value
    rw [← FreeGroup.lift_mk, ← FreeGroup.lift_unique (f := u) (PresentedGroup.mk S)
      (fun _ => rfl)]
    exact PresentedGroup.one_of_mem ⟨i,rfl⟩
  obtain ⟨φ,hφ⟩ := P.lift u v
  have sat : ∀ x ∈ S, FreeGroup.lift f x = 1 := by
    rintro _ ⟨i,rfl⟩
    rw [FreeGroup.lift_mk]
    exact P.valid i
  let ψ := PresentedGroup.toGroup sat
  have hψ (a : A) : ψ (u a) = f a := PresentedGroup.toGroup.of _
  have l : ψ.comp φ = MonoidHom.id G := P.unique _ _ (fun a => by
    rw [MonoidHom.comp_apply,hφ,hψ]; rfl)
  have d : φ.comp ψ = MonoidHom.id (PresentedGroup S) := PresentedGroup.ext (fun a => by
    change φ (ψ (u a)) = u a
    rw [hψ,hφ])
  exact ⟨⟨⟨φ,ψ,DFunLike.congr_fun l,DFunLike.congr_fun d⟩,φ.map_mul⟩,hφ⟩

private theorem named_syntax [Fintype A] [Fintype I] (P : Sheet f r)
    (cap : Paper.Fits r n) (x : A) :
    ∃ (p : SyntaxAt n) (i : Fin p.1.val) (e : G ≃* groupOf p),
      cost p ≤ n ∧ e (f x) = generator p i := by
  let a := Fintype.equivFin A
  let i := (Fintype.equivFin I).symm
  let w := fun j => rename a (r (i j))
  have total : ∑ j, (w j).length ≤ n := by
    simpa [w,i.sum_comp (fun j => (r j).length)] using
      (i.sum_comp (fun j => (r j).length)).le.trans cap.letters
  have cap' (j) : (w j).length ≤ n :=
    le_trans (Finset.single_le_sum (f := fun t => (w t).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) total
  let p : SyntaxAt n := ⟨⟨_,Nat.lt_succ_of_le cap.names⟩,⟨_,Nat.lt_succ_of_le cap.count⟩,
    fun j => ⟨_,Nat.lt_succ_of_le (cap' j)⟩,fun j => (w j).get⟩
  have named : Sheet (f ∘ a.symm) (fun j => List.ofFn (w j).get) := by
    simp only [List.ofFn_get]
    exact P.renumber a i
  obtain ⟨e,he⟩ := named_equiv named
  refine ⟨p,a x,e,total,?_⟩
  have eq := he (a x)
  rw [Function.comp_apply,Equiv.symm_apply_apply] at eq
  exact eq

variable {R : Type} [Ring R] {S U : Set R} {m : ℕ}

private theorem keep (h : Selector.Built S m U) : S ⊆ U := by
  induction h with
  | start => exact Set.Subset.rfl
  | add _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | budget _ _ ih => exact ih

private theorem add_sum (h : Selector.Built S m U) (x : A → R)
    (hx : ∀ a, x a ∈ S) (hz : 0 ∈ S) (s : Finset A) :
    ∃ V, Selector.Built S (m + s.card) V ∧ U ⊆ V ∧ ∑ a ∈ s, x a ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, by simpa using h, Set.Subset.rfl,by simpa using keep h hz⟩
  | @insert a s ha ih =>
    obtain ⟨V,hV,hu,hs⟩ := ih
    rw [Finset.card_insert_of_notMem ha,← Nat.add_assoc,Finset.sum_insert ha]
    exact ⟨_,hV.add (keep hV (hx a)) hs,hu.trans (Set.subset_insert _ _),Set.mem_insert _ _⟩

private theorem named_compile (s : Finset R)
    (base : HasNames n ((roots 5 R).wire '' S))
    (d : Selector.Built S m U) (kill : (s : Set R) ⊆ U)
    (x : R) (hx : x ∈ U) (ho : 1 ∈ U)
    {b : ℕ} (size : n + m * 100 + s.card * 20 + 3 ≤ b) :
    ∃ (p : SyntaxAt b) (i : Fin p.1.val)
      (e : St 5 (TwoSidedIdeal.span (s : Set R)).ringCon.Quotient ≃* groupOf p),
      cost p ≤ b ∧
        e (element ((TwoSidedIdeal.span (s : Set R)).ringCon.mk' x)) = generator p i := by
  classical
  obtain ⟨B,J,fb,fj,g,u,P,cap,key⟩ :=
    definitions base ((roots 5 R).name_circuit (by decide) d)
  let π := reduce 5 (s : Set R)
  obtain ⟨a,ha⟩ := key _ (Set.mem_image_of_mem _ hx) upper
  obtain ⟨c,hc⟩ := key _ (Set.mem_image_of_mem _ ho) lower
  choose z hz using fun j : ↥s × Root 5 =>
    key _ (Set.mem_image_of_mem _ (kill j.1.property)) j.2
  have eq : Set.range (g ∘ z) = extra 5 (s : Set R) := by
    ext y
    constructor
    · rintro ⟨⟨a,p⟩,rfl⟩
      exact ⟨a,a.property,p,hz (a,p)⟩
    · rintro ⟨a,ha,p,rfl⟩
      exact ⟨(⟨a,ha⟩,p),hz _⟩
  have Q := P.quotient z π (reduce_surjective 5 (s : Set R)) (by
    rw [eq]; exact reduce_kernel 5 _ (by decide))
  let w := fun _ : Unit => [(a,true),(c,true)]
  let v := fun _ : Unit => element ((TwoSidedIdeal.span (s : Set R)).ringCon.mk' x)
  have he (j : Unit) : v j = value (π ∘ g) (w j) := by
    change element _ = π (g a) * (π (g c) * 1)
    rw [ha,hc,mul_one]
    unfold Family.wire π element
    rw [reduce_x,reduce_x,map_one]
  have C := (cap.impose z).extend w
  have le : n + m * (5 * (5 - 1) * 5) + Fintype.card (↥s × Root 5) +
      (∑ j, ((w j).length + 1)) ≤ b := by
    rw [Fintype.card_prod,root_count,Fintype.card_coe]
    simpa [w] using size
  exact named_syntax (Q.extend w v he)
    ⟨C.names.trans le,C.count.trans le,C.letters.trans le⟩ (.inr ())

end Names

section Presented

open Span.Presentation Transfer
variable {A : Type} [Fintype A] {k b : ℕ} (T : Table A) (ok : ZMod (2^k) → A → Prop)

/-- The extra definition is a product of two already named root elements.
A sum of all the diagonal letters costs at most one gate per letter. -/
theorem named_presentation
    (size : charge (Fintype.card (A × A)) k + Fintype.card A * 100 + 3 ≤ b) :
    ∃ (p : SyntaxAt b) (i : Fin p.1.val) (e : St 5 (Q (double T) (top ok)) ≃* groupOf p),
      cost p ≤ b ∧ e (element (diagonalSum T ok)) = generator p i := by
  let S : Set (Free (A × A) k) := {0,1} ∪ Set.range (FreeAlgebra.ι (ZMod 2))
  obtain ⟨U,s,build,eq,count,kill⟩ :=
    Span.Presentation.compile (double T) (top ok) S (by simp [S]) (by simp [S])
      (fun i => Or.inr ⟨i,rfl⟩)
  let x := fun a : A => letterVar k (a,a)
  obtain ⟨V,hV,hu,hx⟩ := add_sum build x (fun a => Or.inr ⟨.inl (a,a),rfl⟩)
    (by simp [S]) Finset.univ
  have base : Paper.HasNames (20000 * (1 + Fintype.card ((A × A) ⊕ Fin k))^4)
      ((roots 5 (Free (A × A) k)).wire '' S) :=
    Paper.free (fun f => ⟨f.extend,f.extend_x⟩) short_hom_ext
  have bound :
      20000 * (1 + Fintype.card ((A × A) ⊕ Fin k))^4 +
      (gates (Fintype.card (A × A)) k + (Finset.univ : Finset A).card) * 100 +
        s.card * 20 + 3 ≤ b := by
    rw [Fintype.card_sum,Fintype.card_fin,← Nat.add_assoc,Finset.card_univ,add_mul,
      Nat.mul_comm _ 100,Nat.mul_comm _ 20]
    unfold charge at size
    omega
  have result := named_compile s base hV (kill.trans hu) _ hx (hu (keep build (by simp [S]))) bound
  rw [eq] at result
  have e : (TwoSidedIdeal.span (relations (double T) (top ok))).ringCon.mk' (∑ a, x a) =
      diagonalSum T ok := by
    rw [map_sum]; rfl
  rw [e] at result
  exact result

private theorem perfect_image {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (h : commutator G = ⊤) : commutator H = ⊤ := by
  let f := e.toMonoidHom
  have eq : Subgroup.map f ⊤ = ⊤ := by
    rw [← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.surjective
  have he := congrArg (Subgroup.map f) h
  rw [commutator_def,Subgroup.map_commutator,eq] at he
  exact he

theorem word_group (h : Preserves T ok)
    (size : charge (Fintype.card A * Fintype.card A) k + Fintype.card A * 100 + 3 ≤ b) :
    ∃ (p : SyntaxAt b) (i : Fin p.1.val), cost p ≤ b ∧ commutator (groupOf p) = ⊤ ∧
      (Finite (groupOf p) ↔ ∃ B, ∀ n, Paper.visible T ok n → n ≤ B) ∧
      (IsOfFinOrder (generator p i) ↔ Finite (groupOf p)) ∧
      ∀ t, Paper.visible T ok t → Finite (groupOf p) → t < orderOf (generator p i) := by
  obtain ⟨p,i,e,hp,he⟩ := named_presentation T ok (b := b) (by rwa [Fintype.card_prod])
  obtain ⟨bd,fin,large⟩ := diagonal_order h
  have ff : Finite (groupOf p) ↔ Finite (St 5 (Q (double T) (top ok))) :=
    ⟨fun _ => Finite.of_injective _ e.injective,fun _ => Finite.of_surjective _ e.surjective⟩
  refine ⟨p,i,hp,perfect_image e (perfect (by decide)),ff.trans bd,
    ⟨fun h => ?_,fun _ => isOfFinOrder_of_finite _⟩,fun t ht f => ?_⟩
  · rw [← he] at h
    apply ff.mpr
    apply fin.mp
    simpa using e.symm.toMonoidHom.isOfFinOrder h
  · rw [← he,e.orderOf_eq]
    exact large t ht (fin.mpr (ff.mp f))

end Presented

section Programs
open Span.Presentation Transfer Sampling

def multiplier (r : ℕ) := scale (r*r) + r*100 + 3

theorem program_generator {M : Machine} {r : Rules M} (I : r.Implements)
    {m n : ℕ} (hm : 16 ≤ m) (p : List Bool) (fit : p.length ≤ m * Nat.log 2 m)
    (room : multiplier (@Fintype.card _ (r.finite 0)) * m ≤ n) :
    ∃ (d : SyntaxAt n) (i : Fin d.1.val), cost d ≤ n ∧ commutator (groupOf d) = ⊤ ∧
      (Finite (groupOf d) ↔ ∃ t, M p = some t) ∧
      (IsOfFinOrder (generator d i) ↔ Finite (groupOf d)) ∧
      ∀ t, M p = some t → t < orderOf (generator d i) := by
  letI := r.finite 0
  let f := r.track p (exponent m) 0
  have one : f.jump = 1 := by simp [f,Rules.track,Packet.tape,stride]
  have h : Preserves (r.T 0) f.ok := by
    intro u v e s
    rw [← f.unit_jump one,← f.unit_jump one]
    exact r.fixed p (exponent m) 0 e s
  obtain ⟨D,hD⟩ := Rules.build I (fits fit) (exponent_large hm).1
  have link (l) : D.live 0 l ↔ Paper.visible (r.T 0) f.ok l := by
    rw [hD]
    change (r.T 0).live (fun w => ∃ s, f.Fits s w) l ↔ (r.T 0).live _ l
    simp only [f.unit_jump one]
  have size : charge (Fintype.card (r.cell 0) * Fintype.card (r.cell 0)) (exponent m) +
      Fintype.card (r.cell 0) * 100 + 3 ≤ n := by
    apply le_trans _ room
    rw [multiplier,add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (linear_charge _ hm)
      (Nat.le_mul_of_pos_right _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨d,i,cost,perfect,finite,fin,large⟩ := word_group _ _ h size
  have e : Finite (groupOf d) ↔ ∃ t, M p = some t := by
    rw [finite,← D.bounded_iff,Tower.boundedAt]
    simp only [link]
  refine ⟨d,i,cost,perfect,e,fin,fun t ht => ?_⟩
  obtain ⟨l,hl,le⟩ := D.long_word t (fun s hs => by rw [ht] at hs; cases hs; exact le_rfl)
  exact lt_of_le_of_lt le (large l ((link l).mp hl) (e.mpr ⟨t,ht⟩))

/-- The order bound applies to one of the ordinary generators. In the
divergent case this same generator has infinite order. -/
theorem program_generators :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16, ∀ p : List Bool, p.length ≤ m * Nat.log 2 m →
      ∀ n ≥ C*m, ∃ (d : SyntaxAt n) (i : Fin d.1.val),
        cost d ≤ n ∧ commutator (groupOf d) = ⊤ ∧
        (Finite (groupOf d) ↔ ∃ t, Interpreter.U p = some t) ∧
        (IsOfFinOrder (generator d i) ↔ Finite (groupOf d)) ∧
        ∀ t, Interpreter.U p = some t → t < orderOf (generator d i) := by
  let u := universalRules
  refine ⟨multiplier (@Fintype.card _ (u.levels.finite 0)),
    by unfold multiplier; omega,fun m hm p len n room => ?_⟩
  obtain ⟨d,i,c,h,finite,fin,bound⟩ := program_generator u.implements hm p len room
  refine ⟨d,i,c,h,?_,fin,fun t ht => ?_⟩
  · rw [finite]
    have eq : u.M p = none ↔ Interpreter.U p = none :=
      Raw.Standard.Wiring.exists_rules.choose_spec p
    cases e : u.M p <;> cases f : Interpreter.U p <;> simp_all
  · obtain ⟨s,hs,le⟩ := u.exec p t ht
    exact lt_of_le_of_lt le (bound s hs)

end Programs

section Growth

open Classical in
/-- Largest order of a generator among the finite perfect groups at this budget. -/
def generatorOrder (n : ℕ) : ℕ :=
  Finset.univ.sup fun p : SyntaxAt n =>
    if cost p ≤ n ∧ commutator (groupOf p) = ⊤ ∧ Finite (groupOf p) then
      Finset.univ.sup fun i => orderOf (generator p i)
    else 0

theorem generator_le {n : ℕ} (p : SyntaxAt n) (i : Fin p.1.val) (c : cost p ≤ n)
    (h : commutator (groupOf p) = ⊤) (fin : Finite (groupOf p)) :
    orderOf (generator p i) ≤ generatorOrder n := by
  unfold generatorOrder
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ p))
  dsimp only
  rw [if_pos ⟨c,h,fin⟩]
  exact Finset.le_sup (f := fun j => orderOf (generator p j)) (Finset.mem_univ i)

theorem generator_le_perfect (n : ℕ) : generatorOrder n ≤ perfectOrder n := by
  apply Finset.sup_le
  intro p _
  split
  next h =>
    obtain ⟨c,h,fin⟩ := h
    apply Finset.sup_le
    exact fun i _ => orderOf_le_card.trans (perfect_le p c h)
  next => exact Nat.zero_le _

theorem generator_lower :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16, ∀ n ≥ C*m,
      busy Interpreter.U (m * Nat.log 2 m) ≤ generatorOrder n := by
  obtain ⟨C,pos,t⟩ := program_generators
  refine ⟨C,pos,fun m hm n room => ?_⟩
  apply Finset.sup_le
  intro p _
  have fit : (input p).length ≤ m * Nat.log 2 m := by
    simp only [input,List.length_ofFn]
    exact Nat.le_of_lt_succ p.1.isLt
  obtain ⟨d,i,c,h,finite,_,bound⟩ := t m hm _ fit n room
  cases eq : Interpreter.U (input p) with
  | none => exact Nat.zero_le _
  | some s => exact (bound s eq).le.trans (generator_le d i c h (finite.mpr ⟨s,eq⟩))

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

theorem generator_bits {V : Machine} (ev : Invariance.Effective V) (uv : Invariance.Universal V) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      busy V (n * Nat.log 2 n / a) ≤ generatorOrder n ∧
      generatorOrder n ≤ perfectOrder n ∧ perfectOrder n ≤ maxOrder n ∧
      maxOrder n ≤ busy V (b * n * Nat.log 2 n) := by
  obtain ⟨tag,h⟩ := Invariance.padded_universal V ev
  obtain ⟨_,b,_,hb,N,hi⟩ := ShortGroups.bits ev uv
  obtain ⟨s,hs,lo⟩ := generator_lower
  refine ⟨12*s,b,by omega,hb,N+(16+2*s+2*tag.length)*s,fun n hn => ?_⟩
  obtain ⟨hm,hk⟩ := budget (n := n) (d := tag.length) hs (by omega)
  exact ⟨(h.bound hk).trans (lo _ hm _ (Nat.mul_div_le n s)),generator_le_perfect n,
    (hi n (by omega)).2⟩

theorem generator_states :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ∃ N, ∀ n ≥ N,
      Beaver.S (n/a) ≤ generatorOrder n ∧ generatorOrder n ≤ perfectOrder n ∧
      perfectOrder n ≤ maxOrder n ∧ maxOrder n ≤ Beaver.S (b*n) := by
  obtain ⟨K,hK,states⟩ := Beaver.state_to_U
  obtain ⟨b,hb,hi⟩ := Beaver.upper Invariance.padded_universal Beaver.driver_U
  obtain ⟨s,hs,lo⟩ := generator_lower
  let a := s*K
  have pos : 0 < a := Nat.mul_pos hs hK
  refine ⟨a,b,pos,hb,2+16*a,fun n hn =>
    ⟨?_,generator_le_perfect n,perfect_le_max n,hi n (by omega)⟩⟩
  let m := n / a
  have hm : 16 ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have le : m ≤ K*m := Nat.le_mul_of_pos_left _ hK
  apply (states m (by omega)).trans
  apply (busy_mono _ (Nat.mul_le_mul_left (K*m) (Nat.log_mono_right le))).trans
  apply lo _ (hm.trans le)
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_le n a

/-- A fixed linear change of budget converts the generator bound to a
majorant for all finite group orders. -/
theorem generator_majorant :
    ∃ C : ℕ, ∀ n, maxOrder n ≤ generatorOrder (C * (n + 16)) := by
  obtain ⟨s,_,lo⟩ := generator_lower
  obtain ⟨d,hi⟩ := Invariance.upper Invariance.padded_universal
  let b := d + 12
  refine ⟨s*b,fun n => ?_⟩
  let m := n+16
  have hm : 16 ≤ m := by omega
  have le : m ≤ b*m := Nat.le_mul_of_pos_left _ (by dsimp [b]; omega)
  apply (maxOrder_mono (Nat.le_add_right n 16)).trans
  apply (hi m (by omega)).trans
  rw [Nat.mul_assoc s b]
  apply le_trans _ (lo (b*m) (hm.trans le) _ le_rfl)
  apply busy_mono
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.log_mono_right le))
  have hd : d ≤ d*m*Nat.log 2 m :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans
      (Nat.le_mul_of_pos_right _ (Nat.log_pos (by decide) (by omega)))
  rw [show b = d+12 from rfl,add_mul,add_mul]
  exact Nat.add_le_add_right hd _

theorem generator_one_query :
    ∃ budget : Nat.Partrec.Code → ℕ, Computable budget ∧
      ∀ f : ℕ → ℕ, (∀ n, generatorOrder n ≤ f n) → ∀ c : Nat.Partrec.Code,
        (c.eval 0).Dom ↔ (Nat.Partrec.Code.evaln (f (budget c)) c 0).isSome := by
  obtain ⟨budget,cb,h⟩ := one_query
  obtain ⟨C,hC⟩ := generator_majorant
  have enlarge : Computable (fun n : ℕ => C * (n + 16)) :=
    (Primrec.nat_mul.comp (Primrec.const C)
      (Primrec.nat_add.comp .id (Primrec.const 16))).to_comp
  exact ⟨_,enlarge.comp cb,fun f hf =>
    h (fun n => f (C*(n+16))) (fun n => (hC n).trans (hf _))⟩

end Growth

section Degree

open Search Search.Raw Primrec

private def powerWord (i d : ℕ) := red (List.replicate d (i,true))

private theorem powerWord_pr : Primrec₂ powerWord := by
  have h : Primrec (fun x : ℕ × ℕ => (List.range x.2).map (fun _ => (x.1,true))) :=
    list_map (list_range.comp snd) (((fst.comp fst).pair (const true)).to₂)
  apply red_pr.comp
  simpa [List.map_const'] using h

private theorem powerWord_eq {r : ℕ} (a : Fin r) (d : ℕ) :
    powerWord a.val d = emb (FreeGroup.of a ^ d) := by
  rw [powerWord,red,emb,map_pow,FreeGroup.map.of,← FreeGroup.toWord_mk]
  apply congrArg FreeGroup.toWord
  induction d with
  | zero => rw [pow_zero]; rfl
  | succ d ih =>
    rw [List.replicate_succ,pow_succ',← ih]
    rfl

private def Returns (v : Search.Raw.Data) (m s : ℕ) :=
  ∀ i ∈ List.range v.2.1, ∃ d ∈ List.range m, powerWord i (d+1) ∈ Search.Raw.facts v s

private theorem returns_pr : PrimrecRel (fun z : Search.Raw.Data × ℕ => Returns z.1 z.2) := by
  apply forall_pr (list_range.comp (fst.comp (snd.comp (fst.comp fst))))
  apply exists_pr (list_range.comp (snd.comp (fst.comp fst)))
  exact mem_pr.comp (powerWord_pr.comp (snd.comp fst) (succ.comp snd))
    (facts_pr.comp (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))

private theorem derives_power {n : ℕ} (p : SyntaxAt n) (a : Fin p.1.val) (d : ℕ) :
    Order.Derives (relators p : Set (F p.1.val)) (FreeGroup.of a ^ d) ↔
      generator p a ^ d = 1 := by
  let S := Set.range fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))
  have eq : S = (relators p : Set (F p.1.val)) := by simp [S,relators]
  rw [← eq,Order.derives_iff,map_pow]
  rfl

private theorem returns_iff {n : ℕ} (p : SyntaxAt n) (m : ℕ) [Finite (groupOf p)] :
    (∃ s, Returns (view p) m s) ↔ ∀ a, orderOf (generator p a) ≤ m := by
  constructor
  · rintro ⟨s,h⟩ a
    obtain ⟨d,hd,hf⟩ := h a.val (List.mem_range.mpr a.isLt)
    rw [powerWord_eq,(facts_model p s).mem] at hf
    exact (orderOf_le_of_pow_eq_one (Nat.succ_pos d)
      ((derives_power p a _).mp (Search.sound _ hf))).trans (List.mem_range.mp hd)
  · intro h
    have each (a : Fin p.1.val) : ∃ s, (FreeGroup.of a ^ orderOf (generator p a)) ∈
        Search.facts (relators p) s :=
      Search.complete _ ((derives_power p a _).mpr (pow_orderOf_eq_one _))
    choose t ht using each
    refine ⟨Finset.univ.sup t,fun i hi => ?_⟩
    let a : Fin p.1.val := ⟨i,List.mem_range.mp hi⟩
    have pos := (isOfFinOrder_of_finite (generator p a)).orderOf_pos
    refine ⟨orderOf (generator p a)-1,List.mem_range.mpr (by have := h a; omega),?_⟩
    rw [Nat.sub_add_cancel pos,show i = a.val from rfl,powerWord_eq,(facts_model p _).mem]
    exact Search.facts_mono _ (Finset.le_sup (Finset.mem_univ a)) (ht a)

private def ReturnsBy (z s : ℕ) := Returns (item z) z.unpair.1.unpair.2 s

private def fail (z : ℕ) := flag (∃ t, Eligible z t) - flag (∃ t, ReturnsBy z t)

private theorem fail_relative : Relative halts fail := by
  have hm : Primrec (fun z : ℕ => z.unpair.1.unpair.2) :=
    snd.comp (unpair.comp (fst.comp unpair))
  have hp := returns_pr.comp (Primrec.comp (item_pr.pair hm) (Primrec.fst (β := ℕ))) snd
  change PrimrecRel ReturnsBy at hp
  exact Relative.combine nat_sub.to_comp (Relative.question eligible_pr) (Relative.question hp)

private theorem fail_zero (z : ℕ) :
    fail z = 0 ↔
      ((∃ t, Accept z t) ∧ (∃ u, Perfect (item z) u) → ∃ t, ReturnsBy z t) := by
  classical
  have eq : (∃ t, Eligible z t) ↔ (∃ t, Accept z t) ∧ (∃ u, Perfect (item z) u) := by
    constructor
    · rintro ⟨t,a,b⟩
      exact ⟨⟨_,a⟩,⟨_,b⟩⟩
    · rintro ⟨⟨t,a⟩,⟨u,b⟩⟩
      exact ⟨Nat.pair t u,by simpa [Eligible] using And.intro a b⟩
  rw [← eq]
  by_cases a : ∃ t, Eligible z t <;> by_cases b : ∃ t, ReturnsBy z t <;>
    simp [fail,flag,a,b]

private def failures (a : ℕ) := Relative.total fail a (entries a).length

private theorem failures_zero (n m : ℕ) :
    failures (Nat.pair n m) = 0 ↔ generatorOrder n ≤ m := by
  rw [failures,Relative.total_zero]
  simp only [entries,Nat.unpair_pair,fail_zero,Accept,ReturnsBy]
  have at_index (i : ℕ) (hi : i < (data n).length) :
      item (Nat.pair (Nat.pair n m) i) = (data n)[i] := by
    simp [item,entries,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  constructor
  · intro h
    apply Finset.sup_le
    intro p _
    split
    next hp =>
      obtain ⟨c,perfect,fin⟩ := hp
      have hv : view p ∈ data n := mem_data.mpr ⟨n,le_rfl,p,rfl⟩
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
      have h' := h i hi
      rw [at_index _ hi,e,charge_view,perfect_view] at h'
      obtain ⟨s,hs⟩ := (finite_view p).mpr fin
      apply Finset.sup_le
      exact fun a _ => (returns_iff p m).mp (h' ⟨⟨s,⟨rfl,c⟩,hs⟩,perfect⟩) a
    next => exact Nat.zero_le _
  · intro h i hi
    rw [at_index _ hi]
    obtain ⟨d,_,p,e⟩ := mem_data.mp (List.getElem_mem hi)
    rw [← e,charge_view,perfect_view]
    rintro ⟨⟨s,⟨eq,hp⟩,hs⟩,hc⟩
    change d = n at eq
    subst d
    have fin := (finite_view p).mp ⟨s,hs⟩
    exact (returns_iff p m).mpr fun a => (generator_le p a hp hc fin).trans h

/-- Two existential queries suffice for each presentation and trial order:
does it present a finite perfect group, and do all its generators return
to the identity within the proposed bound? -/
theorem generator_degree :
    TuringEquivalent (fun n => Part.some (generatorOrder n))
      (fun n => Part.some (Search.halts n)) := by
  have hf : Relative halts failures :=
    fail_relative.bounded_sum (list_length.comp entries_pr).to_comp
  obtain ⟨A,hA⟩ := generator_majorant
  have h : Computable (fun n : ℕ => A * (n + 16)) :=
    (Primrec.nat_mul.comp (Primrec.const A)
      (Primrec.nat_add.comp .id (Primrec.const 16))).to_comp
  exact ⟨hf.first_zero failures_zero,TuringReducible.trans (majorant hA) (Relative.oracle.pre h)⟩

end Degree
end ShortGroups.PowerWitness
