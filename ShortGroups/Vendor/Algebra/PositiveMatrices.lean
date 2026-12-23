/- Adapted for Lean 4.24 from openai/math, lean/OAI/GroupTheory/PeriodicGroups/
   Steinberg/PresentationModel and Steinberg/CoefficientQuotients
   (25d68c071b4859f800ddbe07a3d51f37830104d2). Only the matrix nilpotence
   argument is retained. Apache-2.0, see ../LICENSE. -/
import ShortGroups.Vendor.Algebra.MatrixTests
import ShortGroups.Vendor.Steinberg.PresentationModel

noncomputable section
set_option maxHeartbeats 3200000
namespace OAI

section
universe u v w
namespace SourceBurnside.SourceMachine.MachineHierarchy
noncomputable section
open Classical FiniteTable
open scoped BigOperators
variable {D : ℕ} {hD : 2 ≤ D} (A : MachineHierarchy D hD)
variable {h : ℕ} (hh : A.threshold ≤ h)
abbrev Token := {t : List (Codec.Raw h) // Codec.rawToken (A.height_pos hh) (A.schedule h hh) (10000*(D*h)) t}
instance token_finite : Finite (A.Token hh) := (Codec.finite_rawTokens (hh:=A.height_pos hh) (S:=A.schedule h hh) (d:=10000*(D*h))).to_subtype
instance token_fintype : Fintype (A.Token hh) := Fintype.ofFinite _
def normal (t : A.Token hh) : List (Codec.Raw (D*h)) :=
  Classical.choose (Codec.rawToken_normalize (A.threshold_four.trans hh) (A.fits h hh).2.2.2.1 t.property)
lemma normal_spec (t : A.Token hh) :
    1 ≤ (A.normal hh t).length ∧ (A.normal hh t).length ≤ 10 ∧
      t.val.length=(2*(2^h)+1)*(A.normal hh t).length ∧
      Codec.Reach (A.height_pos hh) (A.schedule h hh) (10000*(D*h)) t.val (embedding h D (A.normal hh t)) :=
  Classical.choose_spec (Codec.rawToken_normalize (A.threshold_four.trans hh) (A.fits h hh).2.2.2.1 t.property)
lemma normal_word (K : Type*) [CommRing K] (t : A.Token hh) :
    (A.table h hh).word (K:=K) (FreeMonoid.ofList t.val)=
      A.embeddingHom K hh ((A.table (D*h) (A.next_large hh)).word (FreeMonoid.ofList (A.normal hh t))) := by
  rw [A.embeddingHom_word]
  exact (A.table h hh).word_reach (Codec.reach_iff_table.mp (A.normal_spec hh t).2.2.2)
def letters (K : Type*) [CommRing K] : Codec.Raw h → A.Algebra K h hh :=
  Codec.letter (A.height_pos hh) (A.schedule h hh) (10000*(D*h))
lemma eval_letters (K : Type*) [CommRing K] (w : List (Codec.Raw h)) :
    DirectCancellation.eval (A.letters hh K) w=(A.table h hh).word (FreeMonoid.ofList w) :=
  Codec.eval_letter w

theorem cut_reduction (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Codec.Raw h → Matrix ι ι K)
    (H : ∀W' : A.Token hh → Matrix ι ι K, ∃N,∀n,N ≤ n →
      MatrixTests.chunkSum (A.normal hh) W' (A.letters (A.next_large hh) K) n=0) :
    ∃N,∀n,N ≤ n → MatrixTests.letterSum W (A.letters hh K) n=0 := by
  let f : Codec.Raw h → Matrix ι ι (A.Algebra K h hh) := fun a=>MatrixTests.tensor (W a) (A.letters hh K a)
  let B := fragmentBound (2^h)
  let ps := (CutReduction.candidates (Codec.Raw h) B).filter (Cuts.NoCut (Codec.rawCut (A.height_pos hh)))
  let ss := (CutReduction.candidates (Codec.Raw h) B).filter (Cuts.Interval (Codec.rawCut (A.height_pos hh)))
  let token : A.Token hh → List (Codec.Raw h) := Subtype.val
  let len : A.Token hh → ℕ := fun t=>(A.normal hh t).length
  let W' : A.Token hh → Matrix ι ι K := fun t=>(t.val.map W).prod
  obtain ⟨N,hN⟩ := H W'
  let E : Matrix ι ι (A.Algebra K (D*h) (A.next_large hh)) →ₐ[K] Matrix ι ι (A.Algebra K h hh) :=
    (A.embeddingHom K hh).mapMatrix
  have ht : ∀t, E (MatrixTests.tensor (W' t) (DirectCancellation.eval (A.letters (A.next_large hh) K) (A.normal hh t))) =
      CutReduction.eval f (token t) := by
    intro t
    change _=(t.val.map (fun a=>MatrixTests.tensor (W a) (A.letters hh K a))).prod
    rw [MatrixTests.eval_tensor,A.eval_letters,A.eval_letters]
    ext i j
    change A.embeddingHom K hh (W' t i j • (A.table (D*h) (A.next_large hh)).word (FreeMonoid.ofList (A.normal hh t)))=_
    rw [map_smul,←A.normal_word]
    rfl
  have hchunk : ∀m,N ≤ m → CutReduction.chunkSum len (fun t=>CutReduction.eval f (token t)) m=0 := by
    intro m hm
    have he := congrArg E (hN m hm)
    rw [map_zero] at he
    change E (CutReduction.chunkSum len (fun t=>MatrixTests.tensor (W' t) (DirectCancellation.eval (A.letters (A.next_large hh) K) (A.normal hh t))) m)=0 at he
    simpa only [CutReduction.chunkSum,CutReduction.eval,map_sum,map_list_prod,List.map_map,Function.comp_def,ht] using he
  have hcover : ∀w,2*B+1 ≤ w.length → CutReduction.eval f w≠0 →
      ∃p∈ps,∃s∈ss,∃gs : List (A.Token hh),w=p++gs.flatMap token++s := by
    intro w hwn hwe
    have hw : Codec.Survives (A.height_pos hh) (A.schedule h hh) (10000*(D*h)) w := by
      apply Codec.surviving_of_eval_ne_zero (K:=K) w
      intro hz
      apply hwe
      change (w.map (fun a=>MatrixTests.tensor (W a) (A.letters hh K a))).prod=0
      rw [MatrixTests.eval_tensor]
      rw [show DirectCancellation.eval (A.letters hh K) w=0 from hz,MatrixTests.tensor_zero]
    obtain ⟨p,ts,s,he,hp,hs,hpB,hsB,htn,htt⟩ := hw.raw_token_decomposition (A.threshold_four.trans hh) (by omega)
    have lift : ∃gs : List (A.Token hh),gs.map token=ts := by
      clear he hw hwn hwe htn
      induction ts with
      | nil => exact ⟨[],rfl⟩
      | cons t ts ih =>
        obtain ⟨gs,rfl⟩ := ih (fun u hu=>htt u (by simp [hu]))
        exact ⟨⟨t,htt t (by simp)⟩::gs,rfl⟩
    obtain ⟨gs,hgs⟩ := lift
    refine ⟨p,Finset.mem_filter.mpr ⟨(CutReduction.mem_candidates _ _).mpr hpB,hp⟩,
      s,Finset.mem_filter.mpr ⟨(CutReduction.mem_candidates _ _).mpr hsB,hs⟩,gs,?_⟩
    rw [←hgs] at he
    simpa only [List.flatMap] using he
  refine ⟨max (2*B+1) (2*B+(2*(2^h)+1)*N),fun n hn=>?_⟩
  exact CutReduction.eventually_letterSum_zero (Codec.rawCut (A.height_pos hh)) token
    Subtype.val_injective (fun t=>Codec.rawToken_interval (A.threshold_four.trans hh) t.property)
    ps ss (fun _ hp=>(Finset.mem_filter.mp hp).2) (fun _ hs=>(Finset.mem_filter.mp hs).2) B
    (fun _ hp=>(CutReduction.mem_candidates _ _).mp (Finset.mem_filter.mp hp).1)
    (fun _ hs=>(CutReduction.mem_candidates _ _).mp (Finset.mem_filter.mp hs).1)
    len (fun t=>(A.normal_spec hh t).1) (2*(2^h)+1) (by omega)
    (fun t=>(A.normal_spec hh t).2.2.1) f (2*B+1) N hcover hchunk n hn
end
end SourceBurnside.SourceMachine.MachineHierarchy
namespace SourceBurnside.SourceMachine.MachineHierarchy
noncomputable section
open Classical FiniteTable
variable {D : ℕ} {hD : 2 ≤ D} (A : MachineHierarchy D hD)
variable {h : ℕ} (hh : A.threshold ≤ h) (K : Type*) [CommRing K]

def LetterVanish (d : ℕ) : Prop :=
  ∀(ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ d →
    ∀W : Codec.Raw h → Matrix ι ι K, ∃N,∀n,N ≤ n → MatrixTests.letterSum W (A.letters hh K) n=0
def ChunkVanish (d b : ℕ) : Prop :=
  ∀(ι Γ : Type) [Fintype ι] [DecidableEq ι] [Fintype Γ], Fintype.card ι ≤ d →
    ∀(label : Γ → List (Codec.Raw h)),(∀c,label c≠[]) → (∀c,(label c).length ≤ b) →
    ∀W : Γ → Matrix ι ι K,∃N,∀n,N ≤ n → MatrixTests.chunkSum label W (A.letters hh K) n=0
lemma cut_step {d : ℕ} (H : A.ChunkVanish (A.next_large hh) K d 10) : A.LetterVanish hh K d := by
  intro ι _ _ hid W
  apply A.cut_reduction hh K W
  intro W'
  exact H ι (A.Token hh) hid (A.normal hh)
    (fun t=>List.ne_nil_of_length_pos (A.normal_spec hh t).1)
    (fun t=>(A.normal_spec hh t).2.1) W'
lemma automaton_step {d b : ℕ} (hb : 0<b)
    (H : A.LetterVanish hh K (b*(Fintype.card (Codec.Raw h))^b*d)) : A.ChunkVanish hh K d b := by
  intro ι Γ _ _ _ hid label hne hl W
  let : DecidableEq (Codec.Raw h) := Classical.decEq _
  let V := Automaton.blockTransition (b:=b) (Automaton.combinedWeight label W)
  have hcard : Fintype.card (Automaton.State (Codec.Raw h) b × ι) ≤ b*(Fintype.card (Codec.Raw h))^b*d := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (Automaton.card_state b) hid
  obtain ⟨N,hN⟩ := H (Automaton.State (Codec.Raw h) b × ι) hcard V
  refine ⟨N,fun n hn=>?_⟩
  ext i j
  rw [←MatrixTests.automaton_block hb label hne hl W (A.letters hh K) n i j]
  change MatrixTests.letterSum V (A.letters hh K) n _ _=0
  rw [hN n hn]
  rfl
lemma direct_step [CharP K 2] {d b : ℕ} (hb : 100*b*(d^2+3)<2^h) : A.ChunkVanish hh K d b := by
  intro ι Γ _ _ _ hid label hne hl W
  refine ⟨2*fragmentBound (2^h)+1,?_⟩
  apply MatrixTests.direct_vanish_finite label hne hl (Codec.fields (A.height_pos hh)) Codec.eligibleFields (A.letters hh K)
  · exact Codec.letter_commute (A.threshold_four.trans hh)
  · exact Codec.letter_square (A.threshold_four.trans hh)
  · exact Codec.long_eligible_interval (A.threshold_four.trans hh)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left hid 2) 3)) hb

theorem all_letter_tests [CharP K 2] (hDbig : 10*(10000+1)*(10+1)<D) (d : ℕ) :
    A.LetterVanish hh K d := by
  let H := D*h
  let size : ℕ → ℕ := fun n=>Fintype.card (Codec.Raw (HierarchyGrowth.height H D n))
  let dim : ℕ → ℕ := HierarchyGrowth.dimension (max 1 d) 10 size
  have hH : 1 ≤ H := Nat.mul_pos (by omega) (A.height_pos hh)
  have hs (n : ℕ) : size n ≤ 2^(10000*HierarchyGrowth.height H D n) := by
    simp [size,Codec.Raw,Fintype.card_fin]
  have hsize (n : ℕ) : 1 ≤ size n := Fintype.card_pos
  have hdim (n : ℕ) : 1 ≤ dim n := by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      change 1 ≤ 10*(size n)^10*dim n
      have hs : 0 < (size n)^10 := Nat.pow_pos (hsize n)
      nlinarith
  have hlarge (n : ℕ) : A.threshold ≤ HierarchyGrowth.height H D n := by
    have hn : 1 ≤ D^n := Nat.one_le_pow n D (by omega)
    have hh' := A.next_large hh
    change A.threshold ≤ H*D^n
    exact hh'.trans (Nat.le_mul_of_pos_right H hn)
  obtain ⟨N,hN⟩ := HierarchyGrowth.stopping_index H D (max 1 d) 10 10000 size hH hDbig hs
  have hlast : A.ChunkVanish (hlarge N) K (dim N) 10 := by
    apply A.direct_step (hlarge N) K
    have hd := hdim N
    change 400*10*(dim N)^2 < 2^HierarchyGrowth.height H D N at hN
    nlinarith [Nat.one_le_iff_ne_zero.mpr (by omega : dim N≠0)]
  have hstep (i : ℕ) (Hup : A.ChunkVanish (hlarge (i+1)) K (dim (i+1)) 10) :
      A.ChunkVanish (hlarge i) K (dim i) 10 := by
    apply A.automaton_step (hlarge i) K (by decide : 0<10)
    apply A.cut_step (hlarge i) K
    simpa only [HierarchyGrowth.height_succ,dim,HierarchyGrowth.dimension,size] using Hup
  have hfirst : A.ChunkVanish (hlarge 0) K (dim 0) 10 := by
    exact Nat.decreasingInduction (motive := fun i _ => A.ChunkVanish (hlarge i) K (dim i) 10) (fun i _ hi' => hstep i hi') hlast (Nat.zero_le N)
  have hlower : A.LetterVanish hh K (max 1 d) := by
    apply A.cut_step hh K
    simpa only [HierarchyGrowth.height,pow_zero,mul_one,dim,HierarchyGrowth.dimension,H] using hfirst
  intro ι _ _ hi W
  exact hlower ι (hi.trans (le_max_right _ _)) W
theorem all_chunk_tests [CharP K 2] (hDbig : 10*(10000+1)*(10+1)<D) (d b : ℕ) (hb : 0<b) :
    A.ChunkVanish hh K d b :=
  A.automaton_step hh K hb (A.all_letter_tests hh K hDbig _)
end
end SourceBurnside.SourceMachine.MachineHierarchy


namespace SourceBurnside.WordAlgebra.Table
noncomputable section
open Classical
variable {α K : Type*} [CommRing K]
local instance polyAlgebra (T : Table α) : _root_.Algebra (_root_.Polynomial K) (_root_.Polynomial (T.Algebra (K:=K))) := _root_.Polynomial.algebra K _

set_option synthInstance.maxHeartbeats 160000
def polynomialCoefficients (T : Table α) :
    T.Algebra (K:=_root_.Polynomial K) →ₐ[_root_.Polynomial K] _root_.Polynomial (T.Algebra (K:=K)) := by
  let g : FreeMonoid α →* _root_.Polynomial (T.Algebra (K:=K)) :=
    _root_.Polynomial.C.toMonoidHom.comp (wordHom T)
  let F := MonoidAlgebra.lift (_root_.Polynomial K) (FreeMonoid α) (_root_.Polynomial (T.Algebra (K:=K))) g
  have H : T.ideal (K:=_root_.Polynomial K) ≤ TwoSidedIdeal.ker F := by
    apply TwoSidedIdeal.span_le.mpr
    rintro v (⟨a,b,hab,rfl⟩|⟨a,ha,rfl⟩)
    · change F (monomial a-monomial b)=0
      simp only [map_sub,F,monomial,MonoidAlgebra.lift_single,one_smul,g,
        MonoidHom.comp_apply,wordHom,MonoidHom.coe_mk,OneHom.coe_mk]
      rw [T.word_rep hab,sub_self]
    · change F (monomial a)=0
      simp only [F,monomial,MonoidAlgebra.lift_single,one_smul,g,
        MonoidHom.comp_apply,wordHom,MonoidHom.coe_mk,OneHom.coe_mk]
      change _root_.Polynomial.C (T.word (K:=K) a)=0
      rw [T.word_zero ha, map_zero]
  have resp : ∀ a b, (T.ideal (K:=_root_.Polynomial K)).ringCon a b → F a = F b := by
    intro a b hab
    apply sub_eq_zero.mp
    exact (map_sub F a b).symm.trans (H (((T.ideal (K:=_root_.Polynomial K)).rel_iff a b).mp hab))
  exact {
    toFun := Quotient.lift F resp
    map_zero' := map_zero F
    map_one' := map_one F
    map_add' := by rintro ⟨a⟩ ⟨b⟩; exact map_add F a b
    map_mul' := by rintro ⟨a⟩ ⟨b⟩; exact map_mul F a b
    commutes' := fun c => F.commutes c }
@[simp] lemma polynomialCoefficients_word (T : Table α) (w : FreeMonoid α) :
    T.polynomialCoefficients (K:=K) (T.word w)=_root_.Polynomial.C (T.word (K:=K) w) := by
  change (MonoidAlgebra.lift (_root_.Polynomial K) (FreeMonoid α) (_root_.Polynomial (T.Algebra (K:=K)))
    (_root_.Polynomial.C.toMonoidHom.comp (wordHom T))) (monomial w)=_
  simp [monomial,MonoidAlgebra.lift_single,wordHom]
end
end SourceBurnside.WordAlgebra.Table

namespace SourceBurnside.MatrixTests
noncomputable section
open Classical
variable {A ι : Type*} [Ring A] [Fintype ι] [DecidableEq ι]

def polynomialMatrix : Polynomial (Matrix ι ι A) →+* Matrix ι ι (Polynomial A) :=
  Polynomial.eval₂RingHom' Polynomial.C.mapMatrix (Matrix.scalar ι Polynomial.X)
    (fun _ => (Matrix.scalar_commute Polynomial.X Polynomial.commute_X _).symm)
@[simp] lemma polynomialMatrix_monomial (n : ℕ) (M : Matrix ι ι A) (i j : ι) :
    polynomialMatrix (Polynomial.monomial n M) i j=Polynomial.monomial n (M i j) := by
  simp only [polynomialMatrix,Polynomial.eval₂RingHom'_apply,Polynomial.eval₂_monomial,
    ←map_pow,RingHom.mapMatrix_apply]
  simp only [Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.map_apply]
  exact Polynomial.C_mul_X_pow_eq_monomial (R:=A) (a:=M i j) (n:=n)
lemma polynomialMatrix_coeff (p : Polynomial (Matrix ι ι A)) (n : ℕ) (i j : ι) :
    (polynomialMatrix p i j).coeff n=p.coeff n i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Matrix.add_apply,Polynomial.coeff_add,hp,hq]
  | monomial m a =>
    rw [polynomialMatrix_monomial]
    simp only [Polynomial.coeff_monomial]
    split_ifs <;> rfl
lemma polynomialMatrix_injective : Function.Injective (polynomialMatrix (A:=A) (ι:=ι)) := by
  intro p q hpq
  ext n i j
  simpa only [←polynomialMatrix_coeff] using congrArg (fun M : Matrix ι ι (Polynomial A)=>(M i j).coeff n) hpq
end
end SourceBurnside.MatrixTests

namespace SourceBurnside.MatrixTests
noncomputable section
open Classical
open scoped BigOperators
variable {Γ R : Type*} [Fintype Γ] [Semiring R]
omit [Fintype Γ] in
lemma eval_monomial_one (f : Γ → R) (v : List Γ) :
    CutReduction.eval (fun c=>Polynomial.monomial 1 (f c)) v=
      Polynomial.monomial v.length (CutReduction.eval f v) := by
  induction v with
  | nil => simp [CutReduction.eval]
  | cons c v ih =>
    change Polynomial.monomial 1 (f c)*CutReduction.eval (fun c=>Polynomial.monomial 1 (f c)) v=_
    rw [ih,Polynomial.monomial_mul_monomial]
    simp [CutReduction.eval,Nat.add_comm]

lemma chunkSum_monomial (len : Γ → ℕ) (f : Γ → R) (n : ℕ) :
    CutReduction.chunkSum len (fun c=>Polynomial.monomial 1 (f c)) n=
      WeightedTests.lengthPolynomial len f n := by
  unfold CutReduction.chunkSum
  rw [Finset.sum_filter,CutReduction.candidates,Finset.sum_image]
  · simp_rw [eval_monomial_one]
    rw [Fintype.sum_sigma]
    simp only [List.length_ofFn,CutReduction.eval,List.map_ofFn,List.sum_ofFn]
    change (∑r : Fin (n+1),∑v : Fin r.val→Γ,
      if WeightedTests.length len v=n then Polynomial.monomial r.val (WeightedTests.product f v) else 0)=_
    exact Fin.sum_univ_eq_sum_range (fun r=>∑v : Fin r→Γ, if WeightedTests.length len v=n then Polynomial.monomial r (WeightedTests.product f v) else 0) (n+1)
  · exact fun _ _ _ _ h=>bounded_list_injective n h
end
end SourceBurnside.MatrixTests

namespace SourceBurnside.MatrixTests
noncomputable section
open Classical
open scoped BigOperators
variable {K A B ι : Type*} [CommRing K] [Ring A] [Ring B] [Algebra K A]
variable [Algebra (Polynomial K) B] [Fintype ι] [DecidableEq ι]
local instance : Algebra (Polynomial K) (Polynomial A) := Polynomial.algebra K A
lemma polynomial_tensor (F : B →ₐ[Polynomial K] Polynomial A)
    (x : B) (a : A) (hx : F x=Polynomial.C a) (W : Matrix ι ι K) :
    F.mapMatrix (tensor (fun i j=>Polynomial.monomial 1 (W i j)) x)=
      polynomialMatrix (Polynomial.monomial 1 (tensor W a)) := by
  apply Matrix.ext
  intro i j
  change F (Polynomial.monomial 1 (W i j) • x)=_
  rw [map_smul,hx,polynomialMatrix_monomial]
  change Polynomial.monomial 1 (W i j) • Polynomial.C a=
    Polynomial.monomial 1 (W i j • a)
  rw [Algebra.smul_def,Polynomial.algebraMap_def]
  change Polynomial.map (algebraMap K A) (Polynomial.monomial 1 (W i j))*Polynomial.C a=_
  rw [Polynomial.map_monomial]
  change Polynomial.monomial 1 ((algebraMap K A) (W i j))*Polynomial.monomial 0 a=_
  rw [Polynomial.monomial_mul_monomial]
  simp only [Nat.add_zero,Algebra.smul_def]
variable {Γ R S : Type*} [Fintype Γ] [Semiring R] [Semiring S]
lemma map_chunkSum (F : R →+* S) (len : Γ → ℕ) (f : Γ → R) (n : ℕ) :
    F (CutReduction.chunkSum len f n)=CutReduction.chunkSum len (fun c=>F (f c)) n := by
  simp only [CutReduction.chunkSum,CutReduction.eval,map_sum,map_list_prod,List.map_map,Function.comp_def]

lemma map_test_polynomial {α : Type*} [Fintype α]
    (F : B →ₐ[Polynomial K] Polynomial A) (f : α → B) (g : α → A)
    (hf : ∀v : List α,F (DirectCancellation.eval f v)=Polynomial.C (DirectCancellation.eval g v))
    (label : Γ → List α) (W : Γ → Matrix ι ι K) (n : ℕ) :
    F.mapMatrix (chunkSum label (fun c i j=>Polynomial.monomial 1 (W c i j)) f n)=
      polynomialMatrix (WeightedTests.lengthPolynomial (fun c=>(label c).length)
        (fun c=>tensor (W c) (DirectCancellation.eval g (label c))) n) := by
  let l : Γ → ℕ := fun c=>(label c).length
  let t : Γ → Matrix ι ι A := fun c=>tensor (W c) (DirectCancellation.eval g (label c))
  let tp : Γ → Matrix ι ι B := fun c=>tensor (fun i j=>Polynomial.monomial 1 (W c i j)) (DirectCancellation.eval f (label c))
  change F.toRingHom.mapMatrix (CutReduction.chunkSum l tp n)=polynomialMatrix (WeightedTests.lengthPolynomial l t n)
  have ht : (fun c=>F.toRingHom.mapMatrix (tp c))=(fun c=>polynomialMatrix (Polynomial.monomial 1 (t c))) := by
    funext c
    exact polynomial_tensor F _ _ (hf (label c)) (W c)
  exact (map_chunkSum F.toRingHom.mapMatrix l tp n).trans
    ((congrArg (fun w=>CutReduction.chunkSum l w n) ht).trans
      ((map_chunkSum polynomialMatrix l (fun c=>Polynomial.monomial 1 (t c)) n).symm.trans
        (congrArg polynomialMatrix (chunkSum_monomial l t n))))
end
end SourceBurnside.MatrixTests

namespace SourceBurnside.SourceMachine.MachineHierarchy
noncomputable section
open Classical FiniteTable
open scoped BigOperators
variable {D : ℕ} {hD : 2 ≤ D} (A : MachineHierarchy D hD)
variable {h : ℕ} (hh : A.threshold ≤ h) (K : Type) [CommRing K] [CharP K 2]
variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ]

theorem word_matrix_sum_nilpotent (hDbig : 10*(10000+1)*(10+1)<D)
    (label : Γ → List (Codec.Raw h)) (hne : ∀c,label c≠[]) (W : Γ → Matrix ι ι K) :
    IsNilpotent (∑c,MatrixTests.tensor (W c) (DirectCancellation.eval (A.letters hh K) (label c))) := by
  let : _root_.Algebra (Polynomial K) (Polynomial (A.Algebra K h hh)) := Polynomial.algebra K _
  let F := (A.table h hh).polynomialCoefficients (K:=K)
  have hF : ∀v : List (Codec.Raw h),F (DirectCancellation.eval (A.letters hh (Polynomial K)) v)=
      Polynomial.C (DirectCancellation.eval (A.letters hh K) v) := by
    intro v
    rw [A.eval_letters,A.eval_letters]
    exact WordAlgebra.Table.polynomialCoefficients_word _ _
  let b : ℕ := 1+∑c,(label c).length
  have hb : 0<b := by dsimp [b];omega
  have hl : ∀c,(label c).length ≤ b := by
    intro c
    have hc := Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset Γ))=>Nat.zero_le ((label i).length)) (Finset.mem_univ c)
    exact hc.trans (by dsimp [b];omega)
  let P : Γ → Matrix ι ι (Polynomial K) := fun c i j=>Polynomial.monomial 1 (W c i j)
  obtain ⟨N,hN⟩ := A.all_chunk_tests hh (Polynomial K) hDbig (Fintype.card ι) b hb
    ι Γ le_rfl label hne hl P
  apply WeightedTests.nilpotent_of_eventually_zero_lengthPolynomial (fun c=>(label c).length)
    (fun c=>List.length_pos_iff.mpr (hne c))
  refine ⟨N,fun n hn=>?_⟩
  apply MatrixTests.polynomialMatrix_injective
  rw [map_zero]
  have he := MatrixTests.map_test_polynomial F (A.letters hh (Polynomial K)) (A.letters hh K) hF label W n
  exact he.symm.trans ((congrArg F.mapMatrix (hN n hn)).trans (map_zero _))
end
end SourceBurnside.SourceMachine.MachineHierarchy

namespace SourceBurnside.SourceMachine.MachineHierarchy
noncomputable section
open Classical FiniteTable
open scoped BigOperators
variable {D : ℕ} {hD : 2 ≤ D} (A : MachineHierarchy D hD)
variable {h : ℕ} (hh : A.threshold ≤ h) (K : Type) [CommRing K]

def positiveSpan : Submodule K (A.Algebra K h hh) :=
  Submodule.span K (Set.range (fun w : {w : List (Codec.Raw h) // w≠[]}=>
    DirectCancellation.eval (A.letters hh K) w.val))
variable [CharP K 2]

theorem positive_matrix_nilpotent (hDbig : 10*(10000+1)*(10+1)<D)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (A.Algebra K h hh))
    (hM : ∀i j,M i j∈A.positiveSpan hh K) : IsNilpotent M := by
  let P := {w : List (Codec.Raw h) // w≠[]}
  have H (i j : ι) : ∃p : P →₀ K,
      p.sum (fun w a=>a • DirectCancellation.eval (A.letters hh K) w.val)=M i j :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hM i j)
  choose p hp using H
  let Γ := Σi : ι,Σj : ι,{w : P // w∈(p i j).support}
  let label : Γ → List (Codec.Raw h) := fun c=>c.2.2.val.val
  let W : Γ → Matrix ι ι K := fun c=>Matrix.single c.1 c.2.1 (p c.1 c.2.1 c.2.2.val)
  have hz (w : P) : (0:K) • DirectCancellation.eval (A.letters hh K) w.val=0 := by
    exact @zero_smul K (A.Algebra K h hh) inferInstance inferInstance inferInstance _
  have he : (∑c : Γ,MatrixTests.tensor (W c) (DirectCancellation.eval (A.letters hh K) (label c)))=M := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.sum_apply,Γ,Fintype.sum_sigma,MatrixTests.tensor,W,label,single_apply]
    simp only [ite_smul,ite_and,hz,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact (Finset.sum_coe_sort (p i j).support
      (fun w : P=>(p i j) w • DirectCancellation.eval (A.letters hh K) w.val)).trans (hp i j)
  rw [←he]
  exact A.word_matrix_sum_nilpotent hh K hDbig label (fun c=>c.2.2.val.property) W
end
end SourceBurnside.SourceMachine.MachineHierarchy

end
end OAI
