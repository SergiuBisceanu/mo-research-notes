import ShortGroups.Coding
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finset.NAry

/-!
For an upper bound on the order it suffices to find a finite cover.
At stage s we have a finite set of proved consequences of the relators.
We look for a set of at most s words on which these consequences certify
closure under each signed generator. The stage of first success bounds
the order, even when some words in the cover represent the same element.
-/

namespace ShortGroups.Search

open Order

section Enumeration

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Start with the signed generators and the identity, then allow products. -/
def words (A : Type) [Fintype A] [DecidableEq A] : ℕ → Finset (FreeGroup A) :=
  Nat.rec (motive := fun _ => Finset (FreeGroup A))
    (insert 1 (Finset.univ.image fun z : A × Bool => signed z.1 z.2))
    (fun _ w => w ∪ Finset.image₂ (· * ·) w w)

theorem words_mono : Monotone (words A) :=
  monotone_nat_of_le_succ (fun t => by rw [words]; exact Finset.subset_union_left)

theorem one_mem (t : ℕ) : 1 ∈ words A t :=
  words_mono (Nat.zero_le t) (by simp [words])

theorem exhaustive (x : FreeGroup A) : ∃ t, x ∈ words A t := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨0,one_mem 0⟩
  | of a =>
    exact ⟨0,Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(a,true),Finset.mem_univ _,rfl⟩)⟩
  | inv_of a _ =>
    exact ⟨0,Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(a,false),Finset.mem_univ _,rfl⟩)⟩
  | mul x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨max s t + 1,?_⟩
    rw [words]
    exact Finset.mem_union.mpr (.inr (Finset.mem_image₂_of_mem
      (words_mono (le_max_left _ _) hs) (words_mono (le_max_right _ _) ht)))

variable (r : Finset (FreeGroup A))

/-- All the listed relators are available at stage zero. The three
closure operations implement the proof constructors of Order.Derives. -/
def facts : ℕ → Finset (FreeGroup A) :=
  Nat.rec (motive := fun _ => Finset (FreeGroup A)) (insert 1 r) fun s f =>
    f ∪ (Finset.image₂ (· * ·) f f ∪ (f.image Inv.inv ∪
      Finset.image₂ (fun g x => g * x * g⁻¹) (words A s) f))

theorem facts_mono : Monotone (facts r) :=
  monotone_nat_of_le_succ (fun s => by rw [facts]; exact Finset.subset_union_left)

theorem sound {s : ℕ} {x : FreeGroup A} (h : x ∈ facts r s) : Derives (↑r) x := by
  induction s generalizing x with
  | zero =>
    change x ∈ insert 1 r at h
    rw [Finset.mem_insert] at h
    rcases h with rfl|h
    · exact .one
    · exact .rel h
  | succ s ih =>
    simp only [facts,Finset.mem_union,Finset.mem_image₂,Finset.mem_image] at h
    rcases h with h | ⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨g,_,a,ha,rfl⟩
    · exact ih h
    · exact .mul (ih ha) (ih hb)
    · exact .inv (ih ha)
    · exact .conj g (ih ha)

theorem complete {x : FreeGroup A} (h : Derives (↑r) x) : ∃ s, x ∈ facts r s := by
  induction h with
  | one => exact ⟨0,Finset.mem_insert_self _ _⟩
  | rel h => exact ⟨0,Finset.mem_insert_of_mem h⟩
  | mul _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    refine ⟨max s t + 1,?_⟩
    rw [facts]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl
      (Finset.mem_image₂_of_mem (facts_mono r (le_max_left _ _) hs)
        (facts_mono r (le_max_right _ _) ht)))))
  | inv _ ha =>
    obtain ⟨s,hs⟩ := ha
    refine ⟨s+1,?_⟩
    rw [facts]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hs))))))
  | conj g _ ha =>
    obtain ⟨s,hs⟩ := exhaustive g
    obtain ⟨t,ht⟩ := ha
    refine ⟨max s t + 1,?_⟩
    rw [facts]
    exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr
      (Finset.mem_union.mpr (.inr (Finset.mem_image₂_of_mem
        (words_mono (le_max_left _ _) hs) (facts_mono r (le_max_right _ _) ht)))))))

def Closed (t s : ℕ) : Prop :=
  (words A t).card ≤ s ∧
  ∀ x ∈ words A t, ∀ (a : A) (b : Bool),
    ∃ y ∈ words A t, x * signed a b * y⁻¹ ∈ facts r s

instance (t s : ℕ) : Decidable (Closed r t s) := by
  unfold Closed
  infer_instance

/-- All quantifiers in this stage are bounded. -/
def test (s : ℕ) := decide (∃ t : Fin (s+1), Closed r t.val s)

theorem closed_bound {t s : ℕ} (h : Closed r t s) :
    Finite (PresentedGroup (↑r : Set (FreeGroup A))) ∧
      Nat.card (PresentedGroup (↑r : Set (FreeGroup A))) ≤ s := by
  let W := ↥(words A t)
  let e := Fintype.equivFin W
  let next (w : W) (a : A) (b : Bool) : W :=
    ⟨(h.2 w.val w.property a b).choose,(h.2 w.val w.property a b).choose_spec.1⟩
  let c : Cover (↑r) (Fintype.card W) := {
    words := fun i => (e.symm i).val
    start := e ⟨1,one_mem t⟩
    first := by rw [e.symm_apply_apply]; exact .one
    next := fun i a b => e (next (e.symm i) a b)
    step := by
      intro i a b
      rw [e.symm_apply_apply]
      exact sound r (h.2 _ (e.symm i).property a b).choose_spec.2
  }
  have le := Nat.card_le_card_of_surjective _ (covered c)
  rw [Nat.card_fin,Fintype.card_coe] at le
  exact ⟨Finite.of_surjective _ (covered c),le.trans h.1⟩

private theorem uniform {I : Type} [Fintype I] (P : I → ℕ → Prop)
    (mono : ∀ i m n, m ≤ n → P i m → P i n) (each : ∀ i, ∃ t, P i t) :
    ∃ t, ∀ i, P i t := by
  choose t ht using each
  exact ⟨Finset.univ.sup t, fun i => mono i _ _
    (Finset.le_sup (Finset.mem_univ i)) (ht i)⟩

theorem finite_test [Finite (PresentedGroup (↑r : Set (FreeGroup A)))] (k : ℕ) :
    ∃ s, k ≤ s ∧ test r s = true := by
  let G := PresentedGroup (↑r : Set (FreeGroup A))
  let π := PresentedGroup.mk (↑r : Set (FreeGroup A))
  letI : Fintype G := Fintype.ofFinite G
  have full : ∃ t, ∀ g : G, ∃ w ∈ words A t, π w = g := by
    apply uniform (fun (g : G) t => ∃ w ∈ words A t, π w = g)
    · rintro g m n le ⟨w,hw,rfl⟩
      exact ⟨w,words_mono le hw,rfl⟩
    · intro g
      obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ g
      obtain ⟨t,ht⟩ := exhaustive w
      exact ⟨t,w,ht,rfl⟩
  obtain ⟨t,all⟩ := full
  let I := ↥(words A t) × A × Bool
  let P (i : I) (s : ℕ) := ∃ y ∈ words A t,
    i.1.val * signed i.2.1 i.2.2 * y⁻¹ ∈ facts r s
  have step : ∃ s, ∀ i, P i s := by
    apply uniform P
    · rintro i m n le ⟨y,hy,h⟩
      exact ⟨y,hy,facts_mono r le h⟩
    · intro i
      let x := i.1.val * signed i.2.1 i.2.2
      obtain ⟨y,hy,h⟩ := all (π x)
      have hd : Derives (↑r) (x * y⁻¹) := by
        apply derives_iff.mpr
        change π (x * y⁻¹) = 1
        rw [map_mul,map_inv,h,mul_inv_cancel]
      obtain ⟨s,hs⟩ := complete r hd
      exact ⟨s,y,hy,hs⟩
  obtain ⟨s,hs⟩ := step
  let b := k + t + (words A t).card + s
  refine ⟨b,by dsimp [b]; omega,?_⟩
  rw [test,decide_eq_true_eq]
  refine ⟨⟨t,by dsimp [b]; omega⟩,by dsimp [b]; omega,?_⟩
  intro x hx a u
  obtain ⟨y,hy,e⟩ := hs (⟨x,hx⟩,a,u)
  exact ⟨y,hy,facts_mono r (Nat.le_add_left _ _) e⟩

theorem test_bound {s : ℕ} (h : test r s = true) :
    Finite (PresentedGroup (↑r : Set (FreeGroup A))) ∧
      Nat.card (PresentedGroup (↑r : Set (FreeGroup A))) ≤ s := by
  rw [test,decide_eq_true_eq] at h
  obtain ⟨t,ht⟩ := h
  exact closed_bound r ht

end Enumeration

section Decode

variable {n : ℕ}

def relators (p : SyntaxAt n) : Finset (FreeGroup (Fin p.1.val)) :=
  Finset.univ.image fun i => FreeGroup.mk (List.ofFn (p.2.2.2 i))

theorem presented (p : SyntaxAt n) :
    PresentedGroup (↑(relators p) : Set (FreeGroup (Fin p.1.val))) = groupOf p := by
  simp [relators,groupOf]

/-- Decode by finite enumeration and run one bounded stage. -/
def scan (xs : List Bool) (s : ℕ) := decide
  (∃ i : Fin (s+1), ∃ p : SyntaxAt i.val, Coding.encode p = xs ∧ test (relators p) s = true)

theorem scan_bound (p : SyntaxAt n) {s : ℕ} (h : scan (Coding.encode p) s = true) :
    Finite (groupOf p) ∧ Nat.card (groupOf p) ≤ s := by
  rw [scan,decide_eq_true_eq] at h
  obtain ⟨i,q,eq,pass⟩ := h
  have he : (⟨i.val,q⟩ : Σ n, SyntaxAt n) = ⟨n,p⟩ := Coding.injective eq
  have hq := test_bound _ pass
  rw [presented] at hq
  cases he
  exact hq

theorem finite_scan (p : SyntaxAt n) [Finite (groupOf p)] :
    ∃ s, scan (Coding.encode p) s = true := by
  haveI : Finite (PresentedGroup (↑(relators p) : Set (FreeGroup (Fin p.1.val)))) := by
    rw [presented]; infer_instance
  obtain ⟨s,le,h⟩ := finite_test (relators p) n
  exact ⟨s,decide_eq_true ⟨⟨n,Nat.lt_succ_of_le le⟩,p,rfl,h⟩⟩

/-- Semantics of unbounded search. Only the finite stage `scan` needs
to be run at each successive natural number. -/
noncomputable def run (xs : List Bool) : Option ℕ := by
  classical
  exact if h : ∃ s, scan xs s = true then some (Nat.find h) else none

theorem stops (xs : List Bool) {s : ℕ} (h : run xs = some s) : scan xs s = true := by
  unfold run at h
  split at h
  next e =>
    obtain rfl := Option.some.inj h
    exact Nat.find_spec e
  · contradiction

theorem order_bound (p : SyntaxAt n) [Finite (groupOf p)] :
    ∃ s, run (Coding.encode p) = some s ∧ Nat.card (groupOf p) ≤ s := by
  have h := finite_scan p
  refine ⟨Nat.find h,?_,(scan_bound p (Nat.find_spec h)).2⟩
  rw [run,dif_pos h]

theorem finite_iff (p : SyntaxAt n) :
    Finite (groupOf p) ↔ ∃ s, run (Coding.encode p) = some s := by
  constructor
  · intro h
    obtain ⟨s,e,_⟩ := order_bound p
    exact ⟨s,e⟩
  · rintro ⟨s,h⟩
    exact (scan_bound p (stops _ h)).1

/-- An interpreter only needs to spend at least the reported number of
steps after recognizing its fixed instruction prefix. -/
theorem simulated {M : Machine} (tag : List Bool)
    (exec : ∀ xs s, run xs = some s → ∃ t, M (tag ++ xs) = some t ∧ s ≤ t)
    (hn : 2 ≤ n) : maxOrder n ≤ busy M (tag.length + 12 * n * Nat.log 2 n) := by
  apply ShortGroups.upper
  intro p hp h
  obtain ⟨s,e,le⟩ := order_bound p
  obtain ⟨t,mt,st⟩ := exec _ _ e
  let xs := tag ++ Coding.encode p
  have hb : xs.length ≤ tag.length + 12 * n * Nat.log 2 n := by
    rw [List.length_append]
    exact Nat.add_le_add_left (Coding.length_bound hn hp) _
  refine ⟨⟨⟨xs.length,Nat.lt_succ_of_le hb⟩,xs.get⟩,t,?_,le.trans st⟩
  change M (List.ofFn xs.get) = some t
  rwa [List.ofFn_get]

theorem upper (hn : 2 ≤ n) : maxOrder n ≤ busy run (12 * n * Nat.log 2 n) := by
  simpa using simulated (M := run) [] (fun _ s h => ⟨s,h,le_rfl⟩) hn

end Decode

end ShortGroups.Search
