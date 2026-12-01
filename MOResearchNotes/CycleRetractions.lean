import MOResearchNotes.DigitalFixedPoints

/-! Counting retractions onto an indicated four-vertex arc of a cycle.
The remaining t vertices are the intermediate vertices of the returning arc. -/
namespace MOResearchNotes.CycleRetractions
set_option autoImplicit false
abbrev A := Fin 4

def Near (a b : A) : Prop := a.val ≤ b.val+1 ∧ b.val ≤ a.val+1
instance (a b : A) : Decidable (Near a b) := by unfold Near; infer_instance

/-- The vertex word of a path with prescribed ends and t intermediate sites. -/
def word {X : Type} : (t : ℕ) → X → (Fin t → X) → X → Fin (t+2) → X
  | 0, a, _, b => ![a,b]
  | t+1, a, f, b => Fin.cons a (word t (f 0) (Fin.tail f) b)

private theorem word_zero {X : Type} (t : ℕ) (a b : X) (f : Fin t → X) :
    word t a f b 0 = a := by cases t <;> rfl

private theorem word_map {X Y : Type} (h : X → Y) (t : ℕ) (a b : X) (f : Fin t → X) :
    h ∘ word t a f b = word t (h a) (h ∘ f) (h b) := by
  induction t generalizing a with
  | zero => funext i; fin_cases i <;> rfl
  | succ t ih =>
    funext i; refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (f 0) (Fin.tail f)) j

def valid : (t : ℕ) → A → (Fin t → A) → A → Prop
  | 0, a, _, b => Near a b
  | t+1, a, f, b => Near a (f 0) ∧ valid t (f 0) (Fin.tail f) b

theorem valid_iff_edges (t : ℕ) (a b : A) (f : Fin t → A) : valid t a f b ↔
    ∀ i : Fin (t+1), Near (word t a f b i.castSucc) (word t a f b i.succ) := by
  induction t generalizing a with
  | zero => simp [Fin.forall_fin_succ,word,valid]
  | succ t ih =>
    rw [Fin.forall_fin_succ]
    simp only [valid,word,Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc,
      word_zero, ih]

abbrev Sites (t : ℕ) := A ⊕ Fin t

def returning (t : ℕ) : Fin (t+2) → Sites t :=
  word t (.inl 3) Sum.inr (.inl 0)

/-- A digital map onto the indicated arc fixes its four sites. The other
cycle edges join consecutive entries of the returning word. -/
def Retraction (t : ℕ) := {f : Sites t → A // (∀ a, f (.inl a) = a) ∧
  ∀ i : Fin (t+1), Near (f (returning t i.castSucc)) (f (returning t i.succ))}

abbrev Words (t : ℕ) (a b : A) := {f : Fin t → A // valid t a f b}

def restrictEquiv (t : ℕ) : Retraction t ≃ Words t 3 0 where
  toFun f := ⟨f.val ∘ Sum.inr, by
    apply (valid_iff_edges _ _ _ _).mpr
    have eq := word_map f.val t (Sum.inl 3) (Sum.inl 0) Sum.inr
    rw [f.property.1 3,f.property.1 0] at eq
    rw [← eq]; exact f.property.2⟩
  invFun v := ⟨Sum.elim id v.val, fun _ => rfl, by
    have eq := word_map (Sum.elim id v.val) t (Sum.inl 3) (Sum.inl 0) Sum.inr
    intro i
    change Near (((Sum.elim id v.val) ∘ word t _ _ _) i.castSucc)
      (((Sum.elim id v.val) ∘ word t _ _ _) i.succ)
    rw [eq]; exact (valid_iff_edges _ _ _ _).mp v.property i⟩
  left_inv f := by apply Subtype.ext; funext i; cases i with
                   | inl a => exact (f.property.1 a).symm
                   | inr _ => rfl
  right_inv _ := rfl

private abbrev Fiber (t : ℕ) (a z b : A) :=
  {f : Fin t → A // Near a z ∧ valid t z f b}

private def split (t : ℕ) (a b : A) :
    Words (t+1) a b ≃ Σ z : A, Fiber t a z b where
  toFun w := ⟨w.val 0,Fin.tail w.val,w.property⟩
  invFun v := ⟨Fin.cons v.1 v.2.val, by simpa [valid] using v.2.property⟩
  left_inv _ := by apply Subtype.ext; exact Fin.cons_self_tail _
  right_inv v := by rcases v with ⟨z,f,h⟩; simp [Fin.tail_cons]

private theorem fiber_card (t : ℕ) (a z b : A) : Nat.card (Fiber t a z b) =
    if Near a z then Nat.card (Words t z b) else 0 := by
  by_cases h : Near a z
  · rw [if_pos h]; apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun f => and_iff_right h
  · rw [if_neg h]
    letI : IsEmpty (Fiber t a z b) := ⟨fun f => h f.property.1⟩
    exact Nat.card_of_isEmpty

private theorem count_succ (t : ℕ) (a b : A) : Nat.card (Words (t+1) a b) =
    ∑ z, if Near a z then Nat.card (Words t z b) else 0 := by
  rw [Nat.card_congr (split t a b),Nat.card_sigma]
  exact Finset.sum_congr rfl fun z _ => fiber_card _ _ _ _

private theorem count_zero (a b : A) : Nat.card (Words 0 a b) = if Near a b then 1 else 0 := by
  by_cases h : Near a b
  · rw [if_pos h]; letI : Nonempty (Words 0 a b) := ⟨⟨Fin.elim0,h⟩⟩
    exact Nat.card_unique
  · rw [if_neg h]; letI : IsEmpty (Words 0 a b) := ⟨fun f => h f.property⟩
    exact Nat.card_of_isEmpty

def transfer (x : A → ℤ) : A → ℤ :=
  ![x 0+x 1,x 0+x 1+x 2,x 1+x 2+x 3,x 2+x 3]

def column : ℕ → A → ℤ | 0 => ![1,0,0,0] | n+1 => transfer (column n)

theorem words_count (t : ℕ) (a : A) : (Nat.card (Words t a 0) : ℤ) = column (t+1) a := by
  induction t generalizing a with
  | zero => rw [count_zero]; fin_cases a <;> decide
  | succ t ih =>
    rw [count_succ]
    push_cast
    fin_cases a <;> simp [Fin.sum_univ_succ,Near,column,transfer,ih,add_assoc]

theorem retraction_count (t : ℕ) : (Nat.card (Retraction t) : ℤ) = column (t+1) 3 := by
  rw [Nat.card_congr (restrictEquiv t),words_count]

/-- Fourth-order linear recurrence for each starting vertex. -/
theorem recurrence (n : ℕ) (a : A) : column (n+4) a =
    4*column (n+3) a - 3*column (n+2) a - 2*column (n+1) a + column n a := by
  fin_cases a <;> simp [column,transfer] <;> ring

theorem initial : (column 0 3,column 1 3,column 2 3,column 3 3) = (0,0,0,1) ∧
    (column 3 3,column 4 3,column 5 3) = (1,4,13) := by decide


/-- On a degree-zero lift, the loss from the diagonal increases from 0 to n.
Its multiples of n, the fixed vertices, occur precisely at the two ends. -/
theorem fixed_loss {n i : ℕ} (loss : ℕ → ℕ) (hm : Monotone loss) (hn : loss n = n)
    (hi : i ≤ n) : n ∣ loss i ↔ loss i = 0 ∨ loss i = n := by
  constructor
  · intro h
    by_cases hz : loss i = 0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm (hn ▸ hm hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h))
  · rintro (h|h) <;> simp [h]

open Polynomial
/-- Two boundary steps have two choices each; interior steps have three. -/
def choices (t : ℕ) : Fin 2 ⊕ Fin t → ℕ := Sum.elim (fun _ => 2) (fun _ => 3)

theorem step_coefficient (t d : ℕ) :
    Nat.card {f : (i : Fin 2 ⊕ Fin t) → Fin (choices t i) // (∑ i, (f i).val) = d} =
      (((1+X)^2 * (1+X+X^2)^t : ℕ[X]).coeff d) := by
  classical
  have hp : (∏ i : Fin 2 ⊕ Fin t, ∑ j : Fin (choices t i), (X : ℕ[X])^j.val) =
      (1+X)^2*(1+X+X^2)^t := by
    rw [Fintype.prod_sum_type]
    simp [choices,Fin.sum_univ_succ,add_assoc]
  rw [← hp,Fintype.prod_sum]
  simp only [Finset.prod_pow_eq_pow_sum, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_boole]
  congr 1
  ext f
  simp [eq_comm]

end MOResearchNotes.CycleRetractions
