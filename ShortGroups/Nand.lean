import ShortGroups.Tableau

/-!
Building one-step Boolean circuits by appending gates to a fixed prefix.
A signal is a function on the admissible inputs. This allows one-hot
encodings, where arbitrary assignments to the input wires need no meaning.
-/

noncomputable section

namespace ShortGroups.Tableau

variable {S X : Type} {N : ℕ}

namespace Circuit

def value (C : Circuit S N) (r : S → Bool) : S ⊕ Fin N → Bool :=
  Sum.elim r (C.gate r)

private def appendWire (wire : (i : Fin N) → S ⊕ Fin i.val) (w : S ⊕ Fin N)
    (i : Fin (N+1)) : S ⊕ Fin i.val :=
  if h : i.val < N then wire ⟨i.val,h⟩ else Sum.map id (Fin.castLE (by omega)) w

def append (C : Circuit S N) (a b : S ⊕ Fin N) : Circuit S (N+1) where
  left := appendWire C.left a
  right := appendWire C.right b
  output s := .inl s

variable (C : Circuit S N) (a b : S ⊕ Fin N) (r : S → Bool)

theorem append_old :
    (fun i : Fin N => (C.append a b).gate r i.castSucc) = C.gate r := by
  apply C.unique
  intro i
  have h (w : S ⊕ Fin i.val) :
      Sum.elim r (fun j : Fin N => (C.append a b).gate r j.castSucc) (extend i w) =
        Sum.elim r ((C.append a b).gate r) (extend i.castSucc w) := by
    cases w <;> rfl
  dsimp only
  rw [h,h,(C.append a b).gate_law r i.castSucc]
  simp only [append,appendWire,Fin.coe_castSucc,i.isLt,dif_pos]

theorem append_last :
    (C.append a b).gate r (Fin.last N) = !(C.value r a && C.value r b) := by
  have h (w : S ⊕ Fin N) :
      Sum.elim r ((C.append a b).gate r) (extend (Fin.last N) w) = C.value r w := by
    cases w with
    | inl => rfl
    | inr i => exact congrFun (C.append_old a b r) i
  rw [(C.append a b).gate_law r (Fin.last N)]
  have l : (C.append a b).left (Fin.last N) = a := by
    unfold append appendWire
    simp only [Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true]
    cases a <;> rfl
  have u : (C.append a b).right (Fin.last N) = b := by
    unfold append appendWire
    simp only [Fin.val_last,lt_self_iff_false,dif_neg,not_false_eq_true]
    cases b <;> rfl
  rw [l,u,h,h]

end Circuit

def Has (input : X → S → Bool) (C : Circuit S N) (f : X → Bool) : Prop :=
  ∃ w, ∀ x, C.value (input x) w = f x

def Cost (input : X → S → Bool) (k : ℕ) (f : X → Bool) : Prop :=
  ∀ ⦃N : ℕ⦄ (C : Circuit S N), ∃ (M : ℕ) (D : Circuit S M),
    M ≤ N+k ∧ (∀ g, Has input C g → Has input D g) ∧ Has input D f

namespace Cost

variable {input : X → S → Bool} {k l : ℕ} {f g : X → Bool}

private theorem add_gate {C : Circuit S N} (hf : Has input C f) (hg : Has input C g) :
    ∃ D : Circuit S (N+1), (∀ u, Has input C u → Has input D u) ∧
      Has input D (fun x => !(f x && g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨C.append a b,?_,.inr (Fin.last N),?_⟩
  · rintro u ⟨w,hw⟩
    refine ⟨Sum.map id Fin.castSucc w,fun x => ?_⟩
    rw [← hw x]
    cases w with
    | inl => rfl
    | inr i => exact congrFun (C.append_old a b (input x)) i
  · intro x
    exact (C.append_last a b (input x)).trans (by rw [ha,hb])

theorem weaken (h : Cost input k f) (le : k ≤ l) : Cost input l f := by
  intro N C
  obtain ⟨M,D,hm,hd⟩ := h C
  exact ⟨M,D,by omega,hd⟩

theorem source (input : X → S → Bool) (i : S) : Cost input 0 (fun x => input x i) :=
  fun {_} C => ⟨_,C,le_rfl,fun _ h => h,.inl i,fun _ => rfl⟩

theorem nand (hf : Cost input k f) (hg : Cost input l g) :
    Cost input (k+l+1) (fun x => !(f x && g x)) := by
  intro N C
  obtain ⟨A,D,ha,hd,hf'⟩ := hf C
  obtain ⟨B,E,hb,he,hg'⟩ := hg D
  obtain ⟨F,hF,v⟩ := add_gate (he _ hf') hg'
  exact ⟨_,F,by omega,fun u h => hF u (he u (hd u h)),v⟩

theorem negate (hf : Cost input k f) : Cost input (k+1) (fun x => !f x) := by
  intro N C
  obtain ⟨A,D,ha,hd,hf'⟩ := hf C
  obtain ⟨F,hF,v⟩ := add_gate hf' hf'
  exact ⟨_,F,by omega,fun u h => hF u (hd u h),by simpa using v⟩

theorem both (hf : Cost input k f) (hg : Cost input l g) :
    Cost input (k+l+2) (fun x => f x && g x) := by
  simpa using (hf.nand hg).negate

theorem either (hf : Cost input k f) (hg : Cost input l g) :
    Cost input (k+l+3) (fun x => f x || g x) := by
  simpa using (hf.negate.nand hg.negate).weaken (l := k+l+3) (by omega)

theorem constant (input : X → S → Bool) (i : S) (b : Bool) :
    Cost input 3 (fun _ => b) := by
  have h : Cost input 2 (fun _ => true) := by
    have e : (fun x => !(input x i && !input x i)) = fun _ => true := by
      funext x; cases input x i <;> rfl
    rw [← e]
    exact (source input i).nand (source input i).negate
  cases b
  · exact h.negate
  · exact h.weaken (by decide)

theorem any {A : Type} (i : S) (s : Finset A) (p : A → X → Bool)
    (hp : ∀ a, Cost input k (p a)) :
    Cost input ((k+3)*s.card+3) (fun x => decide (∃ a ∈ s, p a x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant input i false
  | @insert a s ha ih =>
    have e : (fun x => decide (∃ b ∈ insert a s, p b x = true)) =
        fun x => p a x || decide (∃ b ∈ s, p b x = true) := by
      funext x
      simp
    rw [e,Finset.card_insert_of_notMem ha,Nat.mul_succ]
    exact ((hp a).either ih).weaken (by omega)

private theorem outputs (output : X → S → Bool) (h : ∀ i, Cost input k (fun x => output x i))
    (s : Finset S) : ∃ (N : ℕ) (C : Circuit S N), N ≤ k * s.card ∧
      ∀ i ∈ s, Has input C (fun x => output x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,Sum.inl⟩,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨N,C,hn,hc⟩ := ih
    obtain ⟨M,D,hm,hd,hv⟩ := h a C
    refine ⟨M,D,by rw [Finset.card_insert_of_notMem ha,Nat.mul_succ]; omega,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact hv
    · exact hd _ (hc _ hs)

/-- A bound for each output gives a one-step circuit of linear total size. -/
theorem circuit [Fintype S] (output : X → S → Bool)
    (h : ∀ i, Cost input k (fun x => output x i)) :
    ∃ (N : ℕ) (C : Circuit S N), N ≤ k * Fintype.card S ∧ ∀ x, C.step (input x) = output x := by
  obtain ⟨N,C,hn,hc⟩ := outputs output h Finset.univ
  choose wire hw using fun i => hc i (Finset.mem_univ _)
  let D := { C with output := wire }
  have same (r : S → Bool) : D.gate r = C.gate r := C.unique (D.gate_law r)
  refine ⟨N,D,hn,?_⟩
  intro x
  funext i
  rw [Circuit.step,same]
  exact hw i x

end Cost

end ShortGroups.Tableau
