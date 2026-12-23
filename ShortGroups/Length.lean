import ShortGroups.Tietze

/-! Relator length alone bounds the names and the nonempty relators
of a presentation of a finite group. Empty relators are harmless. -/

namespace ShortGroups.Paper

variable {A I G : Type} [Group G] {f : A → G} {r : I → Word A}

theorem Sheet.used [Finite G] (P : Sheet f r) :
    Function.Surjective (fun t : Σ i, Fin (r i).length => ((r t.1).get t.2).1) := by
  classical
  intro a
  by_contra absent
  let g : A → Multiplicative ℤ := fun b => if b = a then Multiplicative.ofAdd 1 else 1
  have ok (i) : value g (r i) = 1 := by
    apply List.prod_eq_one
    intro x h
    obtain ⟨⟨b,t⟩,hb,rfl⟩ := List.mem_map.mp h
    have ne : b ≠ a := by
      obtain ⟨j,hj⟩ := List.get_of_mem hb
      exact fun he => absent ⟨⟨i,j⟩,(congrArg Prod.fst hj).trans he⟩
    cases t <;> simp [g,ne]
  obtain ⟨φ,hφ⟩ := P.lift g ok
  have hs : Function.Surjective (fun x => (Multiplicative.toAdd (φ x)).toNat) := by
    intro n
    exact ⟨(f a)^n,by simp [map_pow,hφ,g,toAdd_pow]⟩
  haveI := Finite.of_surjective _ hs
  exact not_finite ℕ

theorem Sheet.remove_empty (P : Sheet f r) :
    Sheet f (fun i : {i // 0 < (r i).length} => r i.val) where
  valid i := P.valid _
  lift g ok := by
    apply P.lift
    intro i
    by_cases h : 0 < (r i).length
    · exact ok ⟨i,h⟩
    · rw [List.eq_nil_of_length_eq_zero (show (r i).length = 0 by omega)]
      rfl
  unique := P.unique

theorem bounded_syntax [Fintype A] [Fintype I] [Finite G] (P : Sheet f r) {n : ℕ}
    (h : ∑ i, (r i).length ≤ n) :
    ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (G ≃* groupOf p) := by
  have names : Fintype.card A ≤ n := by
    have e := Fintype.card_le_of_surjective _ P.used
    rw [Fintype.card_sigma] at e
    simpa only [Fintype.card_fin] using e.trans (by simpa only [Fintype.card_fin] using h)
  let J := {i // 0 < (r i).length}
  have sum : ∑ i : J, (r i.val).length ≤ n := by
    have hs := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < (r i).length)
      (fun i => (r i).length)
    exact (Nat.le_add_right _ _).trans (hs.le.trans h)
  have count : Fintype.card J ≤ n := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : J => 1) (g := fun j => (r j.val).length) (fun j _ => j.property)
    simpa using hh.trans sum
  obtain ⟨p,hp,⟨e⟩⟩ := toSyntax P.remove_empty (n := n) ⟨names,count,sum⟩
  exact ⟨p,hp,⟨e⟩⟩

theorem raw_bound [Fintype A] [Fintype I] [Finite G] (P : Sheet f r) {n : ℕ}
    (h : ∑ i, (r i).length ≤ n) : Nat.card G ≤ maxOrder n := by
  obtain ⟨p,hp,⟨e⟩⟩ := bounded_syntax P h
  rw [Nat.card_congr e.toEquiv]
  exact order_le _ hp

theorem canonical (r : I → Word A) :
    Sheet (@PresentedGroup.of A (Set.range fun i => FreeGroup.mk (r i))) r where
  valid i := by
    let s := Set.range fun i => FreeGroup.mk (r i)
    unfold value
    rw [← FreeGroup.lift_mk, ← FreeGroup.lift_unique (f := @PresentedGroup.of A s)
      (PresentedGroup.mk s) (fun _ => rfl)]
    exact PresentedGroup.one_of_mem ⟨i,rfl⟩
  lift g ok := by
    have h : ∀ x ∈ Set.range (fun i => FreeGroup.mk (r i)), FreeGroup.lift g x = 1 := by
      rintro _ ⟨i,rfl⟩
      rw [FreeGroup.lift_mk]
      exact ok i
    exact ⟨PresentedGroup.toGroup h,fun _ => PresentedGroup.toGroup.of _⟩
  unique _ _ h := PresentedGroup.ext h

/-- No auxiliary constraint on the number of relators or generators. -/
theorem arbitrary_presentation [Fintype A] [Fintype I] (r : I → Word A) {n : ℕ}
    (h : ∑ i, (r i).length ≤ n)
    [Finite (PresentedGroup (Set.range fun i => FreeGroup.mk (r i)))] :
    Nat.card (PresentedGroup (Set.range fun i => FreeGroup.mk (r i))) ≤ maxOrder n :=
  raw_bound (canonical r) h


theorem trivial_syntax (n : ℕ) :
    ∃ p : SyntaxAt n, cost p ≤ n ∧ Nonempty (Unit ≃* groupOf p) := by
  let f : Fin 0 → Unit := Fin.elim0
  let r : Fin 0 → Word (Fin 0) := Fin.elim0
  have P : Sheet f r :=
    { valid := fun i => i.elim0
      lift := fun _ _ => ⟨1,fun i => i.elim0⟩
      unique := fun φ ψ _ => by
        ext u
        have h : u = 1 := Subsingleton.elim _ _
        exact h.symm ▸ (map_one φ).trans (map_one ψ).symm }
  exact bounded_syntax P (by simp)

theorem positive (n : ℕ) : 0 < maxOrder n := by
  obtain ⟨p,hp,⟨e⟩⟩ := trivial_syntax n
  exact Nat.card_pos.trans_le ((Nat.card_congr e.toEquiv).le.trans (order_le p hp))

theorem attained (n : ℕ) :
    ∃ p : SyntaxAt n, cost p ≤ n ∧ Finite (groupOf p) ∧ Nat.card (groupOf p) = maxOrder n := by
  have pos := positive n
  let p₀ : SyntaxAt n := ⟨0,0,Fin.elim0,fun i => Fin.elim0 i⟩
  let v (p : SyntaxAt n) := if cost p ≤ n then Nat.card (groupOf p) else 0
  obtain ⟨p,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨p₀,Finset.mem_univ _⟩ v
  change maxOrder n = v p at e
  unfold v at e
  split at e
  · next le =>
      cases finite_or_infinite (groupOf p) with
      | inl h => exact ⟨p,le,h,e.symm⟩
      | inr h => rw [Nat.card_eq_zero_of_infinite] at e; omega
  · omega

end ShortGroups.Paper
