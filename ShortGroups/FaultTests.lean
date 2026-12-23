import ShortGroups.Ops

/-!
Recognition of raw unary and binary zeros outside the monitor.
A malformed cell is a unary zero. Its neighbouring pair still has its
own test, since recognizing one pair does not test its proper subwords.
-/

namespace ShortGroups.Raw.Standard.Fields
open Label Block Control Verifier Readout Transfer Ownership
noncomputable section

variable {h : ℕ}

def Cut (m : Mutable h) := m.pos.val = 0 ∧ part m ≠ .second

def Fits (m n : Mutable h) :=
  ((n.pos.val = m.pos.val + 1 ∧ (part n = part m ∨ part n = .idle)) ∨
    (m.pos.val + 1 = 2^h + 1 ∧ n.pos.val = 0 ∧ (part n = .second → part m = .first))) ∧
  (Cut n → m.mark ≠ .left) ∧ (¬ Cut n → Inside m.mark n.mark)

def ExtraPair (w z : Window h) (m n : Mutable h) :=
  (Cut n → Far m.mark → Last (w,base m)) ∧
  (¬ Cut n → m.mark ≠ .idle → n.mark ≠ .idle → Join (w,base m) (z,base n))

def Travel (m : Mutable h) := ∃ i l, phase m = .travel i l

def OneOK (w : Window h) (m : Mutable h) :=
  (Cut m → m.mark ≠ .right) ∧
  (m.mark ≠ .idle → Good (w,base m)) ∧
  (tag m = 3 → Travel m ∨ Last (w,base m)) ∧
  (tag m = 0 → 200*h ≤ (base m).pos.val → (base m).bits false = false)

def Alarm (P : Program h) (w : Window h) (m : Mutable h) :=
  tag m = 3 ∧ ((plan P).fault (phase m) (reg m) ∨
    (zero (w,base m) ∧ phase m = .joint none ∧ reg m = blank))

variable (P : Program h) (hh : 16 ≤ h) (M : Machine)

private theorem unpack_label (w : Window h) (m : Mutable h) :
    (alphabet hh).label (put hh (ofMutable w m)) = m := by
  rw [label]
  cases m <;> rfl

private theorem unpack_frozen (w : Window h) (m : Mutable h) :
    frozen hh (ofMutable w m) = (w,base m) := by
  rw [frozen,Parse.freeze,unpack_label,put_ofMutable]
  cases m <;> rfl

private theorem pair_ok (w z : Window h) (m n : Mutable h) :
    Pair hh (ofMutable w m) (ofMutable z n) ↔ Fits m n ∧ ExtraPair w z m n := by
  simp only [Pair,Alphabet.pairOK,Layout.Fits,cut,Layout.cut,mark,Alphabet.layout,
    Alphabet.mark,unpack_label,unpack_frozen]
  rfl

private theorem unary_ok (w : Window h) (m : Mutable h) :
    Unary hh (ofMutable w m) ↔ OneOK w m := by
  have success : ((alphabet hh).unpack (put hh (ofMutable w m)).2).isSome := by
    simp [put_ofMutable,Alphabet.back]
  simp only [Unary,Alphabet.unaryOK,success,true_and,Placed,Layout.cut,mark,Alphabet.layout,
    Alphabet.mark,unpack_label,unpack_frozen,OneOK,Cut]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · cases m with
    | head a s q r =>
      constructor
      · exact fun f _ => f a s q r rfl
      · rintro ok b t q' r' e
        cases e
        exact ok rfl
    | _ => simp [tag]
  · simp only [put_ofMutable,Alphabet.tag]
    cases m with
    | idle i b =>
      cases b <;> simp [tag,base]
      constructor
      · exact fun k => Nat.lt_of_not_ge (fun g => k _ g rfl)
      · rintro k _ g rfl; omega
    | _ => simp [tag]

private theorem raw_one (w : Window h) (m : Mutable h) :
    (design hh P).rules.zero [ofMutable w m] ↔ Alarm P w m ∨ ¬ OneOK w m := by
  rw [← unary_ok hh]
  constructor
  · rintro (⟨u,eq,k⟩|⟨a,eq,k⟩|⟨_,_,eq,_⟩)
    · obtain ⟨z,rfl,hz⟩ := List.map_eq_singleton_iff.mp eq.symm
      rcases k with ⟨d,q,r,he,f⟩|⟨no,_⟩
      · cases z with
        | left | right => cases he
        | head a s t v =>
          obtain ⟨rfl,rfl,rfl⟩ : a = d ∧ t = q ∧ v = r := by
            simpa [Glyph.erase] using he
          cases m <;> simp [ofMutable] at hz
          obtain ⟨rfl,rfl,rfl,rfl⟩ := hz
          exact Or.inl ⟨rfl,Or.inl f⟩
      · exact (no trivial).elim
    · obtain rfl := (List.cons.inj eq).1
      rcases k with ⟨a,s,za,he⟩|bad
      · cases m <;> simp [ofMutable,Glyph.done] at he
        obtain ⟨rfl,rfl,rfl,rfl⟩ := he
        exact Or.inl ⟨rfl,Or.inr ⟨za,rfl,rfl⟩⟩
      · exact Or.inr bad
    · cases eq
  · rintro (⟨head,k⟩|bad)
    · cases m with
      | head a s q r =>
        rcases k with f|⟨za,hq,hr⟩
        · exact Or.inl ⟨[.head (w,a) s q r],rfl,Or.inl ⟨_,_,_,rfl,f⟩⟩
        · change q = _ at hq
          change r = _ at hr
          subst q r
          exact Or.inr (Or.inl ⟨_,rfl,Or.inl ⟨_,s,za,rfl⟩⟩)
      | _ => cases head
    · exact Or.inr (Or.inl ⟨_,rfl,Or.inr bad⟩)

private theorem raw_pair (w z : Window h) (m n : Mutable h) :
    (design hh P).rules.zero [ofMutable w m,ofMutable z n] ↔ ¬ (Fits m n ∧ ExtraPair w z m n) := by
  rw [← pair_ok hh]
  constructor
  · rintro (⟨u,he,k⟩|⟨_,he,_⟩|⟨a,b,he,bad⟩)
    · rcases k with ⟨_,_,_,e,_⟩|⟨no,_⟩
      · have size := congrArg List.length he
        have len := congrArg List.length e
        simp at size len
        omega
      · exact (no trivial).elim
    · cases he
    · obtain ⟨rfl,rfl⟩ : ofMutable w m = a ∧ ofMutable z n = b := by simpa using he
      exact bad
  · exact fun bad => Or.inr (Or.inr ⟨_,_,rfl,bad⟩)

private theorem reflected (l : List (Letter h)) :
    (checked M hh ((design hh P).tests hh) False).zero (l.map (put hh)) ↔
      (design hh P).rules.zero l :=
  ⟨fun h => back_zero hh (faults hh P) h (by rintro ⟨_,_,h,_⟩; exact h),
    emit_zero hh (quiet hh P)⟩

theorem zero_one (x : Block.Cell h) :
    (checked M hh ((design hh P).tests hh) False).zero [x] ↔
      ¬ canonical hh x ∨ Alarm P x.1 ((alphabet hh).label x) ∨
        ¬ OneOK x.1 ((alphabet hh).label x) := by
  by_cases hx : canonical hh x
  · have eq := reflected P hh M [recover hh x]
    rw [List.map_singleton,put_recover hh hx] at eq
    rw [eq,or_iff_right (not_not.mpr hx)]
    exact raw_one P hh _ _
  · exact iff_of_true (by_contra_failure hx) (Or.inl hx)
where
  by_contra_failure (bad : ¬ canonical hh x) :
      (checked M hh ((design hh P).tests hh) False).zero [x] := by
    by_contra no
    exact bad (Parse.canonical no)

theorem zero_pair (x y : Block.Cell h) :
    (checked M hh ((design hh P).tests hh) False).zero [x,y] ↔
      ¬ Fits ((alphabet hh).label x) ((alphabet hh).label y) ∨
        (canonical hh x ∧ canonical hh y ∧
          ¬ ExtraPair x.1 y.1 ((alphabet hh).label x) ((alphabet hh).label y)) := by
  by_cases both : canonical hh x ∧ canonical hh y
  · have eq := reflected P hh M [recover hh x,recover hh y]
    rw [List.map_cons,List.map_singleton,put_recover hh both.1,put_recover hh both.2] at eq
    rw [eq,recover,recover,raw_pair]
    constructor
    · intro k
      by_cases good : Fits ((alphabet hh).label x) ((alphabet hh).label y)
      · exact Or.inr ⟨both.1,both.2,fun e => k ⟨good,e⟩⟩
      · exact Or.inl good
    · rintro (bad | ⟨_,_,bad⟩) e
      · exact bad e.1
      · exact bad e.2
  · constructor
    · intro e
      rcases e with ⟨⟨⟨l,he,_⟩|⟨_,_,_,he⟩⟩|⟨_,he,_⟩|⟨a,b,he,bad⟩,_⟩|⟨_,_,absurd,_⟩
      · have canon (c : Block.Cell h) (m : c ∈ [x,y]) : canonical hh c := by
          rw [he] at m
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
          exact canonical_put hh z
        exact (both ⟨canon _ (by simp),canon _ (by simp)⟩).elim
      · cases he
      · cases he
      · obtain ⟨rfl,rfl⟩ : x = a ∧ y = b := by simpa using he
        exact Or.inl bad
      · exact absurd.elim
    · rintro (bad|⟨l,r,_⟩)
      · exact (alphabet hh).pair _ _ _ bad
      · exact (both ⟨l,r⟩).elim

end
end ShortGroups.Raw.Standard.Fields
