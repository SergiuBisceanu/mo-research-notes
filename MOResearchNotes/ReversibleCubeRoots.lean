import MOResearchNotes.PermutationEquation

/-! Exact solutions for two involutions. On a stratum of cycles of length d,
labels distinguish the individually reversed cycles and the exchanged pairs.
An arbitrary phase is allowed on each individually reversed cycle. -/

namespace MOResearchNotes.ReversibleCubeRoots
open Equiv

/-- The reduction is valid in any group, with no finiteness hypothesis. -/
theorem equation_iff {G : Type*} [Group G] (s t x : G) (hs : s*s=1) (ht : t*t=1) :
    x^2*s=t*x ↔ x^3=t*s ∧ s*x=x⁻¹*s := by
  have si : s⁻¹=s := inv_eq_of_mul_eq_one_left hs
  have ti : t⁻¹=t := inv_eq_of_mul_eq_one_left ht
  constructor
  · intro h
    have e : x*s=x⁻¹*t*x := by rw [mul_assoc, ← h]; group
    have e' : (x*s)⁻¹=x*s := by rw [e]; simp [mul_inv_rev, ti, mul_assoc]
    have rev' : s*x⁻¹=x*s := by simpa [mul_inv_rev,si] using e'
    have rev : s*x=x⁻¹*s := by
      calc s*x = x⁻¹*(x*s)*x := by group
           _ = x⁻¹*s := by rw [←rev']; group
    refine ⟨?_,rev⟩
    calc x^3 = (x^2*(x*s))*s := by simp [mul_assoc,hs]; group
         _ = (x^2*(s*x⁻¹))*s := by rw [rev']
         _ = t*s := by rw [←mul_assoc,h]; group
  · rintro ⟨cube,rev⟩
    have e : t=x^3*s := by rw [cube]; simp [mul_assoc,hs]
    rw [e,mul_assoc,rev]; group

variable (d : ℕ) (F P : Type*)
abbrev Label := F ⊕ (P × Bool)
abbrev Space := Label F P × ZMod d

def flip : Label F P → Label F P
  | .inl a => .inl a
  | .inr (b,j) => .inr (b,!j)

def phase (c : F → ZMod d) : Label F P → ZMod d
  | .inl a => c a
  | .inr _ => 0

def reflection (c : F → ZMod d) : Perm (Space d F P) where
  toFun z := (flip F P z.1,phase d F P c z.1-z.2)
  invFun z := (flip F P z.1,phase d F P c z.1-z.2)
  left_inv := by rintro ⟨a|⟨b,j⟩,v⟩ <;> simp [flip,phase]
  right_inv := by rintro ⟨a|⟨b,j⟩,v⟩ <;> simp [flip,phase]

def shift : Perm (Space d F P) where
  toFun z := (z.1,z.2+1)
  invFun z := (z.1,z.2-1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def next (z : Fin 3 × ZMod d) : Fin 3 × ZMod d :=
  (z.1+1,z.2+if z.1=1 then 1 else 0)

def prev (z : Fin 3 × ZMod d) : Fin 3 × ZMod d :=
  (z.1-1,z.2-if z.1-1=1 then 1 else 0)

def weave : Perm (Fin 3 × ZMod d) where
  toFun := next d
  invFun := prev d
  left_inv := by rintro ⟨i,v⟩; simp [next,prev]
  right_inv := by rintro ⟨i,v⟩; simp [next,prev]

private lemma next_cube (z : Fin 3 × ZMod d) :
    next d (next d (next d z)) = (z.1,z.2+1) := by
  obtain ⟨i,v⟩ := z
  fin_cases i <;> simp +decide [next]

def mirror (c : ZMod d) (z : Fin 3 × ZMod d) : Fin 3 × ZMod d := (-z.1,c-z.2)

private lemma mirror_next (c : ZMod d) (z : Fin 3 × ZMod d) :
    mirror d c (next d z)=prev d (mirror d c z) := by
  obtain ⟨i,v⟩ := z
  fin_cases i <;> simp +decide [mirror,next,prev]
  all_goals ring

private lemma involutions (c : F → ZMod d) :
    reflection d F P c * reflection d F P c = 1 ∧
    (shift d F P * reflection d F P c) * (shift d F P * reflection d F P c) = 1 := by
  constructor <;> ext z <;> obtain ⟨a|⟨b,j⟩,v⟩ := z <;>
    simp [Equiv.Perm.mul_apply,reflection,shift,flip,phase]
  all_goals abel

private lemma linear_on_cycles [NeZero d] (x : Perm (Space d F P)) (hc : x^3=shift d F P)
    (i : Label F P) (j : ZMod d) :
    x (i,j) = ((x (i,0)).1,(x (i,0)).2+j) := by
  have comm : x * shift d F P = shift d F P * x := by rw [←hc]; group
  have step (i : Label F P) (v : ZMod d) :
      x (i,v+1) = ((x (i,v)).1,(x (i,v)).2+1) :=
    congrArg (fun u : Perm (Space d F P) => u (i,v)) comm
  have h (n : ℕ) : x (i,(n : ZMod d)) = ((x (i,0)).1,(x (i,0)).2+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,step,ih]; simp [add_assoc]
  simpa only [ZMod.natCast_zmod_val] using h j.val

/-- On each cycle length divisible by three, the number of cycles
must be divisible by three, and at most one third may be reversed individually. -/
theorem necessary [NeZero d] [Fintype F] [Fintype P]
    (hd : 3 ∣ d) (c : F → ZMod d) (x : Perm (Space d F P))
    (eqn : x^2 * reflection d F P c = (shift d F P * reflection d F P c) * x) :
    ∃ k : ℕ, Fintype.card P = Fintype.card F + 3*k := by
  classical
  obtain ⟨hs,ht⟩ := involutions d F P c
  obtain ⟨hc,hr⟩ := (equation_iff _ _ _ hs ht).1 eqn
  rw [mul_assoc,hs,mul_one] at hc
  let r (i : Label F P) := (x (i,0)).1
  let b (i : Label F P) := (x (i,0)).2
  have lin (i : Label F P) (j : ZMod d) : x (i,j)=(r i,b i+j) := linear_on_cycles d F P x hc i j
  have three (i : Label F P) : r (r (r i))=i ∧ b (r (r i))+b (r i)+b i=1 := by
    have H := congrArg (fun u : Perm (Space d F P) => u (i,0)) hc
    change x (x (x (i,0)))=(i,0+1) at H
    simpa only [lin, Prod.mk.injEq,add_zero,zero_add,add_assoc] using H
  have free (i : Label F P) : r i ≠ i := by
    intro he
    have h := (three i).2
    rw [he,he] at h
    have hh := congrArg (ZMod.castHom hd (ZMod 3)) h
    simp only [map_add,map_one] at hh
    generalize (ZMod.castHom hd (ZMod 3)) (b i) = v at hh
    revert hh; decide +revert
  let R : Perm (Label F P) := ⟨r, fun i => r (r i), fun i => (three i).1,fun i => (three i).1⟩
  have r3 : R^3=1 := Equiv.ext (fun i => (three i).1)
  have nofix : R.supportᶜ = ∅ := by
    ext i
    simp [Equiv.Perm.mem_support,show R i ≠ i from free i]
  have congr := Equiv.Perm.card_compl_support_modEq (p:=3) (n:=1) (σ:=R) (by simpa using r3)
  rw [nofix,Finset.card_empty] at congr
  have rh (i : Label F P) : r (flip F P (r i)) = flip F P i := by
    have e : x * reflection d F P c * x = reflection d F P c := by rw [mul_assoc,hr]; group
    have h := congrArg (fun u : Perm (Space d F P) => (u (i,0)).1) e
    change (x (flip F P (x (i,0)).1,phase d F P c (x (i,0)).1-(x (i,0)).2)).1 = _ at h
    simpa only [lin,add_zero] using h
  have flip_r (a : F) : flip F P (r (.inl a))=r (r (.inl a)) := by
    apply R.injective
    exact (rh (.inl a)).trans (three (.inl a)).1.symm
  have not_fixed (a : F) : flip F P (r (.inl a)) ≠ r (.inl a) := by
    rw [flip_r]; exact free _
  let target (a : F) : P := match h : r (.inl a) with
    | .inr z => z.1
    | .inl y => False.elim (not_fixed a (by rw [h]; rfl))
  have lands (a : F) : ∃ t, r (.inl a) = .inr (target a,t) := by
    dsimp [target]
    split
    next z h => exact ⟨z.2,h⟩
    next z h => exact (not_fixed a (by rw [h]; rfl)).elim
  have inj : Function.Injective target := by
    intro a a' h
    obtain ⟨u,hu⟩ := lands a
    obtain ⟨v,hv⟩ := lands a'
    rw [←h] at hv
    by_cases he : u=v
    · exact Sum.inl.inj (R.injective (hu.trans ((he ▸ hv).symm)))
    · have hnot : (!u)=v := by revert he; cases u <;> cases v <;> decide
      have hh : r (r (.inl a))=r (.inl a') := by rw [←flip_r,hu,hv]; exact congrArg (fun w : Bool => Sum.inr (target a,w)) hnot
      have h' : r (.inl a)=.inl a' := R.injective hh
      exact False.elim (not_fixed a (by rw [h']; rfl))
  have le := Fintype.card_le_of_injective target inj
  change 0 % 3 = Fintype.card (F ⊕ P × Bool) % 3 at congr
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at congr
  exact ⟨(Fintype.card P-Fintype.card F)/3,by omega⟩

variable {F P} {K : Type*}
private abbrev Blocks (d : ℕ) (F K : Type*) :=
  (F × (Fin 3 × ZMod d)) ⊕ ((K × Bool) × (Fin 3 × ZMod d))

/-- Choose one exchanged pair to accompany each fixed label. The remaining
pairs are grouped by threes. The phase shifts align the reflected sheets. -/
private def pack (c : F → ZMod d) (e : P ≃ F ⊕ K × Fin 3) :
    Space d F P ≃ Blocks d F K where
  toFun
    | (.inl a,v) => .inl (a,0,v)
    | (.inr (p,t),v) => match e p with
      | .inl a => if t then .inl (a,2,v+c a) else .inl (a,1,v)
      | .inr (k,i) => .inr ((k,t),if t then -i else i,v)
  invFun
    | .inl (a,i,v) => if i=0 then (.inl a,v) else if i=1 then
        (.inr (e.symm (.inl a),false),v) else (.inr (e.symm (.inl a),true),v-c a)
    | .inr ((k,t),i,v) => (.inr (e.symm (.inr (k,if t then -i else i)),t),v)
  left_inv := by
    rintro ⟨a|⟨p,t⟩,v⟩
    · simp
    · cases h : e p with
      | inl a => cases t <;> simp +decide [h, e.symm_apply_eq.mpr h.symm]
      | inr ki => obtain ⟨k,i⟩ := ki; cases t <;> simp +decide [h, e.symm_apply_eq.mpr h.symm]
  right_inv := by
    rintro (⟨a,i,v⟩|⟨⟨k,t⟩,i,v⟩)
    · fin_cases i <;> simp +decide
    · cases t <;> simp

private def blockStep : Perm (Blocks d F K) :=
  ((Equiv.refl F).prodCongr (weave d)).sumCongr ((Equiv.refl (K × Bool)).prodCongr (weave d))

private def blockReflect (c : F → ZMod d) : Blocks d F K → Blocks d F K
  | .inl (a,z) => .inl (a,mirror d (c a) z)
  | .inr ((k,t),z) => .inr ((k,!t),mirror d 0 z)

private lemma pack_reflection (c : F → ZMod d) (e : P ≃ F ⊕ K × Fin 3) (z : Space d F P) :
    pack d c e (reflection d F P c z) = blockReflect d c (pack d c e z) := by
  obtain ⟨a|⟨p,t⟩,v⟩ := z
  · simp [pack,reflection,blockReflect,mirror,flip,phase]
  · cases h : e p with
    | inl a =>
      cases t <;> simp +decide [pack,reflection,blockReflect,mirror,flip,phase,h]
      all_goals abel
    | inr ki => obtain ⟨k,i⟩ := ki; cases t <;> simp [pack,reflection,blockReflect,mirror,flip,phase,h]

private lemma packed_cube (c : F → ZMod d) (e : P ≃ F ⊕ K × Fin 3) (z : Space d F P) :
    blockStep d (blockStep d (blockStep d (pack d c e z)))=pack d c e (shift d F P z) := by
  obtain ⟨a|⟨p,t⟩,v⟩ := z
  · change Sum.inl (a,next d (next d (next d (0,v)))) = _
    rw [next_cube]; rfl
  · cases h : e p with
    | inl a => cases t <;> simp [pack,shift,blockStep,weave,h,next_cube,add_right_comm]
    | inr ki => obtain ⟨k,i⟩ := ki; cases t <;> simp [pack,shift,blockStep,weave,h,next_cube]

private lemma block_reversal (c : F → ZMod d) (z : Blocks d F K) :
    blockReflect d c (blockStep d z) = (blockStep d)⁻¹ (blockReflect d c z) := by
  rcases z with ⟨a,z⟩|⟨⟨k,t⟩,z⟩
  · exact congrArg (fun v => Sum.inl (a,v)) (mirror_next d (c a) z)
  · exact congrArg (fun v => Sum.inr ((k,!t),v)) (mirror_next d 0 z)

/-- Interlacing the three sheets builds an exact solution from every
admissible pairing, including arbitrary reflection phases. -/
theorem interlace (c : F → ZMod d) (e : P ≃ F ⊕ K × Fin 3) :
    ∃ x : Perm (Space d F P), x^2 * reflection d F P c = (shift d F P * reflection d F P c) * x := by
  let E := pack d c e
  let x := E.trans ((blockStep d).trans E.symm)
  have ex (z : Space d F P) : E (x z)=blockStep d (E z) := E.apply_symm_apply _
  have ei (z : Space d F P) : E (x⁻¹ z)=(blockStep d)⁻¹ (E z) := E.apply_symm_apply _
  obtain ⟨hs,ht⟩ := involutions d F P c
  refine ⟨x,(equation_iff _ _ _ hs ht).2 ⟨?_,?_⟩⟩
  · rw [mul_assoc,hs,mul_one]; apply Equiv.ext; intro z
    apply E.injective
    change E (x (x (x z)))=E (shift d F P z)
    rw [ex,ex,ex]
    exact packed_cube d c e z
  · apply Equiv.ext; intro z
    apply E.injective
    change E (reflection d F P c (x z)) = E (x⁻¹ (reflection d F P c z))
    rw [show ∀ z, E (reflection d F P c z)=blockReflect d c (E z) from pack_reflection d c e,ex,ei]
    change blockReflect d c (blockStep d (E z)) = (blockStep d)⁻¹ (pack d c e (reflection d F P c z))
    rw [pack_reflection]; exact block_reversal d c (E z)

private theorem coprime_case (hd : ¬3 ∣ d) (c : F → ZMod d) :
    ∃ x : Perm (Space d F P), x^2 * reflection d F P c = (shift d F P * reflection d F P c) * x := by
  obtain ⟨q,hq⟩ : ∃ q : ℕ, 3*q=d+1 ∨ 3*q=2*d+1 := by
    by_cases h : d%3=2
    · exact ⟨(d+1)/3,Or.inl (by omega)⟩
    · exact ⟨(2*d+1)/3,Or.inr (by omega)⟩
  have inv : 3*(q : ZMod d)=1 := by
    rcases hq with h|h
    · simpa using congrArg (fun n : ℕ => (n : ZMod d)) h
    · simpa using congrArg (fun n : ℕ => (n : ZMod d)) h
  let x : Perm (Space d F P) := (Equiv.refl _).prodCongr (Equiv.addRight (q : ZMod d))
  refine ⟨x,Equiv.ext ?_⟩
  rintro ⟨i,v⟩
  change (flip F P i,(phase d F P c i-v+q)+q) = (flip F P i,phase d F P c i-(v+q)+1)
  congr 1
  linear_combination inv

/-- Exact solvability on a stratum of d-cycles. F indexes the cycles
preserved by the first involution; P indexes the pairs it exchanges. -/
theorem exact_criterion [NeZero d] [Fintype F] [Fintype P] (c : F → ZMod d) :
    (∃ x : Perm (Space d F P), x^2 * reflection d F P c = (shift d F P * reflection d F P c) * x) ↔
      (3 ∣ d → ∃ k : ℕ, Fintype.card P = Fintype.card F + 3*k) := by
  constructor
  · rintro ⟨x,h⟩ hd
    exact necessary d F P hd c x h
  · intro h
    by_cases hd : 3 ∣ d
    · obtain ⟨k,hk⟩ := h hd
      have card : Fintype.card P = Fintype.card (F ⊕ Fin k × Fin 3) := by
        simpa [Nat.mul_comm] using hk
      exact interlace d c (Fintype.equivOfCardEq card)
    · exact coprime_case d hd c

end MOResearchNotes.ReversibleCubeRoots
