import ShortGroups.Ownership

/-!
A tiling of the lower word by intervals, each representing one or two
upper letters. A single substitution or immediate zero intersects at most
two such intervals. Hence checking the reading invariant on words of at
most four blocks suffices, even for arbitrarily long runs.
-/

namespace ShortGroups.Locality

open Transfer

variable {A B : Type} {L : ℕ} {T : Table A} {U : Table B}

inductive Tiles (tile : List A → List B → Prop) : List A → List B → Prop
  | nil : Tiles tile [] []
  | cons {x y u v} : tile x u → Tiles tile y v → Tiles tile (x ++ y) (u ++ v)

variable {tile : List A → List B → Prop} {x y p s z : List A} {u v : List B}

theorem Tiles.append (h : Tiles tile x u) (k : Tiles tile y v) :
    Tiles tile (x ++ y) (u ++ v) := by
  induction h with
  | nil => exact k
  | cons t _ ih => simp only [List.append_assoc]; exact .cons t ih

theorem Tiles.one (h : tile x u) : Tiles tile x u := by
  simpa only [List.append_nil] using Tiles.cons h (.nil (tile := tile))

private theorem split_le {a b c d : List A} (h : a ++ b = c ++ d)
    (le : a.length ≤ c.length) : ∃ t, c = a ++ t ∧ b = t ++ d := by
  rcases List.append_eq_append_iff.mp h with yes | ⟨t,rfl,rfl⟩
  · exact yes
  · rw [List.length_append] at le
    have := List.eq_nil_of_length_eq_zero (show t.length = 0 by omega)
    subst t
    exact ⟨[],by simp,by simp⟩

private theorem next (size : ∀ {a w}, tile a w → 0 < a.length ∧ w.length ≤ 2)
    (h : Tiles tile x u) :
    ∃ a b c d, x = a ++ b ∧ u = c ++ d ∧ Tiles tile a c ∧ Tiles tile b d ∧
      c.length ≤ 2 ∧ (0 < a.length ∨ b = []) := by
  cases h with
  | nil => exact ⟨[],[],[],[],rfl,rfl,.nil,.nil,by simp,.inr rfl⟩
  | cons t rest =>
    exact ⟨_,_,_,_,rfl,rfl,.one t,rest,(size t).2,.inl (size t).1⟩

theorem localize (size : ∀ {a w}, tile a w → 0 < a.length ∧ w.length ≤ 2)
    (h : Tiles tile x u) (hz : 1 ≤ z.length ∧ z.length ≤ 2)
    (eq : x = p ++ z ++ s) :
    ∃ l a b r i j k, p = l ++ a ∧ s = b ++ r ∧ u = i ++ j ++ k ∧
      Tiles tile l i ∧ Tiles tile (a ++ z ++ b) j ∧ Tiles tile r k ∧ j.length ≤ 4 := by
  induction h generalizing p with
  | nil =>
    have := congrArg List.length eq
    simp at this
    omega
  | @cons a b c d t rest ih =>
    by_cases start : a.length ≤ p.length
    · rw [List.append_assoc p] at eq
      obtain ⟨q,rfl,hb⟩ := split_le eq start
      rw [← List.append_assoc] at hb
      obtain ⟨l,w,f,r,i,j,k,rfl,rfl,rfl,hl,hm,hr,hj⟩ := ih hb
      exact ⟨a ++ l,w,f,r,c ++ i,j,k,by simp,rfl,by simp,.cons t hl,hm,hr,hj⟩
    obtain ⟨e,f,g,k,rfl,rfl,he,hf,hg,hne⟩ := next size rest
    have cover : (p ++ z).length ≤ (a ++ e).length := by
      have hh := congrArg List.length eq
      simp only [List.length_append] at hh ⊢
      rcases hne with gt | rfl
      · omega
      · simp only [List.length_nil] at hh
        omega
    rw [← List.append_assoc a] at eq
    obtain ⟨r,hr,hs⟩ := split_le eq.symm cover
    have mid : Tiles tile (p ++ z ++ r) (c ++ g) := hr ▸ (Tiles.cons t he)
    exact ⟨[],p,r,f,[],c ++ g,k,rfl,hs,by simp,.nil,mid,hf,by
      rw [List.length_append]; have := (size t).2; omega⟩

/-- All reading obligations below concern one idle block or a concatenation
representing at most four letters. The relation can include the fixed
window data, the chosen side, and the verifier invariant. -/
structure Reading (T : Table A) (U : Table B) (single : List A → B → Prop)
    (adm : List A → Prop) (tile : List A → List B → Prop) : Prop where
  size : ∀ {a w}, tile a w → 0 < a.length ∧ w.length ≤ 2
  factor : ∀ {a b c}, adm (a ++ b ++ c) → adm b
  seed : ∀ {a b}, single a b → adm a → tile a [b]
  update : ∀ {x y u}, Tiles tile x u → u.length ≤ 4 → T.Step x y →
    ∃ v, (u = v ∨ U.Step u v) ∧ Tiles tile y v
  guard : ∀ {x u}, Tiles tile x u → u.length ≤ 4 → T.Exposed x → U.Exposed u

namespace Reading
variable {single : List A → B → Prop} {adm : List A → Prop}
    (R : Reading T U single adm tile)
include R

theorem idle (h : Blocks single x u) (hx : adm x) : Tiles tile x u := by
  induction h with
  | nil => exact .nil
  | @cons p q b v he _ ih =>
    have l : adm p := R.factor (a := []) (c := q) hx
    have r : adm q := R.factor (a := p) (c := []) (by simpa)
    exact .cons (R.seed he l) (ih r)

theorem step (h : Tiles tile x u) (e : T.Step x y) :
    ∃ v, (u = v ∨ U.Step u v) ∧ Tiles tile y v := by
  obtain ⟨p,z,w,s,eq,rfl,move⟩ := e
  have sz := T.size move
  obtain ⟨l,a,b,r,i,j,k,rfl,rfl,rfl,hl,hm,hr,hj⟩ := localize R.size h ⟨sz.1,sz.2.1⟩ eq
  obtain ⟨v,hv,rep⟩ := R.update hm hj ⟨a,z,w,b,rfl,rfl,move⟩
  refine ⟨i ++ v ++ k, hv.imp (fun h => by rw [h]) (fun h => h.context i k),?_⟩
  simpa only [List.append_assoc] using (hl.append rep).append hr

theorem zero (h : Tiles tile x u) (e : T.Exposed x) : U.Exposed u := by
  obtain ⟨p,z,s,eq,bad⟩ := e
  obtain ⟨l,a,b,r,i,j,k,_,_,rfl,_,hm,_,hj⟩ := localize R.size h (T.zero_size bad) eq
  exact (R.guard hm hj ⟨a,z,b,rfl,bad⟩).context i k

def projection (len : ∀ {x b}, single x b → x.length = L) :
    Projection T U (Blocks.code (single := single) len) adm where
  represents := Tiles tile
  idle := R.idle
  update := R.step
  guard := R.zero

end Reading
end ShortGroups.Locality
