import ShortGroups.Colored
import ShortGroups.OddPhases
import ShortGroups.Vendor.Algebra.HierarchyGrowth

/-! The intervals in a nonzero word give the literal decoder needed
by the odd-period argument. The same decoder bounds lengths when a
higher level has been killed. -/
namespace ShortGroups.Colored
noncomputable section
open OAI.SourceBurnside OAI.SourceBurnside.FiniteTable
open SourceMachine OddPhases Classical

theorem scan {X : Type} (P : X → Prop) (w : List X) :
    (lead (fun x => decide (P x)) w, pieces (fun x => decide (P x)) w) =
    Cuts.parse P w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [lead_cons,pieces_cons,Cuts.parse,←ih]
    by_cases h : P a <;> simp [h]

variable {h D : ℕ} (hh : 4 ≤ h) (S : Schedule (2^h))
    (hd : 10000*(D*h) ≤ 2^h)

def boundary (a : Codec.Raw h) : Bool :=
  decide (Codec.rawCut (lt_of_lt_of_le (by decide : 0 < 4) hh) a)

omit hd in
theorem intervals {d : ℕ} {w : List (Codec.Raw h)} {kill : Prop}
    (hw : (table hh S d kill).Survives w)
    (len : 2*fragmentBound (2^h)+1 ≤ w.length) :
    (lead (boundary hh) w).length ≤ fragmentBound (2^h) ∧
    (suffix (boundary hh) w).length ≤ fragmentBound (2^h) ∧
    ∀ t ∈ tokens (boundary hh) w, Codec.rawToken (by omega) S d t := by
  have raw : Codec.Survives (by omega : 0<h) S d w := by
    intro p z s hr hz
    exact hw _ ((reach hh S d _ _ kill).mpr hr) ⟨p,z,s,rfl,Or.inl hz⟩
  obtain ⟨p,ts,s,e,hp,hs,hpB,hsB,_,ht⟩ := raw.raw_token_decomposition hh len
  have q : (lead (boundary hh) w,pieces (boundary hh) w) = (p,ts++[s]) :=
    (scan _ w).trans (e.symm ▸ Cuts.parse_language _ p s ts hp hs
      (fun t h => Codec.rawToken_interval hh (ht t h)))
  obtain ⟨hq,hq'⟩ := Prod.mk.inj q
  simpa only [suffix,tokens,hq,hq',List.getLastD_concat,List.dropLast_concat] using
    And.intro hpB (And.intro hsB ht)

def decoded
    (t : List (Codec.Raw h)) : List (Codec.Raw (D*h)) :=
  if ht : Codec.rawToken (by omega : 0<h) S (10000*(D*h)) t then
    (Codec.rawToken_normalize hh hd ht).choose else []

include hd in
theorem decoded_spec {t : List (Codec.Raw h)}
    (ht : Codec.rawToken (by omega : 0<h) S (10000*(D*h)) t) :
    t.length = (2*2^h+1) * (decoded hh S hd t).length ∧
    Codec.Reach (by omega) S (10000*(D*h)) t (embedding h D (decoded hh S hd t)) := by
  rw [decoded,dif_pos ht]
  exact (Codec.rawToken_normalize hh hd ht).choose_spec.2.2

theorem embed_append (u v : List (Codec.Raw (D*h))) :
    embedding h D (u++v) = embedding h D u ++ embedding h D v := by
  simp [embedding,encodeWord,List.flatMap_append]

include hd in
theorem decode_all {ts : List (List (Codec.Raw h))}
    (ht : ∀ t ∈ ts, Codec.rawToken (by omega : 0<h) S (10000*(D*h)) t)
    (kill : Prop) : (table hh S (10000*(D*h)) kill).Reach ts.flatten
      (embedding h D (ts.flatMap (decoded hh S hd))) := by
  induction ts with
  | nil => exact .refl
  | cons t ts ih =>
    rw [List.flatten_cons,List.flatMap_cons,embed_append]
    exact Transfer.Table.path_append ((reach hh S _ _ _ kill).mpr
      (decoded_spec hh S hd (ht t (by simp))).2)
      (ih fun u hu => ht u (List.mem_cons_of_mem _ hu))

def layer
    {kill : Prop} {U : Transfer.Table (Codec.Raw (D*h))}
    (forward : ∀ u, (table hh S (10000*(D*h)) kill).Survives (embedding h D u) →
      U.Survives u) :
    Layer (fromTable (table hh S (10000*(D*h)) kill)) (fromTable U) where
  width := 2*2^h+1
  odd := (width_conditions h).1
  large := (width_conditions h).2
  threshold := 2*fragmentBound (2^h)+1
  bound := fragmentBound (2^h)
  cut := boundary hh
  decode := decoded hh S hd
  ends := fun _ h l => ⟨(intervals (D := D) hh S h l).1,(intervals (D := D) hh S h l).2.1⟩
  size := fun _ h l t ht => (decoded_spec hh S hd ((intervals (D := D) hh S h l).2.2 t ht)).1
  survives := by
    intro w hw hl
    have d := decode_all hh S hd (intervals (D := D) hh S hw hl).2.2 kill
    apply forward
    have a : (table hh S (10000*(D*h)) kill).Survives
        ((lead (boundary hh) w) ++ (tokens (boundary hh) w).flatten ++ suffix (boundary hh) w) := by
      rw [decomposition]
      exact hw
    exact (a.factor _ _).follow d

end
end ShortGroups.Colored
