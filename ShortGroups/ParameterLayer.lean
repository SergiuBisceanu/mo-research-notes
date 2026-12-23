/- The local simulation and expansion arguments adapt
   TemplateHierarchy.lean and MatrixTests.lean in ShortGroups/Vendor
   (openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
   Here the accepted tasks also depend on a bounded halting test. -/
import ShortGroups.ParameterLevels
import ShortGroups.WordGrowth
import ShortGroups.ColoredLayer

/-!
Letters of the next level are represented by complete blocks. The
machine can approve additional relations, so a word that survives
expansion must have survived at the next level. Before the machine
stops, the converse holds as well.
-/

namespace ShortGroups.Parameter.Compiled

open OAI.SourceBurnside OAI.SourceBurnside.Structured
open TimedTape SourceMachine Addressable LocalSyntax FiniteTable

noncomputable section

variable {M : Clock.Finite} {D : ℕ} (B : Compiled M D) (hD : 2 ≤ D)
  (p : List Bool) (h : ℕ) (hh : B.threshold p ≤ h)

def current := Colored.table ((B.threshold_four p).trans hh) (B.schedule hD p h hh) (10000*(D*h))

private theorem simulate (task : Task) (u : Bool → Fin (task.arity.val+1) → Codec.Raw (D*h))
    (ok : M.stopped p (D*h) = true ∨
      Codec.entry (by have := B.data_pos hD p hh; omega : 0 < D*h)
        (B.schedule hD p (D*h) (B.next_large hD p hh)) (10000*(D*(D*h))) task.zeroTask
        (List.ofFn (u false)) (if task.zeroTask then [] else List.ofFn (u true)) = true) :
    (task.zeroTask = false → (B.current hD p h hh).Reach
      (embedding h D (List.ofFn (u false))) (embedding h D (List.ofFn (u true)))) ∧
    (task.zeroTask = true → ∃ w, (B.current hD p h hh).Reach
      (embedding h D (List.ofFn (u false))) w ∧ (B.current hD p h hh).Exposed w) := by
  let data := templateData (q:=2^h) task u
  have yes : B.accepts hD p hh task data := by
    rcases ok with late | he
    · exact B.all hD p hh late task data
    apply B.ordinary hD p hh
    unfold entry data
    dsimp only
    rw [candidate_template task u (B.fits p h hh).2.2.2.1 _ false,
      candidate_template task u (B.fits p h hh).2.2.2.1 _ true]
    exact he
  obtain ⟨cert,hc⟩ := yes
  have hr := template_certificate (B.program p) (B.fits p h hh) (B.data_pos hD p hh)
    task u cert hc
  have h4 := (B.threshold_four p).trans hh
  constructor
  · intro hz
    have hs := Rigid.Template.replacement task (fun s b => scalars (u s b))
      (fun p => Addressable.bit (cert p)) _ false hz hr
    apply (Colored.reach h4 (B.schedule hD p h hh) _ _ _).mpr
    simpa only [embedding,schedule,List.map_ofFn,Function.comp_def,Bool.not_false] using
      Codec.reach_encode h4 hs
  · intro hz
    obtain ⟨q,a,r,hs,hz⟩ := Rigid.Template.zero task (fun s b => scalars (u s b))
      (fun p => Addressable.bit (cert p)) _ hz hr
    refine ⟨_,?_,q.map Codec.encode,[Codec.encode a],r.map Codec.encode,rfl,Or.inl ?_⟩
    · apply (Colored.reach h4 (B.schedule hD p h hh) _ _ _).mpr
      simpa only [embedding,schedule,List.map_ofFn,Function.comp_def,List.map_append,List.map_cons,List.map_nil] using
        Codec.reach_encode h4 hs
    · exact (Codec.zero_encode h4 _ _ [a]).mpr hz

private def blocks : Transfer.Code (Codec.Raw h) (Codec.Raw (D*h)) (2*2^h+1) where
  enc x u := x = embedding h D u
  empty := rfl
  length := by rintro x u rfl; exact embedding_length h D u
  join := by rintro x y u v rfl rfl; exact (Colored.embed_append u v).symm
  split := by rintro x u v rfl; exact ⟨_,_,Colored.embed_append u v,rfl,rfl⟩

private def upper (kill : Prop) :=
  Colored.table ((B.threshold_four p).trans (B.next_large hD p hh))
    (B.schedule hD p (D*h) (B.next_large hD p hh)) (10000*(D*(D*h))) kill

private theorem simulation (kill : Prop) (s : kill → M.stopped p (D*h) = true) :
    Transfer.Simulation (B.current hD p h hh) (B.upper hD p h hh kill) (blocks h) where
  move := by
    rintro x v w rfl he
    obtain ⟨hn,hk,hlen⟩ := (B.upper hD p h hh kill).size he
    let task : Task := ⟨⟨v.length-1,by omega⟩,false⟩
    have htask : task.arity.val+1 = v.length := by dsimp [task]; omega
    let u : Bool → Fin (task.arity.val+1) → Codec.Raw (D*h) := fun b i =>
      if b then w[i.val]'(by have := i.isLt; omega) else v[i.val]'(by have := i.isLt; omega)
    have hv : List.ofFn (u false) = v := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using htask)
      intro i hi hj
      simp only [List.getElem_ofFn,u,Bool.false_eq_true,ite_false]
    have hw : List.ofFn (u true) = w := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using htask.trans hlen)
      intro i hi hj
      simp only [List.getElem_ofFn,u,ite_true]
    have H := B.simulate hD p h hh task u (Or.inr (by
      change Codec.entry _ _ _ false (List.ofFn (u false)) (List.ofFn (u true)) = true
      rw [hv,hw]
      exact (Codec.entry_replacement _ _ _ _ _).mpr he))
    exact ⟨embedding h D w,by simpa only [hv,hw] using H.1 rfl,rfl⟩
  kill := by
    rintro x v rfl he
    obtain ⟨hn,hk⟩ := (B.upper hD p h hh kill).zero_size he
    let task : Task := ⟨⟨v.length-1,by omega⟩,true⟩
    have htask : task.arity.val+1 = v.length := by dsimp [task]; omega
    let u : Bool → Fin (task.arity.val+1) → Codec.Raw (D*h) := fun _ i =>
      v[i.val]'(by have := i.isLt; omega)
    have hv : List.ofFn (u false) = v := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using htask)
      intro i hi hj
      simp only [List.getElem_ofFn,u]
    have H := B.simulate hD p h hh task u (by
      rcases he with he | ⟨hk,_⟩
      · right
        change Codec.entry _ _ _ true (List.ofFn (u false)) [] = true
        rw [hv]
        exact (Codec.entry_zero _ _ _ _ _).mpr ⟨rfl,he⟩
      exact Or.inl (s hk))
    simpa only [hv] using H.2 rfl

open OddPhases

private def layerWith (kill : Prop) (s : kill → M.stopped p (D*h) = true) :
    Layer (fromTable (B.current hD p h hh)) (fromTable (B.upper hD p h hh kill)) :=
  Colored.layer ((B.threshold_four p).trans hh) (B.schedule hD p h hh)
    (B.fits p h hh).2.2.2.1 (fun _ hw => (B.simulation hD p h hh kill s).read rfl hw)

def layer : Layer (fromTable (B.current hD p h hh))
    (fromTable (B.current hD p (D*h) (B.next_large hD p hh))) :=
  B.layerWith hD p h hh False False.elim

/-- After a halt, every full block is subject to a unary zero rule.
A long word would contain a full block. -/
theorem stop (late : M.stopped p (D*h) = true) :
    WordGrading.Bounded (B.current hD p h hh) := by
  let L := B.layerWith hD p h hh True (fun _ => late)
  refine ⟨L.need 1,?_⟩
  intro w hw
  apply lt_of_not_ge
  intro long
  have pos := L.read_long (n:=1) (w:=w) hw long
  have live : (B.upper hD p h hh True).Survives (L.read w) :=
    L.survives _ hw (le_trans (le_max_left _ _) long)
  cases E : L.read w with
  | nil => simp [E] at pos
  | cons a r =>
    rw [E] at live
    exact live.unexposed ⟨[],[a],r,rfl,Or.inr ⟨trivial,rfl⟩⟩

/-- Before a halt, every completed check is an actual rule of the
next level. Thus the literal expansion of a surviving word survives. -/
theorem expand (early : M.stopped p (2000000 * (D*h)) = false)
    (w : List (Codec.Raw (D*h)))
    (hw : (B.current hD p (D*h) (B.next_large hD p hh)).Survives w) :
    (B.current hD p h hh).Survives (embedding h D w) := by
  let hn := B.next_large hD p hh
  have h4 := (B.threshold_four p).trans hh
  have h4n := (B.threshold_four p).trans hn
  have live := (Colored.survives h4n _ _ w).mp hw
  apply (Colored.survives h4 _ _ _).mpr
  apply (Codec.survives_encode_iff h4 _).mpr
  refine clean_nonzero _ (B.fits p h hh).2.2.2.1 _ ?_ w live
  intro R hc
  have hc' := (physical_clauses_iff _ _ _ _ _ _ R).mp hc
  rw [physical_assemble R] at hc'
  have he := (B.exact_iff hD p hh early R.task (regionData R)).mp ⟨regionCert R,hc'⟩
  unfold entry at he
  dsimp only at he
  rw [candidate_region R (B.fits p h hh).2.2.2.1 _ false,
    candidate_region R (B.fits p h hh).2.2.2.1 _ true] at he
  exact he

end
end ShortGroups.Parameter.Compiled
