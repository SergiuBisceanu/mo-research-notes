import ShortGroups.StateStack
import ShortGroups.ParameterCompiled

/-!
The program uses two independent stores. One evaluates a local rule,
the other runs the input for as many steps as there are bits in the
request. The final bit is their disjunction.
-/
namespace ShortGroups.Parameter
noncomputable section
open OAI.SourceBurnside Structured Structured.Program Structured.Binary
open Structured.Device Structured.Device.Formula

section Send
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def send (a b k : X) (i j : Y) : Program (X ⊕ Y) :=
  .seq (copy (.inl a) (.inr i) (.inl k)) (copy (.inl b) (.inr j) (.inl k))

theorem send_run (a b k : X) (i j : Y) (ha : a ≠ k) (hb : b ≠ k) (hij : i ≠ j)
    (s : Store X) (hs : s k = []) :
    Run (send a b k i j) (Sum.elim s (fun _ => [])) (5*(s a).length+2+(5*(s b).length+2))
      (Sum.elim s (Function.update (Function.update (fun _ => []) i (s a)) j (s b))) := by
  let r : Store (X ⊕ Y) := Sum.elim s (fun _ => [])
  let u := Function.update r (Sum.inr i) (s a)
  have f : Run (copy (.inl a) (.inr i) (.inl k)) r (5*(s a).length+2) u :=
    copy_run _ _ _ (by simp) (by simpa) (by simp) r hs
  have g := copy_run (Sum.inl b) (Sum.inr j) (Sum.inl k) (by simp) (by simpa)
    (by simp) u (by simp [-Sum.update_elim_inr, -Sum.elim_update_right, u,r,hs])
  have e : u (.inr j) = [] := by simp [-Sum.update_elim_inr, -Sum.elim_update_right, u,r,Ne.symm hij]
  have e' : u (.inl b) = s b := by simp [-Sum.update_elim_inr, -Sum.elim_update_right, u,r]
  rw [e,e',List.nil_append] at g
  have H := Run.seq _ _ _ _ _ _ _ f g
  convert H using 1
  funext x
  cases x <;> simp [-Sum.update_elim_inr, -Sum.elim_update_right, u,r]

end Send

abbrev Aux := K ⊕ Stop.Slots

def timed (M : Clock.Finite) : Program Aux :=
  .seq (quote.relabel Sum.inl)
    (.seq (send input request spare 0 1) ((Stop.monitor M).relabel Sum.inr))

def start (x : List Bool) : Store Aux :=
  Function.update (fun _ => []) (.inl src) x.reverse

def timedCost (M : Clock.Finite) (t p r : List Bool) :=
  2000*(t.length+p.length+1)^2 +
    (5*p.length+2+(5*r.length+2) + Stop.cost M * (p.length+r.length+1))

theorem timed_run (M : Clock.Finite) (t p r : List Bool) :
    ∃ n ≤ timedCost M t p r, ∃ s : Store Aux,
      Run (timed M) (start (InitialFormula.enc (arg t p).length ++ arg t p ++ r)) n s ∧
      s (.inl text) = (code t p).reverse ∧ s (.inl request) = r.reverse ∧
      s (.inl spare) = [] ∧ s (.inr 0) = [M.stopped p r.length] := by
  obtain ⟨n,hn,s,hs,ht,hp,hr,hk⟩ := quote_run t p r
  have move := send_run input request spare (0 : Stop.Slots) 1
    (by decide) (by decide) (by decide) s hk
  rw [hp,hr,List.length_reverse] at move
  have a := hs.extend_left (fun _ : Stop.Slots => [])
  have init : Sum.elim (Function.update (fun _ => []) src
      (InitialFormula.enc (arg t p).length ++ arg t p ++ r).reverse) (fun _ : Stop.Slots => []) =
      start (InitialFormula.enc (arg t p).length ++ arg t p ++ r) := by
    funext j
    cases j <;> simp [start,Function.comp_def]
  rw [init] at a
  obtain ⟨m,u,hm,hu,hu'⟩ := Stop.monitor_run M p r.reverse
  rw [List.length_reverse] at hm hu'
  have e : Function.update (Function.update (fun _ => []) (0 : Stop.Slots) p) 1 r.reverse =
      Stop.registers M p r.reverse [] [] [] := by funext i; fin_cases i <;> rfl
  rw [e] at move
  exact ⟨_,Nat.add_le_add hn (Nat.add_le_add_left hm _),_,
    Run.seq _ _ _ _ _ _ _ a (Run.seq _ _ _ _ _ _ _ move (hu.extend_right s)),ht,hr,hk,hu'⟩

variable {f : (Fin 7 → ℕ) → ℕ} {Pre : ℕ → (Fin 7 → ℕ) → Prop} (R : Realizer f Pre)

abbrev Keys := Aux ⊕ RawCompiled.K R
def fromSlot : Keys R := .inl (.inl src)
def codeSlot : RawCompiled.K R := .inl (.inl (.inl 0))
def askSlot : RawCompiled.K R := .inl (.inl (.inl 4))
def out : Keys R := .inr (.inr R.out)
def verdict : Keys R := .inl (.inr 0)

def combine : Program (Keys R) :=
  .pop (verdict R) fun b => if b.getD false then .push (out R) true else .skip

def program (M : Clock.Finite) (D : ℕ) : Program (Keys R) :=
  .seq ((timed M).relabel Sum.inl)
    (.seq (send (.inl text) (.inl request) (.inl spare) (codeSlot R) (askSlot R))
      (.seq ((RawCompiled.program R (SourceMachine.body D).weight D).relabel Sum.inr)
        (combine R)))

theorem transfer (s : Store Aux) (a r : List Bool) (hc : s (.inl text) = a.reverse)
    (hr : s (.inl request) = r.reverse) (hs : s (.inl spare) = []) :
    Run (send (.inl text) (.inl request) (.inl spare) (codeSlot R) (askSlot R))
      (Sum.elim s (fun _ => [])) (5*a.length+2+(5*r.length+2))
      (Sum.elim s (RawCompiled.before R a r)) := by
  have H := send_run _ _ _ (codeSlot R) (askSlot R)
    (show Sum.inl text ≠ (Sum.inl spare : Aux) by decide)
    (show Sum.inl request ≠ (Sum.inl spare : Aux) by decide)
    (by simp [codeSlot,askSlot]) s hs
  rw [hc,hr,List.length_reverse,List.length_reverse] at H
  convert H using 2
  funext j
  rcases j with (((i|i)|i)|i)
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · rfl

theorem combined (s : Store (Keys R)) (b : Bool) (hb : s (verdict R) = [b]) :
    ∃ u, Run (combine R) s 2 u ∧
      Add.bit ((u (out R)).getLast?.getD false) =
        if b then 1 else Add.bit ((s (out R)).getLast?.getD false) := by
  let v := Function.update s (verdict R) []
  cases b
  · refine ⟨v,Run.pop _ _ _ 1 _ ?_,?_⟩
    · simp only [hb]
      exact Run.skip v
    · simp [v, out, verdict]
  · refine ⟨Function.update v (out R) (v (out R) ++ [true]),Run.pop _ _ _ 1 _ ?_,?_⟩
    · simp only [hb]
      exact Run.push v (out R) true
    · simp [Add.bit]

def cost (M : Clock.Finite) (W D c : ℕ) (t : List Bool) :=
  let T := t.length+1
  let F := RawPolynomial.factor W D
  2000*T^2 + 200*T + 10*Stop.cost M +
    (200*F+1000+c*(F+1)^2)*(24*T)^2

theorem cost_bound (M : Clock.Finite) (W D c : ℕ) (t p : List Bool) (h l : ℕ) (z : Bool)
    (data : List Bool) :
    let a := code t p
    let r := RawHeader.request h l z data
    timedCost M t p r +
      (5*a.length+2+(5*r.length+2) +
        ((RawCompiled.setupBound W D h l a data +
          c*(RawNumberPrep.width W D h a data (InitialFormula.bin l)+1)^2)+2))
    ≤ cost M W D c t * (p.length+h+l+data.length+1)^2 := by
  intro a r
  let S := p.length+h+l+data.length+1
  let T := t.length+1
  let F := RawPolynomial.factor W D
  have ha : a.length ≤ 20*(t.length+p.length+1) := code_length _ _
  have hx : t.length+p.length+1 ≤ T*S := by unfold T S; nlinarith
  have hr : r.length ≤ 7*S := by
    have := RawTimeBound.request_length h l data z
    unfold RawTimeBound.size at this
    unfold r S; omega
  have hs : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have hts : S^2 ≤ T*S^2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hc : Stop.cost M * (p.length+r.length+1) ≤ 10*Stop.cost M*S^2 := by
    rw [mul_comm 10, mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold S at *; omega)
  have ht : (t.length+p.length+1)^2 ≤ T^2*S^2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hx _
  have hsz : RawPolynomial.size h l a data+1 ≤ 24*T*S := by
    rw [mul_assoc]
    unfold RawPolynomial.size
    have hst : S ≤ T*S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have := InitialFormula.binSize_le_self l
    unfold S at *; omega
  have hsz2 := Nat.pow_le_pow_left hsz 2
  rw [mul_pow (24*T)] at hsz2
  have hsetup := RawPolynomial.setup_le W D h l a data
  have hbody := RawPolynomial.body_le W D h l c a data
  have hscale := Nat.mul_le_mul_left (200*F+1000+c*(F+1)^2) hsz2
  have htp := Nat.mul_le_mul_left T hs
  have hp : p.length+1 ≤ S := by unfold S; omega
  unfold timedCost cost
  dsimp only
  unfold F T S at *
  linarith only [hsetup,hbody,hscale,hc,ht,htp,hts,hx,hs,hr,ha,hp,Nat.zero_le p.length]

open TimedTape SourceMachine in
theorem compiled (M : Clock.Finite) (D : ℕ) : Nonempty (Compiled M D) := by
  obtain ⟨R,hR⟩ := RawCompiled.generic_trace (SourceMachine.body D) D
    (RawFixedPoint.body_exponents β g D localCircuit.circuit localCircuit.output blankBits
      initialBits acceptBits bitEncoding)
  letI : Fintype (Keys R) := Fintype.ofFinite _
  let e := Fintype.equivFin (Option (Keys R))
  let t := LiteralCompiler.code e (program R M D) (fromSlot R) (out R)
  refine ⟨⟨Keys R,program R M D,fromSlot R,out R,e,
    cost M (SourceMachine.body D).weight D R.coefficient t,?_⟩⟩
  intro t' p h l z data
  let r := RawHeader.request h l z data
  let a := code t p
  let x := InitialFormula.enc (arg t p).length ++ arg t p ++ r
  obtain ⟨n,hn,s,hS,ht,hr,hk,hb⟩ := timed_run M t p r
  have move := transfer R s a r ht hr hk
  have before := hS.extend_left (fun _ : RawCompiled.K R => [])
  have init : Sum.elim (start x) (fun _ : RawCompiled.K R => []) =
      CompactProgram.inputStore (fromSlot R) x := by
    funext j
    cases j <;> simp [CompactProgram.inputStore,start,fromSlot,Function.comp_def]
  rw [init] at before
  obtain ⟨m,y,hm,_,hyv,run⟩ := hR a h l z data
  let u := Function.update (RawCompiled.prepared R
    (RawNumberPrep.width (SourceMachine.body D).weight D h a data (InitialFormula.bin l)) a h l z data)
    (.inr R.out) y
  obtain ⟨v,hv,ans⟩ := combined R (Sum.elim s u) (M.stopped p r.length) hb
  have fin := Run.seq _ _ _ _ _ _ _ before (Run.seq _ _ _ _ _ _ _ move
    (Run.seq _ _ _ _ _ _ _ (run.extend_right s) hv))
  refine ⟨_,v,?_,fin,?_⟩
  · exact (Nat.add_le_add hn (Nat.add_le_add_left (Nat.add_le_add_right hm 2) _)).trans
      (cost_bound M _ D R.coefficient t p h l z data)
  · have eq : Sum.elim s u (out R) = y := by simp [u,out]
    rw [ans,eq,FixedArity.output_bit,hyv,Nat.mod_eq_of_lt]
    · rfl
    · have := sourceBody_boolean D (RawPreparedInputs.semantic a h l z data)
      omega

end
end ShortGroups.Parameter
