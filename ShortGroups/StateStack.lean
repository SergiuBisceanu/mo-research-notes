import ShortGroups.SymbolStack

/-! The program first unpacks its input on the right stack. It then
makes one transition per bit of the request. The state of a halted
machine is absorbing. -/
namespace ShortGroups.Stop
noncomputable section
open OAI.SourceBurnside.Structured

abbrev Slots := Fin 5
variable (M : Clock.Finite)

def registers (p fuel : List Bool) (qs : List M.Λ) (l r : List M.Γ) : Store Slots :=
  ![p,fuel,stack qs,stack l,stack r]

def config (fuel : List Bool) (s : M.Data) : Store Slots :=
  registers M [] fuel [s.1] s.2.1 s.2.2

def write (i : M.Λ × M.Γ × Bool × Bool) : Program Slots :=
  let (q,a,l,r) := i
  .seq (push 2 q) (bif l then
    .seq (push 4 a) (pop 3 fun x : M.Γ => push 4 x)
    else bif r then push 3 a else push 4 a)

def tick : Program Slots :=
  pop 2 fun q : M.Λ => pop 4 fun a : M.Γ => write M (M.instruction (q,a))

local notation "g" => Fintype.card M.Γ
local notation "qsize" => Fintype.card M.Λ

set_option maxHeartbeats 1500000 in
theorem write_run (i : M.Λ × M.Γ × Bool × Bool) (l r : List M.Γ) (fuel : List Bool) :
    Within (write M i) (registers M [] fuel [] l r.tail)
      (config M fuel (M.move (i,l,r))) (qsize+(3*g+1)) := by
  rcases i with ⟨q,a,b,c⟩
  have h : Within (push 2 q) (registers M [] fuel [] l r.tail)
      (registers M [] fuel [q] l r.tail) qsize :=
    push_run _ _ (l := []) rfl (by funext j; fin_cases j <;> rfl)
  unfold write
  apply h.seq
  cases b
  · cases c
    · exact (push_run (r := registers M [] fuel [q] l r.tail) 4 a (l := r.tail) rfl
        (s := registers M [] fuel [q] l (a::r.tail)) (by funext j; fin_cases j <;> rfl)).mono (by omega)
    · exact (push_run (r := registers M [] fuel [q] l r.tail) 3 a (l := l) rfl
        (s := registers M [] fuel [q] (a::l) r.tail) (by funext j; fin_cases j <;> rfl)).mono (by omega)
  · let mid := registers M [] fuel [q] l (a::r.tail)
    have t : Within (push 4 a) (registers M [] fuel [q] l r.tail) mid g :=
      push_run _ _ (l := r.tail) rfl (by funext j; fin_cases j <;> rfl)
    rw [show 3*g+1 = g+(g+1+g) by omega]
    apply t.seq
    refine pop_run (l := l) 3 (fun x : M.Γ => push 4 x) rfl ?_
    rw [show Function.update mid 3 (stack l.tail) =
      registers M [] fuel [q] l.tail (a::r.tail) by funext j; fin_cases j <;> rfl]
    exact push_run _ _ (l := a::r.tail) rfl (by funext j; fin_cases j <;> rfl)

def time := qsize+1+(g+1+(qsize+(3*g+1)))

theorem tick_run (s : M.Data) (fuel : List Bool) :
    Within (tick M) (config M fuel s) (config M fuel (M.jump s)) (time M) := by
  rcases s with ⟨q,l,r⟩
  refine pop_run (l := [q]) 2 (fun z : M.Λ => pop 4 fun a : M.Γ => write M (M.instruction (z,a))) rfl ?_
  refine pop_run (l := r) 4 (fun a : M.Γ => write M (M.instruction (q,a))) rfl ?_
  convert write_run M (M.instruction (q,r.headI)) l r fuel using 1
  funext j
  fin_cases j <;> rfl

def simulate : Program Slots := .loop 1 (fun _ => tick M)

theorem simulate_run (s : M.Data) (fuel : List Bool) :
    Within (simulate M) (config M fuel s) (config M [] (M.jump^[fuel.length] s))
      ((time M+1)*fuel.length + 1) := by
  induction fuel using List.reverseRecOn generalizing s with
  | nil => exact ⟨1,by simp,Run.loop_nil _ _ _ rfl⟩
  | append_singleton fuel a ih =>
    obtain ⟨n,hn,ht⟩ := tick_run M s fuel
    obtain ⟨m,hm,hu⟩ := ih (M.jump s)
    simp only [List.length_append,List.length_singleton,Function.iterate_succ_apply,Nat.mul_succ]
    refine ⟨1+(n+m),by omega,Run.loop_cons _ _ _ fuel a _ _ _ _ rfl ?_ hu⟩
    rw [show Function.update (config M (fuel++[a]) s) 1 fuel = config M fuel s by
      funext i; fin_cases i <;> rfl]
    exact ht

def read : Program Slots := .loop 0 fun a => push 4 (M.digit a)

theorem read_run (p fuel : List Bool) (r : List M.Γ) :
    Within (read M) (registers M p fuel [] [] r)
      (registers M [] fuel [] [] (p.map M.digit ++ r)) ((g+1)*p.length + 1) := by
  induction p using List.reverseRecOn generalizing r with
  | nil => exact ⟨1,by simp,Run.loop_nil _ _ _ rfl⟩
  | append_singleton p a ih =>
    have H : Within (push 4 (M.digit a)) (registers M p fuel [] [] r)
        (registers M p fuel [] [] (M.digit a :: r)) g :=
      push_run _ _ (l := r) rfl (by funext i; fin_cases i <;> rfl)
    obtain ⟨n,hn,ht⟩ := H
    obtain ⟨m,hm,hu⟩ := ih (M.digit a::r)
    simp only [List.length_append,List.length_singleton,Nat.mul_succ,
      List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    refine ⟨1+(n+m),by omega,Run.loop_cons _ _ _ p a _ _ _ _ rfl ?_ hu⟩
    rw [show Function.update (registers M (p++[a]) fuel [] [] r) 0 p =
        registers M p fuel [] [] r by funext i; fin_cases i <;> rfl]
    exact ht

def init : Program Slots := .seq (push 4 M.b)
    (.seq (push 4 M.a) (push 2 (default : M.Λ)))

theorem init_run (p fuel : List Bool) :
    Within (init M) (registers M [] fuel [] [] (p.map M.digit))
      (config M fuel (default,[],M.input p)) (g+(g+qsize)) := by
  let r := p.map M.digit
  have H (l : List M.Γ) (a : M.Γ) : Within (push 4 a) (registers M [] fuel [] [] l)
      (registers M [] fuel [] [] (a::l)) g :=
    push_run _ _ (l := l) rfl (by funext i; fin_cases i <;> rfl)
  apply (H r M.b).seq
  apply (H _ M.a).seq
  exact push_run _ _ (l := []) rfl (by funext i; fin_cases i <;> rfl)

def result : Program Slots :=
  pop 2 fun q : M.Λ => pop 4 fun a : M.Γ => .push 0 (M.tm q a).isNone

def finish (s : M.Data) := registers M [M.done (M.view s)] [] [] s.2.1 s.2.2.tail

theorem result_run (s : M.Data) :
    Within (result M) (config M [] s) (finish M s) (qsize+1+(g+1+1)) := by
  rcases s with ⟨q,l,r⟩
  refine pop_run (l := [q]) 2
    (fun z : M.Λ => pop 4 fun a : M.Γ => .push 0 (M.tm z a).isNone) rfl ?_
  refine pop_run (l := r) 4 (fun a : M.Γ => .push 0 (M.tm q a).isNone) rfl ?_
  refine ⟨1,le_rfl,?_⟩
  convert Run.push (Function.update (Function.update (config M [] (q,l,r)) 2 (stack [q].tail)) 4 (stack r.tail)) 0 (M.tm q r.headI).isNone using 1
  funext i
  fin_cases i <;> rfl

def monitor : Program Slots := .seq (read M) (.seq (init M) (.seq (simulate M) (result M)))
def cost := 2*time M + 10

theorem monitor_run (p fuel : List Bool) :
    ∃ n s, n ≤ cost M * (p.length + fuel.length + 1) ∧
      Run (monitor M) (registers M p fuel [] [] []) n s ∧ s 0 = [M.stopped p fuel.length] := by
  let start : M.Data := (default,[],M.input p)
  have h := read_run M p fuel []
  rw [List.append_nil] at h
  have H := h.seq ((init_run M p fuel).seq ((simulate_run M start fuel).seq
    (result_run M (M.jump^[fuel.length] start))))
  obtain ⟨n,hn,hr⟩ := H
  refine ⟨n,_,hn.trans ?_,hr,?_⟩
  · unfold cost time
    ring_nf
    omega
  · change [M.done (M.view (M.jump^[fuel.length] start))] = _
    rw [M.projects]
    rfl

end
end ShortGroups.Stop
