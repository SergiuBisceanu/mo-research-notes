import ShortGroups.HigmanGrid
import ShortGroups.Invariance
import ShortGroups.Length

/-!
Enumerate presentations by programs that output signed words in countably
many names. We can then include every finite alphabet without changing
the input format of the recognizing machine.
-/

namespace ShortGroups.Higman
noncomputable section

open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable Denumerable Paper

/-- Finitely many generators and a computably enumerable set of relations. -/
def Recursive (H : Type) [Group H] : Prop :=
  ∃ (n : ℕ) (f : Fin n → H) (r : Set (Word (Fin n))),
    Sheet f (Subtype.val : ↥r → _) ∧ REPred (fun w => w ∈ r)

/-- A program enumerates the words it returns on some natural input. -/
def enumerates (c : Code) (w : Word ℕ) : Prop :=
  ∃ j, encode w ∈ c.eval j

theorem enumerate_image {n : ℕ} (r : Set (Word (Fin n)))
    (hr : REPred (fun w => w ∈ r)) :
    ∃ c : Code, ∀ w, enumerates c w ↔ ∃ v ∈ r, rename Fin.val v = w := by
  have move : Primrec (rename (@Fin.val n)) := by
    open Primrec in
      exact list_map .id ((fin_val.comp (fst.comp snd)).pair (snd.comp snd)).to₂
  have f : Partrec fun v : Word (Fin n) =>
      (Part.assert (v ∈ r) fun _ => Part.some ()).map (fun _ => rename Fin.val v) :=
    Partrec.map hr (move.comp Primrec.fst).to_comp.to₂
  obtain ⟨c,hc⟩ := exists_code.mp f
  refine ⟨c,fun w => ?_⟩
  unfold enumerates
  rw [hc]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨v,_,h⟩ := Part.mem_bind_iff.mp hj
    obtain ⟨z,hz,eq⟩ := (Part.mem_map_iff _).mp h
    obtain ⟨_,hv,he⟩ := (Part.mem_map_iff _).mp hz
    exact ⟨v,(Part.mem_assert_iff.mp hv).choose,he.trans (Encodable.encode_injective eq)⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨encode v,Part.mem_bind_iff.mpr ⟨v,Part.mem_ofOption.mpr (encodek v),
      (Part.mem_map_iff _).mpr ⟨_,(Part.mem_map_iff _).mpr
        ⟨(),Part.mem_assert_iff.mpr ⟨hv,Part.mem_some _⟩,rfl⟩,rfl⟩⟩⟩

namespace Grid

def address (c : Code) (i : ℕ) := Nat.pair (Encodable.encode c) i

/-- Input words are strings of three-bit blocks. -/
def code (x : X) : List Bool :=
  [decide (x.1 = 1), decide (x.1 = 2), x.2]

theorem code_injective : ∀ a b : X, code a = code b → a = b := by decide

theorem unpack {u v : List X} (e : u.flatMap code = v.flatMap code) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [code]
  | cons a u ih =>
    cases v with
    | nil => simp [code] at e
    | cons b v =>
      simp only [List.flatMap_cons,code,List.cons_append,List.nil_append,List.cons.injEq] at e
      exact congrArg₂ List.cons (code_injective a b (by simp [code,e.1,e.2.1,e.2.2.1]))
        (ih e.2.2.2)

def accept (u : List X) : Prop :=
  ∃ c w, enumerates c w ∧ expand (address c) w = u

section Algorithm
open Primrec

private theorem repeat_pr (x : X) : Primrec (fun n => List.replicate n x) := by
  refine (list_map (g := fun _ _ => x) list_range (const x)).of_eq ?_
  intro n
  rw [List.map_const', List.length_range]

theorem flip_pr : Primrec flip :=
  list_map (g := fun _ => bar) list_reverse ((dom_finite bar).comp snd).to₂

theorem name_pr : Primrec name := by
  have col : Primrec column :=
    list_append.comp (list_append.comp (repeat_pr _) (const _)) (repeat_pr _)
  exact list_append.comp
    (list_append.comp (list_append.comp col (const _)) (flip_pr.comp col)) (const _)

theorem address_pr : Primrec₂ address := by
  exact (Primrec₂.natPair.comp (Primrec.encode.comp fst) snd).to₂

theorem spell_pr : Primrec₂ (fun c => spell (address c)) := by
  have named : Primrec (fun z : Code × (ℕ × Bool) => name (address z.1 z.2.1)) :=
    name_pr.comp (address_pr.comp fst (fst.comp snd))
  refine (Primrec.cond (snd.comp snd) named (flip_pr.comp named)).of_eq ?_
  rintro ⟨c,i,_|_⟩ <;> rfl

private theorem flatMap_pr {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → B → List C} (h : Primrec₂ f) :
    Primrec₂ (fun a (l : List B) => l.flatMap (f a)) :=
  list_flatMap (g := fun z : A × List B => f z.1) snd (h.comp (fst.comp fst) snd).to₂

theorem expand_pr : Primrec₂ (fun c => expand (address c)) := flatMap_pr spell_pr

def printed (c : Code) (w : Word ℕ) := (expand (address c) w).flatMap code

theorem printed_pr : Primrec₂ printed :=
  list_flatMap (g := fun _ => code) (expand_pr.comp fst snd) ((dom_finite code).comp snd).to₂

/-- A time bound, a program, its input, and a proposed output word. -/
abbrev Query := (ℕ × Code) × ℕ × ℕ

def trial (i : ℕ) := Denumerable.ofNat Query i

def guess (i : ℕ) := (Encodable.decode (α := Word ℕ) (trial i).2.2).getD []

def check (p : List Bool) (i : ℕ) : Bool :=
  decide (evaln (trial i).1.1 (trial i).1.2 (trial i).2.1 =
    some (Encodable.encode (guess i)) ∧ printed (trial i).1.2 (guess i) = p)

theorem check_pr : Primrec₂ check := by
  have tr : Primrec trial := Primrec.ofNat _
  have gr : Primrec guess :=
    option_getD.comp (Primrec.decode.comp (snd.comp (snd.comp tr))) (const [])
  have h : Primrec (fun x : List Bool × ℕ => trial x.2) := tr.comp snd
  have g : Primrec (fun x : List Bool × ℕ => guess x.2) := gr.comp snd
  exact ((Primrec.eq.comp
    (primrec_evaln.comp ((fst.comp h).pair (fst.comp (snd.comp h))))
    (option_some.comp (Primrec.encode.comp g))).and
    (Primrec.eq.comp (printed_pr.comp (snd.comp (fst.comp h)) g) fst)).decide.to₂

end Algorithm

theorem check_iff (u : List X) : (∃ i, check (u.flatMap code) i = true) ↔ accept u := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hw,hp⟩ := of_decide_eq_true hi
    exact ⟨(trial i).1.2, guess i, ⟨(trial i).2.1,evaln_sound hw⟩,unpack hp⟩
  · rintro ⟨c,w,⟨j,hj⟩,rfl⟩
    obtain ⟨k,hk⟩ := evaln_complete.mp hj
    refine ⟨encode ((k,c),j,encode w),?_⟩
    unfold check
    apply decide_eq_true
    simp only [guess,trial,Denumerable.ofNat_encode,encodek,Option.getD_some]
    exact ⟨hk,rfl⟩

def waitFor (p : List Bool) := Nat.rfind fun i => Part.some (check p i)

open Classical in
def run : Machine := fun p => (waitFor p).toOption

theorem effective : Invariance.Effective run := by
  classical
  have h : Partrec waitFor := Partrec.rfind check_pr.to_comp.partrec₂
  exact h.of_eq fun p => by simp [run]

theorem halts (u : List X) : run (u.flatMap code) ≠ none ↔ accept u := by
  classical
  rw [run,ne_eq,Part.toOption_eq_none_iff,not_not,waitFor,Nat.rfind_dom,←check_iff]
  apply exists_congr
  intro i
  exact ⟨fun h => (Part.mem_some_iff.mp h.1).symm,
    fun h => ⟨Part.mem_some_iff.mpr h.symm, by intros; trivial⟩⟩

end Grid

theorem of_sheet {G I : Type} [Group G] [Finite I] {n : ℕ} {f : Fin n → G}
    {r : I → Word (Fin n)} (P : Sheet f r) : Recursive G := by
  refine ⟨n,f,Set.range r,⟨?_,?_,P.unique⟩,?_⟩
  · rintro ⟨_,i,rfl⟩
    exact P.valid i
  · intro D inst g hg
    exact P.lift g (fun i => hg ⟨_,i,rfl⟩)
  · obtain ⟨l,_,hl⟩ := Finite.exists_univ_list I
    have pr : PrimrecPred (fun w : Word (Fin n) => ∃ a ∈ l.map r, a = w) :=
      Primrec.eq.exists_mem_list.comp (Primrec.const _) Primrec.id
    exact pr.computablePred.to_re.of_eq (fun w => by simp [Set.mem_range,hl])

theorem recursive_presentation {n : ℕ} (p : SyntaxAt n) : Recursive (groupOf p) :=
  of_sheet (canonical fun i => List.ofFn (p.2.2.2 i))

end
end ShortGroups.Higman
