import ShortGroups.Search

/-!
A uniform primitive recursive enumeration of bounded presentations.
The untyped lists allow the alphabet size and the numbers and lengths
of relators to vary. The comparison with SyntaxAt is exact.
-/

namespace ShortGroups.Search.Raw

open Primrec

abbrev Letter := ℕ × Bool
abbrev Word := List Letter
abbrev Data := ℕ × ℕ × List Word

variable {α β : Type}

def lists (l : List α) (m : ℕ) :=
  Nat.rec (motive := fun _ => List (List α)) [[]]
    (fun _ a => [] :: l.flatMap (fun x => a.map (x :: ·))) m

theorem mem_lists {l : List α} {m : ℕ} {a : List α} :
    a ∈ lists l m ↔ a.length ≤ m ∧ ∀ x ∈ a, x ∈ l := by
  induction m generalizing a with
  | zero => cases a <;> simp [lists]
  | succ m ih =>
    change a ∈ [] :: l.flatMap (fun x => (lists l m).map (x :: ·)) ↔ _
    cases a with
    | nil => simp
    | cons x a =>
      simp only [List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨_,hx,_,ha,rfl,rfl⟩
        obtain ⟨hl,all⟩ := ih.mp ha
        exact ⟨hl,by rintro y (rfl|hy); exact hx; exact all y hy⟩
      · rintro ⟨hl,all⟩
        exact ⟨x,all x (.inl rfl),a,ih.mpr ⟨hl,fun y hy => all y (.inr hy)⟩,rfl,rfl⟩

def signs (d : ℕ) : List Letter :=
  (List.range d).flatMap fun i => [(i,true),(i,false)]

@[simp] theorem mem_signs {d : ℕ} {x : Letter} : x ∈ signs d ↔ x.1 < d := by
  rcases x with ⟨i,_|_⟩ <;> simp [signs]

def rows (d n : ℕ) := lists (lists (signs d) n) n

def data (s : ℕ) : List Data :=
  (List.range (s+1)).flatMap fun n =>
    (List.range (n+1)).flatMap fun d => (rows d n).map fun w => (n,d,w)

variable {n d : ℕ}

def strip (a : Fin d × Bool) : Letter := (a.1.val,a.2)

def view (p : SyntaxAt n) : Data := (n,p.1.val,(Coding.rows p).map (List.map strip))

private theorem mem_view {s : ℕ} (p : SyntaxAt n) (le : n ≤ s) : view p ∈ data s := by
  apply List.mem_flatMap.mpr
  refine ⟨n,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨p.1.val,List.mem_range.mpr p.1.isLt,List.mem_map.mpr ⟨_,?_,rfl⟩⟩⟩
  apply mem_lists.mpr
  refine ⟨by simp [Coding.rows]; omega,?_⟩
  intro w h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  apply mem_lists.mpr
  refine ⟨by simp; omega,?_⟩
  intro a ha
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
  exact mem_signs.mpr a.1.isLt

private theorem type_word {w : Word} (h : w ∈ lists (signs d) n) :
    ∃ (l : Fin (n+1)) (v : Fin l.val → Fin d × Bool), (List.ofFn v).map strip = w := by
  obtain ⟨len,all⟩ := mem_lists.mp h
  refine ⟨⟨w.length, Nat.lt_succ_of_le len⟩,fun i =>
    (⟨(w.get i).1,mem_signs.mp (all _ (List.get_mem w i))⟩,(w.get i).2),?_⟩
  rw [List.map_ofFn]
  exact List.ofFn_get _

private theorem type_rows {xs : List Word} (hd : d < n+1) (h : xs ∈ rows d n) :
    ∃ p : SyntaxAt n, view p = (n,d,xs) := by
  obtain ⟨len,all⟩ := mem_lists.mp h
  choose l v hv using fun i : Fin xs.length => type_word (all _ (List.get_mem xs i))
  refine ⟨⟨⟨d,hd⟩,⟨xs.length,Nat.lt_succ_of_le len⟩,l,v⟩,?_⟩
  change (n,d,(List.ofFn (fun i => List.ofFn (v i))).map (List.map strip)) = _
  rw [List.map_ofFn,show (List.map strip ∘ (fun i => List.ofFn (v i))) = xs.get from
    funext hv,List.ofFn_get]

theorem mem_data {x : Data} {s : ℕ} :
    x ∈ data s ↔ ∃ n ≤ s, ∃ p : SyntaxAt n, view p = x := by
  constructor
  · intro h
    obtain ⟨n,hn,h⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨n,Nat.le_of_lt_succ (List.mem_range.mp hn),type_rows (List.mem_range.mp hd) hx⟩
  · rintro ⟨n,hn,p,rfl⟩
    exact mem_view p hn

def letter (n : ℕ) (x : Letter) :=
  x.2 :: (List.range (Nat.log 2 n + 1)).map x.1.testBit

def code (x : Data) :=
  Coding.unary x.1 ++ (Coding.unary x.2.1 ++
    Coding.sequence (Coding.sequence (letter x.1)) x.2.2)

private theorem letter_eq (n : ℕ) (a : Fin d × Bool) :
    letter n (strip a) = Coding.letter n a := by
  unfold letter Coding.letter strip
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

private theorem sequence_eq {f : α → List Bool} {g : β → List Bool} {u : α → β}
    (hu : ∀ a, g (u a) = f a) (l : List α) :
    Coding.sequence g (l.map u) = Coding.sequence f l := by
  simp [Coding.sequence,List.flatMap_map,hu]

theorem code_view (p : SyntaxAt n) : code (view p) = Coding.encode p := by
  unfold code view Coding.encode
  rw [sequence_eq (fun w => sequence_eq (letter_eq n) w)]

section Recursion

variable [Primcodable α] [Primcodable β]

theorem cons {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a :: g a) := list_cons.comp hf hg

theorem lists_pr : Primrec₂ (lists (α := α)) := by
  have pref : Primrec₂ (fun (a : List (List α)) (x : α) => a.map (x :: ·)) :=
    list_map fst (list_cons.comp (snd.comp fst) snd)
  have extend : Primrec₂ (fun (l : List α) (a : List (List α)) =>
      l.flatMap (fun x => a.map (x :: ·))) :=
    list_flatMap fst (pref.comp (snd.comp fst) snd)
  exact nat_rec (g := fun (l : List α) (p : ℕ × List (List α)) =>
    [] :: l.flatMap (fun x => p.2.map (x :: ·))) (const [[]])
    (cons (const []) (extend.comp fst (snd.comp snd)))

theorem signs_pr : Primrec signs := by
  exact list_flatMap list_range (cons (snd.pair (const true))
    (cons (snd.pair (const false)) (const [])))

theorem rows_pr : Primrec₂ rows :=
  lists_pr.comp (lists_pr.comp (signs_pr.comp fst) snd) snd

theorem data_pr : Primrec data := by
  exact list_flatMap (list_range.comp (nat_add.comp .id (const 1))) <|
    list_flatMap (list_range.comp (nat_add.comp snd (const 1))) <|
      list_map (rows_pr.comp snd (snd.comp fst)) <|
        (snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)

theorem unary_pr : Primrec Coding.unary := by
  have rep : Primrec (fun n => List.replicate n true) := by
    refine (nat_rec₁ ([] : List Bool) (f := fun _ l => true :: l)
      (cons (const true) snd)).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,← ih]
  exact list_append.comp rep (const [false])

theorem pow_pr : Primrec (fun m : ℕ => 2^m) :=
  (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (const 2) .id

theorem log_pr : Primrec (Nat.log 2) := by
  refine (nat_findGreatest (p := fun n m => 2^m ≤ n) .id
    (nat_le.comp (pow_pr.comp snd) fst)).of_eq ?_
  intro n
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.log_le_self _ _,fun h => Nat.pow_log_le_self _ ?_,?_⟩
  · rintro rfl; simp at h
  · intro m hm _ h
    exact Nat.not_lt_of_ge (Nat.le_log_of_pow_le (by decide) h) hm

theorem bit_pr : Primrec₂ Nat.testBit := by
  refine (Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (pow_pr.comp snd)) (const 2))
    (const 1)).decide.to₂.of_eq ?_
  exact fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm

theorem letter_pr : Primrec₂ letter :=
  cons (snd.comp snd) (list_map (list_range.comp (nat_add.comp (log_pr.comp fst) (const 1)))
    (bit_pr.comp (fst.comp (snd.comp fst)) snd))

theorem sequence_pr {f : α → β → List Bool} (hf : Primrec₂ f) :
    Primrec₂ (fun a xs => Coding.sequence (f a) xs) :=
  list_append.comp (unary_pr.comp (list_length.comp snd))
    (list_flatMap snd (hf.comp (fst.comp fst) snd))

theorem code_pr : Primrec code :=
  list_append.comp (unary_pr.comp fst) (list_append.comp (unary_pr.comp (fst.comp snd))
    ((sequence_pr (sequence_pr letter_pr)).comp fst (snd.comp snd)))

end Recursion

end ShortGroups.Search.Raw
