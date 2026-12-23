import ShortGroups.Schreier

/-!
The quotient Q is fixed. The input consists of the ordinary list of
relators and the images of the generators, in order. Search for paths
only up to the number of vertices. Then read each row once at each
vertex, updating the vertex and printing one letter per step.
-/

namespace ShortGroups.Schreier
open AdianRabin Search.Raw
noncomputable section

variable {Q : Type} [Group Q] [Fintype Q] {d n : ℕ}

namespace Printer

def signed (x : Q) (b : Bool) : Q := if b then x else x⁻¹

def read (u : List Q) (w : Word) : Q :=
  w.foldr (fun a z => signed (u.getD a.1 1) a.2 * z) 1

omit [Fintype Q] in
theorem read_eq (u : Fin d → Q) (w : Row d) : read (List.ofFn u) (w.map strip) = word u w := by
  induction w with
  | nil => simp [read]
  | cons a w ih =>
    rcases a with ⟨i,_|_⟩ <;> simp [read,strip,signed] at ih ⊢ <;> rw [ih]

def step (u : List Q) (z : Q × Word) (a : Letter) : Q × Word :=
  let q := z.1 * signed (u.getD a.1 1) a.2
  let x := if a.2 then z.1 else q
  let j := (Fintype.equivFin Q x).val + Fintype.card Q * a.1
  (q,z.2 ++ [(j,a.2)])

def emit (u : List Q) (q : Q) (w : Word) := (w.foldl (step u) (q,[])).2

theorem emit_eq (u : Fin d → Q) (q : Q) (w : Row d) :
    emit (List.ofFn u) q (w.map strip) = (walk u q w).map strip := by
  have aux (q : Q) (z : Word) :
      ((w.map strip).foldl (step (List.ofFn u)) (q,z)).2 =
        z ++ (walk u q w).map strip := by
    induction w generalizing q z with
    | nil => simp
    | cons a w ih =>
      rcases a with ⟨i,_|_⟩ <;>
        simp [step,strip,signed,ih,edge,finProdFinEquiv_apply_val]
  simpa [emit] using aux q []

open Classical in
def firstPath (u : List Q) (q : Q) (ws : List Word) : Word :=
  ws.foldr (fun w z => if read u w = q then w else z) []

omit [Fintype Q] in
theorem firstPath_spec (u : List Q) (q : Q) (ws : List Word)
    (h : ∃ w ∈ ws, read u w = q) :
    firstPath u q ws ∈ ws ∧ read u (firstPath u q ws) = q := by
  classical
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    change (if read u w = q then w else firstPath u q ws) ∈ _ ∧
      read u (if read u w = q then w else firstPath u q ws) = q
    by_cases hw : read u w = q
    · simp [hw]
    · have h' : ∃ y ∈ ws, read u y = q := by
        obtain ⟨y,hy,e⟩ := h
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (hw e).elim
        · exact ⟨y,hy,e⟩
      rw [if_neg hw]
      exact ⟨List.mem_cons_of_mem _ (ih h').1,(ih h').2⟩

open Classical in
def rep (u : List Q) (d : ℕ) (q : Q) : Word :=
  if q = 1 then [] else firstPath u q (lists (signs d) (Fintype.card Q - 1))

theorem type_row {w : Word} (h : ∀ a ∈ w, a ∈ signs d) :
    ∃ r : Row d, r.map strip = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨r,rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨(⟨a.1,mem_signs.mp (h a List.mem_cons_self)⟩,a.2)::r,rfl⟩

theorem rep_spec (u : Fin d → Q) (hu : Function.Surjective (word u)) (q : Q) :
    ∃ w : Row d, w.map strip = rep (List.ofFn u) d q ∧
      word u w = q ∧ w.length < Fintype.card Q := by
  classical
  by_cases h : q = 1
  · exact ⟨[],by simp [rep,h,Fintype.card_pos]⟩
  obtain ⟨w,hw,hl⟩ := short_path u q (hu q)
  have ws : w.map strip ∈ lists (signs d) (Fintype.card Q - 1) := by
    apply mem_lists.mpr
    refine ⟨by rw [List.length_map]; omega,?_⟩
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact mem_signs.mpr b.1.isLt
  have p := firstPath_spec (List.ofFn u) q _ ⟨_,ws,(read_eq u w).trans hw⟩
  obtain ⟨l,rfl'⟩ := type_row (mem_lists.mp p.1).2
  refine ⟨l,by rw [rep,if_neg h]; exact rfl',?_,?_⟩
  · rw [← read_eq,rfl',p.2]
  · have le := (mem_lists.mp p.1).1
    rw [← rfl',List.length_map] at le
    omega

def rows (x : Data) (u : List Q) : List Word :=
  (Finset.univ : Finset Q).toList.flatMap fun q =>
    emit u 1 (rep u x.2.1 q) :: x.2.2.map (emit u q)

def rewrite (x : Data) (u : List Q) : Data :=
  let r := rows x u
  let e := x.2.1 * Fintype.card Q
  (e + r.length + r.flatten.length,e,r)

section Computability
open Primrec
variable [Primcodable Q]

private theorem mul_pr : Primrec₂ (fun a b : Q => a * b) := dom_finite _
private theorem sign_pr : Primrec₂ (signed (Q := Q)) := dom_finite _

theorem read_pr : Primrec₂ (read (Q := Q)) := by
  let h (z : List Q × Word) (s : Letter × Q) :=
    signed (z.1.getD s.1.1 1) s.1.2 * s.2
  have hh : Primrec₂ h :=
    mul_pr.comp (sign_pr.comp ((list_getD 1).comp (fst.comp fst) (fst.comp (fst.comp snd)))
      (snd.comp (fst.comp snd))) (snd.comp snd)
  exact list_foldr (h := h) snd (const 1) hh

theorem emit_pr : Primrec (fun z : List Q × Q × Word => emit z.1 z.2.1 z.2.2) := by
  let h (z : List Q × Q × Word) (s : (Q × Word) × Letter) := step z.1 s.1 s.2
  have hh : Primrec₂ h := by
    let A := (List Q × Q × Word) × (Q × Word) × Letter
    have q : Primrec (fun z : A => z.2.1.1 * signed (z.1.1.getD z.2.2.1 1) z.2.2.2) :=
      mul_pr.comp (fst.comp (fst.comp snd))
        (sign_pr.comp ((list_getD 1).comp (fst.comp fst) (fst.comp (snd.comp snd)))
          (snd.comp (snd.comp snd)))
    have x : Primrec (fun z : A =>
        if z.2.2.2 then z.2.1.1 else z.2.1.1 * signed (z.1.1.getD z.2.2.1 1) z.2.2.2) :=
      Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp snd)) (const true))
        (fst.comp (fst.comp snd)) q
    have e := (dom_finite (fun a : Q => (Fintype.equivFin Q a).val)).comp x
    exact q.pair (list_append.comp (snd.comp (fst.comp snd))
      (cons ((nat_add.comp e (nat_mul.comp (const (Fintype.card Q)) (fst.comp (snd.comp snd)))).pair
        (snd.comp (snd.comp snd))) (const [])))
  exact snd.comp (list_foldl (h := h) (snd.comp snd) ((fst.comp snd).pair (const [])) hh)

theorem firstPath_pr :
    Primrec (fun z : List Q × Q × List Word => firstPath z.1 z.2.1 z.2.2) := by
  classical
  let h (z : List Q × Q × List Word) (s : Word × Word) :=
    if read z.1 s.1 = z.2.1 then s.1 else s.2
  have hh : Primrec₂ h := Primrec.ite (Primrec.eq.comp
    (read_pr.comp (fst.comp fst) (fst.comp snd)) (fst.comp (snd.comp fst)))
      (fst.comp snd) (snd.comp snd)
  exact list_foldr (h := h) (snd.comp snd) (const []) hh

theorem rep_pr : Primrec (fun z : List Q × ℕ × Q => rep z.1 z.2.1 z.2.2) := by
  classical
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 1)) (const [])
    (firstPath_pr.comp (fst.pair ((snd.comp snd).pair
      (lists_pr.comp (signs_pr.comp (fst.comp snd)) (const (Fintype.card Q - 1))))))

private theorem apply₃ {α β γ δ ε : Type}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable ε]
    {f : α → β → γ → δ} (h : Primrec (fun z : α × β × γ => f z.1 z.2.1 z.2.2))
    {a : ε → α} {b : ε → β} {c : ε → γ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun z => f (a z) (b z) (c z)) :=
  h.comp (ha.pair (hb.pair hc))

private theorem path_pr : Primrec (fun z : (Data × List Q) × Q =>
    emit z.1.2 1 (rep z.1.2 z.1.1.2.1 z.2)) := by
  have u : Primrec (fun z : (Data × List Q) × Q => z.1.2) := snd.comp fst
  have d : Primrec (fun z : (Data × List Q) × Q => z.1.1.2.1) :=
    fst.comp (snd.comp (fst.comp fst))
  have r := apply₃ (f := rep) rep_pr u d (snd (α := Data × List Q) (β := Q))
  exact apply₃ (f := emit) emit_pr u (const (1 : Q)) r

private theorem lifts_pr : Primrec (fun z : (Data × List Q) × Q =>
    z.1.1.2.2.map (emit z.1.2 z.2)) :=
  list_map (g := fun z : (Data × List Q) × Q => emit z.1.2 z.2)
      (snd.comp (snd.comp (fst.comp fst))) (apply₃ (f := emit) emit_pr
        (snd.comp (fst.comp fst)) (snd.comp fst) snd)

theorem rows_pr : Primrec₂ (rows (Q := Q)) := by
  let g (z : Data × List Q) (q : Q) :=
    emit z.2 1 (rep z.2 z.1.2.1 q) :: z.1.2.2.map (emit z.2 q)
  have hg : Primrec₂ g := cons path_pr lifts_pr
  exact list_flatMap (g := g) (const (Finset.univ : Finset Q).toList) hg

theorem rewrite_pr : Primrec₂ (rewrite (Q := Q)) := by
  have e : Primrec (fun z : Data × List Q => z.1.2.1 * Fintype.card Q) :=
    nat_mul.comp (fst.comp (snd.comp fst)) (const (Fintype.card Q))
  have r : Primrec (fun z : Data × List Q => rows z.1 z.2) := rows_pr
  exact (nat_add.comp (nat_add.comp e (list_length.comp r))
    (list_length.comp (list_flatten.comp r))).pair (e.pair r)

end Computability

theorem flat_strip (s : Table d) :
    (s.map (List.map strip)).flatten.length = s.flatten.length := by
  induction s with
  | nil => rfl
  | cons w s ih => simp [ih]

theorem rewrite_eq (n : ℕ) (s : Table d) (u : Fin d → Q) (t : Q → Row d)
    (ht : ∀ q, (t q).map strip = rep (List.ofFn u) d q) :
    rewrite (n,d,s.map (List.map strip)) (List.ofFn u) = view (pack (table s u t)) := by
  have hr : rows (n,d,s.map (List.map strip)) (List.ofFn u) =
      (table s u t).map (List.map strip) := by
    simp only [rows,table,List.map_flatMap,List.map_cons,List.map_map]
    congr 1
    funext q
    rw [← ht q,emit_eq]
    congr 2
    funext w
    exact emit_eq u q w
  simp only [rewrite,hr,view_pack,bound,List.length_map,flat_strip]

theorem table_spec (n : ℕ) {s : Table d} (π : GroupOf s →* Q)
    (hπ : Function.Surjective π) :
    ∃ (m : ℕ) (p : SyntaxAt m),
      rewrite (n,d,s.map (List.map strip)) (List.ofFn (image π)) = view p ∧
      Nonempty (groupOf p ≃* π.ker) ∧ cost p ≤ m ∧
      cost p ≤ Fintype.card Q * (s.flatten.length + Fintype.card Q - 1) ∧
      m ≤ Fintype.card Q * (d + s.length + s.flatten.length + Fintype.card Q) := by
  have sur : Function.Surjective (word (image π)) := by
    intro q
    obtain ⟨x,hx⟩ := hπ q
    obtain ⟨w,rfl⟩ := onto s x
    exact ⟨w,(image_word π w).trans hx⟩
  choose t he ht hl using rep_spec (image π) sur
  have h1 : t 1 = [] := by simpa [rep] using he 1
  have ht' (q : Q) : π (eval s (t q)) = q := (image_word π _).symm.trans (ht q)
  let r := table s (image π) t
  obtain ⟨e⟩ := kernel π t ht' h1
  obtain ⟨a⟩ := pack_equiv r
  have C : cost (pack r) = r.flatten.length := by
    rw [← charge_view,view_pack,charge]
    exact flat_strip r
  refine ⟨_,pack r,rewrite_eq _ _ _ _ he,⟨a.symm.trans e⟩,?_,?_,?_⟩
  · rw [C,bound]
    omega
  · rw [C]
    exact table_cost _ _ _ hl
  · have eq : r.length = Fintype.card Q * (s.length+1) := table_size _ _ _
    have le : r.flatten.length ≤ Fintype.card Q * (s.flatten.length + Fintype.card Q - 1) :=
      table_cost _ _ _ hl
    have pos : 0 < Fintype.card Q := Fintype.card_pos
    rw [bound,eq]
    apply (Nat.add_le_add_left le _).trans
    rw [Nat.mul_comm d,← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

end Printer

/-- Generator images in exactly the order used by the input presentation. -/
def images (p : SyntaxAt n) (π : groupOf p →* Q) : List Q :=
  List.ofFn (fun i : Fin p.1.val => π (WordProblem.value p [(i,true)]))

theorem rewrite_spec (p : SyntaxAt n) (π : groupOf p →* Q) (hπ : Function.Surjective π) :
    ∃ (m : ℕ) (k : SyntaxAt m),
      Printer.rewrite (view p) (images p π) = view k ∧
      Nonempty (groupOf k ≃* π.ker) ∧ cost k ≤ m ∧
      cost k ≤ Fintype.card Q * (cost p + Fintype.card Q - 1) ∧
      m ≤ Fintype.card Q * (p.1.val + p.2.1.val + cost p + Fintype.card Q) := by
  obtain ⟨e,he⟩ := as_rows p
  let f := π.comp e.symm.toMonoidHom
  have hf : Function.Surjective f := hπ.comp e.symm.surjective
  have h : images p π = List.ofFn (image f) := by
    apply congrArg List.ofFn
    funext i
    change π _ = π (e.symm (eval (Coding.rows p) [(i,true)]))
    rw [← he,e.symm_apply_apply]
  let a : f.ker ≃* π.ker :=
    { toFun := fun x => ⟨e.symm x.val,x.property⟩
      invFun := fun x => ⟨e x.val,by
        change π (e.symm (e x.val)) = 1
        rw [e.symm_apply_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      map_mul' := fun x y => Subtype.ext (e.symm.map_mul x.val y.val) }
  obtain ⟨m,k,v,⟨b⟩,le,costK,budget⟩ := Printer.table_spec n f hf
  have hc : (Coding.rows p).flatten.length = cost p := by
    rw [← charge_view,charge,view]
    exact (Printer.flat_strip _).symm
  have hr : (Coding.rows p).length = p.2.1.val := by simp [Coding.rows]
  rw [hc] at costK budget
  rw [hr] at budget
  rw [h]
  exact ⟨m,k,v,⟨b.trans a⟩,le,costK,budget⟩

/-- Only one finite numbering of Q is used. It is fixed before the
input presentation is chosen. -/
def numbers (p : SyntaxAt n) (π : groupOf p →* Q) : List ℕ :=
  (images p π).map fun q => (Fintype.equivFin Q q).val

def run (Q : Type) [Group Q] [Fintype Q] (x : Data) (u : List ℕ) : Data :=
  Printer.rewrite x (u.map fun i => (List.ofFn (Fintype.equivFin Q).symm).getD i 1)

open Primrec in
theorem run_pr (Q : Type) [Group Q] [Fintype Q] : Primrec₂ (run Q) := by
  letI : Primcodable Q := Primcodable.ofEquiv _ (Fintype.equivFin Q)
  have f : Primrec (fun i => (List.ofFn (Fintype.equivFin Q).symm).getD i 1) :=
    (list_getD 1).comp (const _) Primrec.id
  exact Printer.rewrite_pr.comp fst (list_map (g := fun _ i =>
    (List.ofFn (Fintype.equivFin Q).symm).getD i 1) snd (f.comp snd))

/-- The output is a genuine bounded presentation of the kernel.
Each old letter contributes exactly the index in new letters.
At most index times (index minus one) more letters name the paths. -/
theorem run_spec (p : SyntaxAt n) (π : groupOf p →* Q) (hπ : Function.Surjective π) :
    ∃ (m : ℕ) (k : SyntaxAt m),
      run Q (view p) (numbers p π) = view k ∧
      Nonempty (groupOf k ≃* π.ker) ∧ cost k ≤ m ∧
      cost k ≤ Fintype.card Q * (cost p + Fintype.card Q - 1) ∧
      m ≤ Fintype.card Q * (p.1.val + p.2.1.val + cost p + Fintype.card Q) := by
  have E : (fun q : Q => (List.ofFn (Fintype.equivFin Q).symm).getD
      (Fintype.equivFin Q q).val 1) = id := by
    funext q
    simp
  unfold run numbers
  rw [List.map_map]
  simp only [Function.comp_def,E,List.map_id]
  exact rewrite_spec p π hπ

end
end ShortGroups.Schreier
