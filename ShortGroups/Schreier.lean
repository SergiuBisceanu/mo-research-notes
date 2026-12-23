import ShortGroups.AdianRabin
import Mathlib.GroupTheory.RegularWreathProduct

/-!
Reidemeister–Schreier rewriting for the kernel of an epimorphism onto Q.

Keep one letter for each oriented positive edge of the Cayley graph of Q.
Lift each relator starting at each vertex. To put the vertices at the same
base point, choose a path from 1 to each vertex and set its label to 1.
The paths need not form a tree. The regular wreath product records the
labels of all lifts at once, and supplies the inverse map on the kernel.
-/

namespace ShortGroups.Schreier
open AdianRabin
noncomputable section

variable {Q G : Type} [Group Q] [Fintype Q] [Group G] {d : ℕ}

def edge (q : Q) (i : Fin d) : Fin (d * Fintype.card Q) :=
  finProdFinEquiv (i,Fintype.equivFin Q q)

omit [Group Q] in
theorem edge_surjective (z : Fin (d * Fintype.card Q)) :
    ∃ (q : Q) (i : Fin d), edge q i = z := by
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective z
  exact ⟨(Fintype.equivFin Q).symm b,i,by simp [edge]⟩

def walk (u : Fin d → Q) (q : Q) (w : Row d) : Row (d * Fintype.card Q) :=
  w.foldr (fun a (f : Q → Row (d * Fintype.card Q)) x =>
    if a.2 then (edge x a.1,true) :: f (x * u a.1)
    else (edge (x * (u a.1)⁻¹) a.1,false) :: f (x * (u a.1)⁻¹)) (fun _ => []) q

@[simp] theorem walk_nil (u : Fin d → Q) (q : Q) : walk u q [] = [] := rfl
@[simp] theorem walk_pos (u : Fin d → Q) (q : Q) (i : Fin d) (w : Row d) :
    walk u q ((i,true)::w) = (edge q i,true)::walk u (q * u i) w := rfl
@[simp] theorem walk_neg (u : Fin d → Q) (q : Q) (i : Fin d) (w : Row d) :
    walk u q ((i,false)::w) =
      (edge (q * (u i)⁻¹) i,false)::walk u (q * (u i)⁻¹) w := rfl

@[simp] theorem walk_length (u : Fin d → Q) (q : Q) (w : Row d) :
    (walk u q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => rcases a with ⟨i,_|_⟩ <;> simp [ih]

def word (v : Fin d → G) (w : Row d) := FreeGroup.lift v (FreeGroup.mk w)

@[simp] theorem word_nil (v : Fin d → G) : word v [] = 1 := map_one _
@[simp] theorem word_pos (v : Fin d → G) (i : Fin d) (w : Row d) :
    word v ((i,true)::w) = v i * word v w := by
  change FreeGroup.lift v (FreeGroup.of i * FreeGroup.mk w) = _
  rw [map_mul,FreeGroup.lift_apply_of]; rfl

@[simp] theorem word_neg (v : Fin d → G) (i : Fin d) (w : Row d) :
    word v ((i,false)::w) = (v i)⁻¹ * word v w := by
  change FreeGroup.lift v ((FreeGroup.of i)⁻¹ * FreeGroup.mk w) = _
  rw [map_mul,map_inv,FreeGroup.lift_apply_of]; rfl

def table (s : Table d) (u : Fin d → Q) (t : Q → Row d) : Table (d * Fintype.card Q) :=
  (Finset.univ : Finset Q).toList.flatMap fun q =>
    walk u 1 (t q) :: s.map (walk u q)

theorem mem_table {s : Table d} {u : Fin d → Q} {t : Q → Row d}
    {w : Row (d * Fintype.card Q)} :
    w ∈ table s u t ↔ ∃ q, w = walk u 1 (t q) ∨ ∃ r ∈ s, walk u q r = w := by
  simp [table]

/-- The state after reading a prefix is its image in Q. The wreath product
uses the inverse of that state as its coordinate. -/
def labels (u : Fin d → Q) (v : Fin (d * Fintype.card Q) → G) (i : Fin d) : G ≀ᵣ Q :=
  ⟨fun q => v (edge q⁻¹ i), u i⟩

theorem labels_right (u : Fin d → Q) (v : Fin (d * Fintype.card Q) → G) (w : Row d) :
    (word (labels u v) w).right = word u w := by
  induction w with
  | nil => simp
  | cons a w ih => rcases a with ⟨i,_|_⟩ <;> simp [ih,labels]

theorem labels_left (u : Fin d → Q) (v : Fin (d * Fintype.card Q) → G) (w : Row d)
    (q : Q) : (word (labels u v) w).left q⁻¹ = word v (walk u q w) := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨i,_|_⟩ <;> simp [← ih,labels]

theorem onto (s : Table d) : Function.Surjective (eval s) := by
  intro x
  obtain ⟨z,hz⟩ := PresentedGroup.mk_surjective (rel s) x
  exact ⟨z.toWord,by rw [eval,FreeGroup.mk_toWord]; exact hz⟩

variable {s : Table d} (π : GroupOf s →* Q)

def image (i : Fin d) : Q := π (gen s i)

omit [Fintype Q] in
theorem image_word (w : Row d) : word (image π) w = π (eval s w) :=
  read_map π w

variable (t : Q → Row d)

local notation "T" => table s (image π) t

def action : GroupOf s →* GroupOf T ≀ᵣ Q :=
  lift (labels (image π) (gen T)) (by
    intro w hw
    change word _ _ = _
    apply RegularWreathProduct.ext
    · funext q
      rw [← inv_inv q,labels_left]
      exact (read_gen T _).trans (eval_mem T (mem_table.mpr ⟨_,.inr ⟨w,hw,rfl⟩⟩))
    · rw [labels_right,image_word,eval_mem s hw,map_one]
      rfl)

theorem act_right (g : GroupOf s) : (action π t g).right = π g := by
  obtain ⟨w,rfl⟩ := onto s g
  rw [action,lift_eval]
  exact (labels_right _ _ _).trans (image_word π w)

theorem act_path (q : Q) : (action π t (eval s (t q))).left 1 = 1 := by
  rw [action,lift_eval]
  have h := labels_left (image π) (gen T) (t q) 1
  rw [inv_one] at h
  exact h.trans ((read_gen T _).trans (eval_mem T (mem_table.mpr ⟨q,.inl rfl⟩)))

def atBase : π.ker →* GroupOf T where
  toFun g := (action π t g.val).left 1
  map_one' := by simp
  map_mul' x y := by
    have h : π x.val = 1 := x.property
    simp [map_mul,act_right,h]

/-- Go out along the chosen path, traverse an edge and return to 1. -/
def loop (z : Fin (d * Fintype.card Q)) : GroupOf s :=
  let p := finProdFinEquiv.symm z
  let q := (Fintype.equivFin Q).symm p.2
  eval s (t q) * gen s p.1 * (eval s (t (q * image π p.1)))⁻¹

theorem loop_edge (q : Q) (i : Fin d) : loop π t (edge q i) =
    eval s (t q) * gen s i * (eval s (t (q * image π i)))⁻¹ := by
  simp [loop,edge]

theorem telescope (q : Q) (w : Row d) :
    word (loop π t) (walk (image π) q w) =
      eval s (t q) * word (gen s) w * (eval s (t (q * word (image π) w)))⁻¹ := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rcases a with ⟨i,_|_⟩ <;> simp only [walk_neg,walk_pos,word_neg,word_pos,loop_edge,ih]
    · rw [inv_mul_eq_iff_eq_mul,← mul_assoc q,inv_mul_cancel_right]
      group
    · rw [← mul_assoc q]
      group

variable (ht : ∀ q, π (eval s (t q)) = q) (h1 : t 1 = [])

include ht h1 in
theorem loop_relations (w : Row (d * Fintype.card Q)) (hw : w ∈ T) :
    FreeGroup.lift (loop π t) (FreeGroup.mk w) = 1 := by
  have E (w : Row d) : word (gen s) w = eval s w := read_gen s w
  have idPath : eval s (t 1) = 1 := by rw [h1,← E,word_nil]
  change word _ _ = _
  obtain ⟨q, rfl|⟨w,hr,rfl⟩⟩ := mem_table.mp hw
  · rw [telescope,E,image_word,ht,one_mul,idPath,one_mul,mul_inv_cancel]
  · rw [telescope,E,image_word,eval_mem s hr,map_one,mul_one,mul_one,mul_inv_cancel]

include ht in
theorem loop_mem (z : Fin (d * Fintype.card Q)) : loop π t z ∈ π.ker := by
  obtain ⟨q,i,rfl⟩ := edge_surjective z
  rw [MonoidHom.mem_ker,loop_edge,map_mul,map_mul,map_inv,ht,ht]
  exact mul_inv_cancel _

def back (ht : ∀ q, π (eval s (t q)) = q) (h1 : t 1 = []) : GroupOf T →* π.ker :=
  (lift (loop π t) (loop_relations π t ht h1)).codRestrict π.ker (by
    intro x
    refine PresentedGroup.generated_by (rel T) (π.ker.comap (lift _ (loop_relations π t ht h1))) ?_ x
    intro z
    rw [Subgroup.mem_comap, show (PresentedGroup.of z : GroupOf T) = gen T z from rfl, lift_gen]
    exact loop_mem π t ht z)

include ht h1 in
theorem back_surjective : Function.Surjective (back π t ht h1) := by
  intro g
  obtain ⟨w,hw⟩ := onto s g.val
  refine ⟨eval T (walk (image π) 1 w),Subtype.ext ?_⟩
  change lift _ _ (eval _ _) = g.val
  rw [lift_eval]
  change word (loop π t) _ = _
  have E (v : Row d) : word (gen s) v = eval s v := read_gen s v
  have hg : π g.val = 1 := g.property
  have idPath : eval s (t 1) = 1 := by rw [h1,← E,word_nil]
  rw [telescope,E,image_word,hw,hg,one_mul,idPath,one_mul,inv_one,mul_one]

include ht h1 in
theorem atBase_back : (atBase π t).comp (back π t ht h1) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro z
  obtain ⟨q,i,rfl⟩ := edge_surjective z
  change (action π t (lift _ _ (gen T (edge q i)))).left 1 = gen T (edge q i)
  have A : action π t (gen s i) = labels (image π) (gen T) i := lift_gen _ _ _
  rw [lift_gen,loop_edge,map_mul,map_mul,map_inv]
  simp only [RegularWreathProduct.mul_left,RegularWreathProduct.inv_left,Pi.mul_apply,
    Pi.inv_apply,act_right,ht,act_path,A]
  simp [labels,image,ht,act_right,-mul_inv_rev,act_path]

include ht h1 in
/-- The presented group is isomorphic to the kernel, with no freeness
assumption on the chosen representatives. -/
theorem kernel : Nonempty (GroupOf T ≃* π.ker) := by
  refine ⟨MulEquiv.ofBijective (back π t ht h1) ⟨?_,back_surjective π t ht h1⟩⟩
  have h : Function.LeftInverse (atBase π t) (back π t ht h1) :=
    DFunLike.congr_fun (atBase_back π t ht h1)
  exact h.injective

omit [Fintype Q] in
theorem word_append (u : Fin d → Q) (w z : Row d) :
    word u (w ++ z) = word u w * word u z := by
  rw [word,← FreeGroup.mul_mk,map_mul]
  rfl

/-- A shortest representative visits no vertex twice. -/
theorem short_path (u : Fin d → Q) (q : Q) (h : ∃ w, word u w = q) :
    ∃ w : Row d, word u w = q ∧ w.length < Fintype.card Q := by
  classical
  obtain ⟨v,hv⟩ := h
  have E : ∃ n, ∃ w : Row d, word u w = q ∧ w.length = n := ⟨_,v,hv,rfl⟩
  obtain ⟨w,hw,hl⟩ := Nat.find_spec E
  let f (i : Fin (w.length+1)) := word u (w.take i.val)
  have simple (i j : Fin (w.length+1)) (hij : i < j) : f i ≠ f j := by
    intro he
    have same : word u (w.take i.val ++ w.drop j.val) = q := by
      change word u (w.take i.val) = word u (w.take j.val) at he
      rw [word_append,he,← word_append,List.take_append_drop,hw]
    have m := Nat.find_min' E ⟨_,same,rfl⟩
    rw [List.length_append,List.length_take,List.length_drop] at m
    omega
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i j with l|e|g
    · exact (simple i j l h).elim
    · exact e
    · exact (simple j i g h.symm).elim
  exact ⟨w,hw,by simpa using Fintype.card_le_of_injective f inj⟩

theorem flat_map_walk (u : Fin d → Q) (q : Q) (s : Table d) :
    (s.map (walk u q)).flatten.length = s.flatten.length := by
  induction s with
  | nil => rfl
  | cons r s ih => simp [ih]

theorem table_size (s : Table d) (u : Fin d → Q) (t : Q → Row d) :
    (table s u t).length = Fintype.card Q * (s.length+1) := by
  simp [table,List.length_flatMap]

theorem table_cost (s : Table d) (u : Fin d → Q) (t : Q → Row d)
    (h : ∀ q, (t q).length < Fintype.card Q) :
    (table s u t).flatten.length ≤
      Fintype.card Q * (s.flatten.length + Fintype.card Q - 1) := by
  have aux (l : List Q) :
      (l.flatMap (fun q => walk u 1 (t q) :: s.map (walk u q))).flatten.length ≤
        l.length * (s.flatten.length + Fintype.card Q - 1) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.flatMap_cons,List.flatten_append,List.length_append,List.flatten_cons,
        List.length_append,walk_length,flat_map_walk,List.length_cons,Nat.succ_mul]
      have := h q
      omega
  simpa [table] using aux Finset.univ.toList

end
end ShortGroups.Schreier
