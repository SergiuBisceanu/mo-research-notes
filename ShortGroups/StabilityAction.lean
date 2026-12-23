import ShortGroups.StabilityLift

/-!
Check an elementary relation using a common spare index for all its
vertices. The sections at intermediate vertices cancel. A second
spare index eliminates the remaining row ambiguity.
-/

namespace ShortGroups.Stability
noncomputable section

open OAI.SourceBurnside OAI.SourceBurnside.Kernel OAI.SourceBurnside.Steinberg
open Matrix
variable {n : ℕ} {R : Type} [Ring R]

namespace Data
variable (D : Data n R) [CharP R 2]
abbrev State := D.Point × St n R

def move (p : Root (n+1)) (a : R) (y : D.State) : D.State :=
  (D.go (x p a) y.1,D.lift p a y.1 * y.2)

variable {s : Fin n} {p q : Root (n+1)} {a b : R} {y z : D.State} {c : St n R}

def Through (s : Fin n) (y : D.State) (c : St n R) (z : D.State) :=
  Agree s z.2 ((D.sectionAt s z.1)⁻¹ * c * D.sectionAt s y.1 * y.2)

theorem Through.start (h : D.Eligible s p a y.1) :
    D.Through s y (compressed s p a) (D.move p a y) :=
  (D.lift_agree h).mul (Agree.refl s y.2) (D.part_normalizes h)

theorem Through.next (h : D.Through s y c z) (e : D.Eligible s p a z.1) :
    D.Through s y (compressed s p a * c) (D.move p a z) := by
  have E := (D.lift_agree e).mul h (D.part_normalizes e)
  unfold Through at *
  change Agree s (D.lift p a z.1 * z.2)
    ((D.sectionAt s (D.go (x p a) z.1))⁻¹ * (compressed s p a * c) *
      D.sectionAt s y.1 * y.2)
  simpa only [part,mul_assoc,mul_inv_cancel_left] using E

omit [CharP R 2] in
theorem through_unique {z' : D.State} (e : z.1 = z'.1)
    (indices : List (Fin (n+1))) (vertices : List D.Point)
    (h : indices.length + vertices.length ≤ 10)
    (valid : ∀ s, index s ∉ indices → s ∉ vertices.map D.pivot →
      ∃ c, D.Through s y c z ∧ D.Through s y c z') : z = z' := by
  obtain ⟨s,t,st,hs,ht⟩ :=
    unused D.large indices (vertices.map D.pivot) (by rwa [List.length_map])
  have A (i : Fin n) (hi : index i ∉ indices ∧ i ∉ vertices.map D.pivot) :
      Agree i z.2 z'.2 := by
    obtain ⟨u,hz,hz'⟩ := valid i hi.1 hi.2
    unfold Through at hz hz'
    rw [e] at hz
    exact hz.trans hz'.symm
  exact Prod.ext e (Agree.unique st (A s hs) (A t ht))

theorem move_add (p : Root (n+1)) (a b : R) (y : D.State) :
    D.move p (a+b) y = D.move p a (D.move p b y) := by
  have e : D.go (x p (a+b)) y.1 = D.go (x p a) (D.go (x p b) y.1) := by
    rw [x_add,go_mul]
  refine D.through_unique (y := y) e [p.row,p.col]
    [y.1,D.go (x p b) y.1,D.go (x p (a+b)) y.1] (by simp) ?_
  intro s hi hv
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi hv
  have C : Clean s p := ⟨Ne.symm hi.1,Ne.symm hi.2⟩
  have A : D.Eligible s p (a+b) y.1 := ⟨C,hv.1,hv.2.2⟩
  have B : D.Eligible s p b y.1 := ⟨C,hv.1,hv.2.1⟩
  have F : D.Eligible s p a (D.move p b y).1 :=
    ⟨C,hv.2.1,by rw [e] at hv; exact hv.2.2⟩
  refine ⟨_,Through.start D A,?_⟩
  rw [show compressed s p (a+b) = compressed s p a * compressed s p b by
    simp only [compressed,elem_eq (clean_ne C),x_add]]
  exact Through.next D (Through.start D B) F

theorem move_zero (p : Root (n+1)) (y : D.State) : D.move p 0 y = y := by
  have h := D.move_add p 0 0 y
  rw [add_zero] at h
  have fst : (D.move p 0 y).1 = y.1 := by
    change D.go (x p 0) _ = _
    rw [x_zero,go_one]
  have snd := congrArg Prod.snd h
  change D.lift p 0 y.1 * y.2 = D.lift p 0 (D.move p 0 y).1 * (D.move p 0 y).2 at snd
  rw [fst] at snd
  exact Prod.ext fst (mul_left_cancel snd).symm

omit [CharP R 2] in
theorem different {i j : Fin (n+1)} (h : i ≠ j) (hi : i ≠ index s) (hj : j ≠ index s) :
    put s i ≠ put s j := clean_ne (p := ⟨i,j,h⟩) ⟨hi,hj⟩

theorem move_commute (p q : Root (n+1)) (h : p.col ≠ q.row) (k : p.row ≠ q.col)
    (a b : R) (y : D.State) :
    D.move p a (D.move q b y) = D.move q b (D.move p a y) := by
  let A := D.move p a
  let B := D.move q b
  have e : (A (B y)).1 = (B (A y)).1 := by
    change D.go (x p a) (D.go (x q b) y.1) = D.go (x q b) (D.go (x p a) y.1)
    rw [←go_mul,←go_mul,(x_commute p q h k a b).eq]
  refine D.through_unique (y := y) e [p.row,p.col,q.row,q.col]
    [y.1,(A y).1,(B y).1,(A (B y)).1,(B (A y)).1] (by simp) ?_
  intro s hi hv
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi hv
  obtain ⟨i,j,l,m⟩ := hi
  obtain ⟨v,u,w,z,t⟩ := hv
  have P : Clean s p := ⟨Ne.symm i,Ne.symm j⟩
  have Q : Clean s q := ⟨Ne.symm l,Ne.symm m⟩
  have eq : compressed s p a * compressed s q b = compressed s q b * compressed s p a := by
    simp only [compressed,elem_eq (clean_ne P),elem_eq (clean_ne Q)]
    exact (x_commute _ _ (different h P.2 Q.1) (different k P.1 Q.2) _ _).eq
  refine ⟨_,Through.next D (Through.start D ⟨Q,v,w⟩) ⟨P,w,z⟩,?_⟩
  rw [eq]
  exact Through.next D (Through.start D ⟨P,v,u⟩) ⟨Q,u,t⟩

theorem move_mul (i j k : Fin (n+1)) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (a b : R) (y : D.State) :
    D.move ⟨i,j,ij⟩ a (D.move ⟨j,k,jk⟩ b y) =
      D.move ⟨i,k,ik⟩ (a*b) (D.move ⟨j,k,jk⟩ b (D.move ⟨i,j,ij⟩ a y)) := by
  let p : Root (n+1) := ⟨i,j,ij⟩
  let q : Root (n+1) := ⟨j,k,jk⟩
  let r : Root (n+1) := ⟨i,k,ik⟩
  let A := D.move p a
  let B := D.move q b
  let C := D.move r (a*b)
  have e : (A (B y)).1 = (C (B (A y))).1 := by
    change D.go (x p a) (D.go (x q b) y.1) =
      D.go (x r (a*b)) (D.go (x q b) (D.go (x p a) y.1))
    rw [←go_mul,←go_mul (g := x q b),←go_mul]
    exact congrArg (fun g => D.go g y.1)
      ((ShortGroups.Steinberg.roots (n+1) R).prod i j k ij jk ik a b)
  refine D.through_unique (y := y) e [i,j,k]
    [y.1,(A y).1,(B y).1,(A (B y)).1,(B (A y)).1,(C (B (A y))).1] (by simp) ?_
  intro s hi hv
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi hv
  obtain ⟨i',j',k'⟩ := hi
  obtain ⟨v,u,w,z,t,o⟩ := hv
  have P : Clean s p := ⟨Ne.symm i',Ne.symm j'⟩
  have Q : Clean s q := ⟨Ne.symm j',Ne.symm k'⟩
  have F : Clean s r := ⟨Ne.symm i',Ne.symm k'⟩
  have eq : compressed s p a * compressed s q b =
      compressed s r (a*b) * (compressed s q b * compressed s p a) := by
    simp only [compressed,elem_eq (clean_ne P),elem_eq (clean_ne Q),elem_eq (clean_ne F)]
    exact (ShortGroups.Steinberg.roots n R).prod (put s i) (put s j) (put s k)
      (clean_ne P) (clean_ne Q) (clean_ne F) a b
  refine ⟨_,Through.next D (Through.start D ⟨Q,v,w⟩) ⟨P,w,z⟩,?_⟩
  rw [eq]
  exact Through.next D (Through.next D (Through.start D ⟨P,v,u⟩) ⟨Q,u,t⟩) ⟨F,t,o⟩
end Data


end
end ShortGroups.Stability
