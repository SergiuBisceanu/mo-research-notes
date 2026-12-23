import ShortGroups.HigmanEnumeration

/-!
Every program c defines a group on countably many generators, with the
outputs of c as relations. Put the generators of all these groups into
one table. In the permutation model, reading an entry amounts to taking
a commutator. It follows that the expanded relations hold, and that the
words in each row satisfy no further relations.
-/

namespace ShortGroups.Higman.Grid
noncomputable section

open Nat.Partrec (Code)
open Paper Encodable

abbrev Rel (c : Code) := {w : Word ℕ // enumerates c w}
abbrev relations (c : Code) := Set.range fun i : Rel c => FreeGroup.mk i.val
abbrev Family (c : Code) := PresentedGroup (relations c)
def gen (c : Code) : ℕ → Family c := PresentedGroup.of

theorem sheet (c : Code) : Sheet (gen c) (Subtype.val : Rel c → Word ℕ) :=
  canonical _

abbrev Pack := ∀ c, Family c

def table (n : ℕ) : Pack := fun c =>
  if (Nat.unpair n).1 = encode c then gen c (Nat.unpair n).2 else 1

def projection (c : Code) : Pack →* Family c where
  toFun p := p c
  map_one' := rfl
  map_mul' _ _ := rfl

theorem extract (c : Code) (w : Word ℕ) :
    projection c (value (table ∘ address c) w) = value (gen c) w := by
  have h : projection c ∘ table ∘ address c = gen c := by
    funext i
    change table (address c i) c = gen c i
    simp [table,address]
  rw [map_value,h]

theorem outside {c d : Code} (h : c ≠ d) (w : Word ℕ) :
    projection d (value (table ∘ address c) w) = 1 := by
  have he : projection d ∘ table ∘ address c = fun _ => 1 := by
    funext i
    change table (address c i) d = 1
    simp [table,address,Encodable.encode_injective.eq_iff,h]
  rw [map_value,he]
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with ⟨i,_|_⟩ <;> simp [value] at ih ⊢

abbrev Target := Acting Pack
def assign : X → Target := eval table

theorem assign_inv (x : X) : assign (bar x) = (assign x)⁻¹ := inverse table _

theorem assign_ok (u : List X) (hu : accept u) : (u.map assign).prod = 1 := by
  obtain ⟨c,w,hw,rfl⟩ := hu
  rw [assign,expand_eval]
  suffices value (table ∘ address c) w = 1 by rw [this,map_one]
  funext d
  change projection d (value (table ∘ address c) w) = 1
  by_cases h : c = d
  · subst d
    rw [extract]
    exact (sheet c).valid ⟨w,hw⟩
  · exact outside h w

/-- The expanded words belonging to one program generate a copy of
that program's group in any model with the stated two implications. -/
theorem row {Y : Type} [Group Y] (g : X → Y) (inv : ∀ x, g (bar x) = (g x)⁻¹)
    (ok : ∀ u, accept u → (u.map g).prod = 1)
    (faith : ∀ u : List X, (u.map g).prod = 1 → (u.map assign).prod = 1)
    (c : Code) : ∃ f : Family c →* Y, Function.Injective f := by
  let h (i : ℕ) := ((name (address c i)).map g).prod
  have valid (x : Rel c) : value h x.val = 1 := by
    exact (expand_value g inv (address c) x.val).symm.trans
      (ok _ ⟨c,x.val,x.property,rfl⟩)
  obtain ⟨f,hf⟩ := (sheet c).lift h valid
  refine ⟨f,(injective_iff_map_eq_one f).mpr ?_⟩
  intro a
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective (relations c) a
  have word : PresentedGroup.mk (relations c) x = value (gen c) x.toWord := by
    unfold value
    rw [← FreeGroup.lift_mk, FreeGroup.mk_toWord, ← FreeGroup.lift_unique (f := gen c)
      (PresentedGroup.mk (relations c)) (fun _ => rfl)]
  have he : f ∘ gen c = h := funext hf
  rw [word,map_value,he]
  intro hw
  have hp := faith _ ((expand_value g inv (address c) x.toWord).trans hw)
  rw [assign,expand_eval] at hp
  have half : value (table ∘ address c) x.toWord = 1 := injective (hp.trans (map_one _).symm)
  rw [←extract,half,map_one]

/-- The extra names in our countable alphabet are harmless. Sending
them to the identity gives a retraction onto the original group. -/
theorem inclusion {H : Type} [Group H] (hr : Recursive H) :
    ∃ c : Code, ∃ f : H →* Family c, Function.Injective f := by
  obtain ⟨n,f,r,P,hr⟩ := hr
  obtain ⟨c,hc⟩ := enumerate_image r hr
  let extend (i : ℕ) := if h : i < n then f ⟨i,h⟩ else 1
  have he : extend ∘ Fin.val = f := by
    funext i
    simp [extend]
  obtain ⟨π,hπ⟩ := (sheet c).lift extend (by
    intro x
    obtain ⟨v,hv,eq⟩ := (hc _).mp x.property
    rw [←eq,renamed,he]
    exact P.valid ⟨v,hv⟩)
  obtain ⟨ι,hι⟩ := P.lift (gen c ∘ Fin.val) (by
    intro x
    rw [←renamed]
    exact (sheet c).valid ⟨_,(hc _).mpr ⟨x.val,x.property,rfl⟩⟩)
  have retraction : π.comp ι = MonoidHom.id H := P.unique _ _ (by
    intro i
    rw [MonoidHom.comp_apply,hι,Function.comp_apply,hπ]
    exact congrFun he i)
  exact ⟨c,ι,Function.LeftInverse.injective (g := π) (fun a => DFunLike.congr_fun retraction a)⟩

theorem universal {Y : Type} [Group Y] (g : X → Y) (inv : ∀ x, g (bar x) = (g x)⁻¹)
    (ok : ∀ u, accept u → (u.map g).prod = 1)
    (faith : ∀ u : List X, (u.map g).prod = 1 → (u.map assign).prod = 1)
    {H : Type} [Group H] (hr : Recursive H) : ∃ f : H →* Y, Function.Injective f := by
  obtain ⟨c,ι,hι⟩ := inclusion hr
  obtain ⟨j,hj⟩ := row g inv ok faith c
  exact ⟨j.comp ι,hj.comp hι⟩


end
end ShortGroups.Higman.Grid
