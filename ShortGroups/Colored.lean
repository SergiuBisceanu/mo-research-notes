import ShortGroups.Transfer
import ShortGroups.Vendor.Rules.TemplateHierarchy

/-! The colored hierarchy as a length-preserving word table. -/
namespace ShortGroups.Colored

open OAI.SourceBurnside.FiniteTable

noncomputable section

variable {h : ℕ} (hh : 4 ≤ h) (S : Schedule (2^h)) (d : ℕ)

def table (kill : Prop := False) : Transfer.Table (Codec.Raw h) where
  replace := Codec.replacement (by omega) S d
  zero w := Codec.zero (by omega) S d w ∨ kill ∧ w.length = 1
  reverse := (Codec.replacement_symm (by omega) S d _ _).mp
  size := by
    intro u v hu
    obtain ⟨len,lo,hi⟩ := Codec.replacement_lengths hh S d u v hu
    exact ⟨lo,hi,len⟩
  zero_size := by
    rintro u (hu | ⟨_,hu⟩)
    · exact Codec.zero_lengths _ S d _ hu
    omega

theorem reach (w v : List (Codec.Raw h)) (kill : Prop := False) :
    (table hh S d kill).Reach w v ↔ Codec.Reach (by omega) S d w v := by
  constructor
  · intro e
    induction e with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨p,a,b,s,rfl,rfl,hab⟩ := step
      exact ih.tail ⟨p,s,a,b,rfl,rfl,hab⟩
  intro e
  induction e with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨p,s,a,b,rfl,rfl,hab⟩ := step
    exact ih.tail ⟨p,a,b,s,rfl,rfl,hab⟩

theorem survives (w : List (Codec.Raw h)) :
    (table hh S d).Survives w ↔ Codec.Survives (by omega) S d w := by
  constructor
  · intro hw p z s e hz
    exact hw _ ((reach hh S d _ _).mpr e) ⟨p,z,s,rfl,Or.inl hz⟩
  rintro hw _ e ⟨p,z,s,rfl,hz|⟨bad,_⟩⟩
  · exact hw _ _ _ ((reach hh S d _ _).mp e) hz
  exact bad

end
end ShortGroups.Colored
