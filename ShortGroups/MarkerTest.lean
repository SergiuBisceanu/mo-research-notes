import ShortGroups.Markers

/-!
The marker test in the presented algebra. The second row is free.
In particular, we can move a lower letter past the whole upper prefix
without ever interchanging two lower letters.
-/
namespace ShortGroups.Markers
noncomputable section
open Reader PowerWitness
local notation "𝕜" => ZMod 2
variable {A L : Type} [Fintype A] [DecidableEq L] (T : Transfer.Table A) (σ : A → L)
variable {D : Type} [Ring D] {g : Alphabet A L → D}

private theorem pick (h : Valid T σ g) (s : List L) (v : List A)
    (nz : (v.map (upper g)).prod * (s.map (track σ g).X).prod ≠ 0) :
    ∃ t : List A, t.map σ = s ∧ ((v ++ t).map (upper g)).prod ≠ 0 := by
  induction s generalizing v with
  | nil => exact ⟨[],rfl,by simpa using nz⟩
  | cons l s ih =>
    let r := (s.map (track σ g).X).prod
    change (v.map (upper g)).prod * ((∑ a, if σ a = l then upper g a * lower g a else 0) * r) ≠ 0 at nz
    rw [Finset.sum_mul,Finset.mul_sum] at nz
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    by_cases e : σ a = l
    · rw [if_pos e, ←(h.cross a a).eq, ←mul_assoc, ←mul_assoc,
        ←(commute_prod _ _ (h.cross a) v).eq, mul_assoc (lower g a), mul_assoc (lower g a)] at ha
      have nb := right_ne_zero_of_mul ha
      obtain ⟨t,ht,hn⟩ := ih (v ++ [a]) (by simpa [r,mul_assoc] using nb)
      exact ⟨a::t, by simp [e,ht], by simpa using hn⟩
    · simp [e] at ha

theorem stops_of_nil (w : List L) (nil : IsNilpotent (packet (letter T) σ w)) :
    u T σ w = 0 := by
  apply stops _ (valid T σ).motion
  obtain ⟨d,e⟩ := nil
  refine ⟨d, ?_⟩
  rw [packet_pow] at e
  have hp : (w.map (reader T σ).X).prod ^ d =
      ((turns w d).map (reader T σ).X).prod := by
    simp [turns,List.map_flatten,List.prod_flatten,List.prod_replicate]
  rw [hp]
  by_contra hn
  obtain ⟨t,ht,hn'⟩ := pick T σ (valid T σ) (turns w d) [] (by simpa using hn)
  apply (packet_ne_zero _ _ _).mpr _ e
  exact ⟨t,ht,(letter_product T _).mpr ((valid T σ).top.survives (by simpa using hn'))⟩

variable [Algebra 𝕜 D]

private def ev (g : Alphabet A L → D) := (FreeAlgebra.lift 𝕜 g).toRingHom

omit [Fintype A] [DecidableEq L] in
@[simp] private theorem ev_gen (a : Alphabet A L) : ev g (gen a) = g a :=
  FreeAlgebra.lift_ι_apply _ _

private theorem eqn_eval (h : Valid T σ g) {x y : F A L} (e : Eqn T σ x y) :
    ev g x = ev g y := by
  cases e with
  | replace e => simpa [upper,map_list_prod,List.map_map,Function.comp_def] using h.top.replace e
  | zero e => simpa [upper,map_list_prod,List.map_map,Function.comp_def] using h.top.zero e
  | rows a b => simpa [lower,upper] using (h.cross a b).eq
  | start => simpa [track] using h.motion.start
  | finish => simpa [track] using h.motion.finish
  | forward a => simpa [track,upper,lower,apply_ite] using h.motion.forward a
  | back a => simpa [track] using h.motion.back a
  | pass a b => simpa [track,upper,lower,apply_ite] using (h.motion.pass a b).eq
  | exit a => simpa [track,upper,lower,apply_ite] using (h.motion.exit a).eq

private theorem eval_zero (h : Valid T σ g) {x : F A L} (hx : x ∈ TwoSidedIdeal.span (rels T σ)) :
    ev g x = 0 := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨l,r,he,rfl⟩ := hx
    rw [map_sub,eqn_eval T σ h he,sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | neg x _ hx => rw [map_neg, hx, neg_zero]
  | left_absorb l x _ hx => rw [map_mul, hx, mul_zero]
  | right_absorb l x _ hx => rw [map_mul, hx, zero_mul]

theorem test (h : Valid T σ g) (w : List L) (ne : run (track σ g) w ≠ 0) :
    u T σ w ≠ 0 := by
  let x := run (track σ (gen (A := A))) w
  have he : π T σ x = u T σ w := by
    simp [x,u,run,reader,track,vars,map_list_prod,List.map_map,Function.comp_def]
  intro hz
  have h0 := (RingCon.eq (TwoSidedIdeal.span (rels T σ)).ringCon).mp
    (show π T σ x = π T σ 0 by rw [he,hz,map_zero])
  have ht := eval_zero T σ h (((TwoSidedIdeal.span (rels T σ)).rel_iff x 0).mp h0)
  apply ne
  simpa [x,run,track,map_list_prod,List.map_map,Function.comp_def] using ht
end
end ShortGroups.Markers
