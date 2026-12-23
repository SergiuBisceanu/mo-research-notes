import ShortGroups.RankTwelvePrinter

/-!
Cost of the rank-twelve presentation. Only the two short words in a
Steinberg relation vary independently. Suffix definitions and equations
cost a linear amount in the size of the list of polynomials.
-/

namespace ShortGroups.RankTwelve
noncomputable section

def weight (s : Equations) := s.length + s.flatten.length + s.flatten.flatten.length

def limit (d : ℕ) (s : Equations) := 110000 * ((1+d)^4 + weight s)

theorem short_length (d : ℕ) : (short d).length = 1 + d * (1 + d) := by
  have step (n : ℕ) : (Search.Raw.lists (List.range d) (n+1)).length =
      d * (Search.Raw.lists (List.range d) n).length + 1 := by
    change ([] :: (List.range d).flatMap (fun x =>
      (Search.Raw.lists (List.range d) n).map (x :: ·))).length = _
    simp [List.length_flatMap]
  unfold short
  rw [step 1,step 0]
  change d * (d * 1 + 1) + 1 = _
  ring

theorem suffix_length (s : Equations) :
    (suffixes s).length = s.flatten.length + s.flatten.flatten.length := by
  have h (l : List (List ℕ)) :
      (l.flatMap List.tails).length = l.length + l.flatten.length := by
    induction l with
    | nil => rfl
    | cons w l ih => simp only [List.flatMap_cons,List.length_append,List.length_tails,ih,
        List.length_cons,List.flatten_cons]; omega
  exact h _

theorem alphabet_bound (d : ℕ) (s : Equations) :
    (alphabet d s).length ≤ 132 * ((short d).length + (suffixes s).length) := by
  classical
  apply (List.dedup_sublist (names d s)).length_le.trans
  have h (l : List Pair) :
      (l.flatMap fun p => (support d s).map (p,·)).length =
      l.length * ((short d).length + (suffixes s).length) := by
    simp [List.length_flatMap,support]
  rw [names,h,point_count]

private def total (t : Table) := t.length + t.flatten.length

private theorem total_append (t u : Table) : total (t ++ u) = total t + total u := by
  simp only [total,List.length_append,List.flatten_append]
  omega

private theorem total_map {A : Type} (l : List A) (f : A → Row) {n : ℕ}
    (h : ∀ a, (f a).length ≤ n) : total (l.map f) ≤ l.length * (n+1) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul]
    unfold total at ih ⊢
    rw [List.flatten_cons,List.length_append,List.length_cons]
    have := h a
    omega

private theorem total_flat {A : Type} (l : List A) (f : A → Table) {n : ℕ}
    (h : ∀ a, total (f a) ≤ n) : total (l.flatMap f) ≤ l.length * n := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.flatMap_cons,total_append,List.length_cons,Nat.succ_mul]
    have := h a
    omega

private theorem total_impose (p : Pair) (s : Equations) :
    total (s.map (impose p)) = s.length + s.flatten.length := by
  simp [total,impose,List.length_flatten,Function.comp_def]

private theorem pair_cost (p q : Pair) (u v : List ℕ) :
    (comparePair p q u v).length ≤ 5 := by
  rw [comparePair]
  split
  · simp [comm]
  split <;> simp [product]

private theorem link_cost (p : Pair) (w : List ℕ) : (link p w).length ≤ 5 := by
  cases w <;> simp [link,product]

private theorem block_cost (d : ℕ) (s : Equations) (p : Pair) :
    total (block d s p) ≤ (short d).length * 3 +
      132 * ((short d).length * ((short d).length * 6)) +
      (suffixes s).length * 6 + (s.length + s.flatten.length) := by
  rw [block,total_append,total_append,total_append,total_impose]
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (total_map _ _ (link_cost p))
  apply Nat.add_le_add (total_map _ _ (n := 2) (fun _ => le_rfl))
  rw [← point_count]
  exact total_flat _ _ fun q => total_flat (short d) _ fun u =>
    total_map _ _ (pair_cost p q u)

theorem bound (d : ℕ) (s : Equations) : AdianRabin.bound (numbered d s) ≤ limit d s := by
  have b := total_flat points (block d s) (block_cost d s)
  rw [point_count] at b
  have n := alphabet_bound d s
  have a : (short d).length ≤ (1+d)^2 := by rw [short_length]; nlinarith
  have c : (short d).length * ((short d).length * 6) ≤ (1+d)^4 * 6 := by
    rw [← Nat.mul_assoc,show (1+d)^4 = (1+d)^2 * (1+d)^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a a)
  have e : (1+d)^2 ≤ (1+d)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [suffix_length] at b n
  unfold total at b
  rw [AdianRabin.bound,numbered_len]
  have h : (numbered d s).length = (rows d s).length := List.length_map _
  rw [h,limit,weight]
  unfold rows
  omega

theorem cost_bound (d : ℕ) (s : Equations) : cost (presentation d s) ≤ limit d s := by
  apply le_trans _ (bound d s)
  rw [presentation,← Search.Raw.charge_view,AdianRabin.view_pack,Search.Raw.charge]
  change ((numbered d s).map (List.map Search.Raw.strip)).flatten.length ≤ _
  rw [Schreier.Printer.flat_strip,AdianRabin.bound]
  omega

end
end ShortGroups.RankTwelve
