import Uniform2752InteriorBandFirstTerms

/-! Look up a physical entering count in a compressed first-term table.
The final row dominates every row folded into it, including when
the rows have different lengths. -/
namespace Uniform2752InteriorBandFirstTerms
set_option autoImplicit false

theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ i : Nat, ys[i]? = xs[i]?.bind f := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    simp
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at h
      | some tail =>
        simp [List.mapM_cons,hx,ht] at h
        subst ys
        obtain ⟨len,eq⟩ := ih ht
        exact ⟨by simp [len],fun i => by cases i <;> simp [hx,eq]⟩

theorem vmax_get (xs ys : List Nat) (i : Nat) :
    (vmax xs ys).getD i 0 = max (xs.getD i 0) (ys.getD i 0) := by
  induction xs generalizing ys i with
  | nil => simp [vmax,List.getD_eq_getElem?_getD]
  | cons x xs ih =>
    cases ys with
    | nil => simp [vmax,List.getD_eq_getElem?_getD]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact ih ys i

theorem max_rows (x : List Nat) (xs : List (List Nat)) (d : Nat) :
    ∀ y ∈ x :: xs, y.getD d 0 ≤ (xs.foldl vmax x).getD d 0 := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    intro y hy
    have le := ih (vmax x a) _ (List.mem_cons_self ..)
    rw [vmax_get] at le
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | mem
    · exact Nat.le_trans (Nat.le_max_left _ _) le
    · exact Nat.le_trans (Nat.le_max_right _ _) le
    exact ih _ _ (List.mem_cons_of_mem _ mem)

variable {rows : List (Nat × List Nat)} {F : Front} {cap k before c : Nat}
  {table : List (List Nat)}

theorem first_lookup (ok : firstTerms rows F cap k before = some table) (hc : c ≤ before) :
    ∃ v u, mixAt rows F cap c = some v ∧ table[min c k]? = some u ∧
      ∀ d, v.getD d 0 ≤ u.getD d 0 := by
  unfold firstTerms at ok
  cases hv : (List.range k).mapM (mixAt rows F cap) with
  | none => simp [hv] at ok
  | some v =>
    obtain ⟨len,eq⟩ := mapped hv
    rw [List.length_range] at len
    have low (lt : c < k) : v[c]? = mixAt rows F cap c := by
      rw [eq,List.getElem?_range lt]
      rfl
    by_cases cut : k ≤ before
    · cases ht : (List.range (before+1-k)).mapM (fun i => mixAt rows F cap (k+i)) with
      | none => simp [hv,cut,ht] at ok
      | some tail =>
        cases tail with
        | nil =>
          have bad := (mapped ht).1
          rw [List.length_nil,List.length_range] at bad
          omega
        | cons x xs =>
          simp [hv,cut,ht] at ok
          subst table
          by_cases lt : c < k
          · have hy := List.getElem?_eq_getElem (show c < v.length by omega)
            exact ⟨_,_,(low lt).symm.trans hy,by
              rw [Nat.min_eq_left (Nat.le_of_lt lt),List.getElem?_append_left (by omega),hy],
              fun _ => Nat.le_refl _⟩
          obtain ⟨size,get⟩ := mapped ht
          rw [List.length_range] at size
          have h := get (c-k)
          rw [List.getElem?_range (by omega)] at h
          simp only [Option.bind,Nat.add_sub_of_le (show k ≤ c by omega)] at h
          have ix : c-k < (x :: xs).length := by omega
          have e := List.getElem?_eq_getElem ix
          refine ⟨_,_,h.symm.trans e,?_,fun d => max_rows x xs d _ (List.getElem_mem ix)⟩
          rw [Nat.min_eq_right (by omega),List.getElem?_append_right (by omega),len,Nat.sub_self]
          rfl
    simp [hv,cut] at ok
    subst table
    have lt : c < k := by omega
    have hy := List.getElem?_eq_getElem (show c < v.length by omega)
    exact ⟨_,_,(low lt).symm.trans hy,by rw [Nat.min_eq_left (Nat.le_of_lt lt)]; exact hy,fun _ => Nat.le_refl _⟩

#print axioms first_lookup
end Uniform2752InteriorBandFirstTerms
