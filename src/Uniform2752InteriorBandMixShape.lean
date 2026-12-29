import Uniform2752InteriorBandMixRows

/-! Explicit integer numerators for unchanged, free, and compulsory
arrival cases. The common extra denominator is 128. -/
namespace Uniform2752InteriorBandFirstTerms
set_option autoImplicit false

def unchanged (v0 : Nat) (xs : List Nat) :=
  v0 * 128 + (xs.zipIdx.map fun p => p.1 * 2^(5-p.2)).sum

def released (xs : List Nat) (i : Nat) :=
  (xs.zipIdx.map fun p => if i ≤ p.2 then p.1 * 2^(6-i) else 0).sum

def compulsory (xs : List Nat) (i : Nat) := xs.getD i 0 * 2^(5-i)

private theorem accumulate {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    xs.foldl (fun s x => s + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem free_sum (i : Nat) (xs : List (Nat × Nat)) (a : Nat) :
    xs.foldl (fun s p => if i ≤ p.2 then s + p.1 * 2^(6-i) else s) a =
      a + (xs.map fun p => if i ≤ p.2 then p.1 * 2^(6-i) else 0).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    by_cases h : i ≤ x.2 <;> simp [h,Nat.add_assoc]

theorem exact_mix (v0 : Nat) (xs : List Nat) (len : xs.length ≤ 6) :
    wmix (v0 :: xs) = some (unchanged v0 xs ::
      ((List.range 6).map (released xs) ++ (List.range 6).map (compulsory xs))) := by
  simp only [wmix,len,if_true,accumulate,free_sum,Nat.zero_add,unchanged]
  rfl

theorem mix_shape {v table : List Nat} (ok : wmix v = some table) :
    ∃ v0 xs, v = v0 :: xs ∧ xs.length ≤ 6 ∧ table.length = 13 ∧
      table.getD 0 0 = unchanged v0 xs ∧ ∀ i < 6,
        table.getD (i+1) 0 = released xs i ∧
        table.getD (i+7) 0 = compulsory xs i := by
  cases v with
  | nil => contradiction
  | cons v0 xs =>
    have len : xs.length ≤ 6 := by
      by_cases h : xs.length ≤ 6
      · exact h
      simp [wmix,h] at ok
    rw [exact_mix v0 xs len] at ok
    cases ok
    refine ⟨v0,xs,rfl,len,by simp,rfl,?_⟩
    intro i hi
    constructor
    · rw [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
        List.getElem?_append_left (by simpa using hi),List.getElem?_map,List.getElem?_range hi]
      rfl
    rw [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_append_right (by simp),List.length_map,List.length_range,
      Nat.add_sub_cancel,List.getElem?_map,List.getElem?_range hi]
    rfl

theorem first_bound {rows : List (Nat × List Nat)} {F : Front}
    {cap k before c : Nat} {table : List (List Nat)}
    (ok : firstTerms rows F cap k before = some table) (hc : c ≤ before) :
    ∃ v0 xs, upper rows (F.rate c cap) = some (v0 :: xs) ∧ xs.length ≤ 6 ∧
      min c k < table.length ∧
      unchanged v0 xs ≤ (table.getD (min c k) []).getD 0 0 ∧ ∀ i < 6,
        released xs i ≤ (table.getD (min c k) []).getD (i+1) 0 ∧
        compulsory xs i ≤ (table.getD (min c k) []).getD (i+7) 0 := by
  obtain ⟨v,u,hv,hu,le⟩ := first_lookup ok hc
  unfold mixAt at hv
  cases e : upper rows (F.rate c cap) with
  | none => simp [e] at hv
  | some vs =>
    rw [e] at hv
    obtain ⟨v0,xs,rfl,len,_,plain,change⟩ := mix_shape (v := vs) (table := v) hv
    have get : table.getD (min c k) [] = u := by
      rw [List.getD_eq_getElem?_getD,hu]
      rfl
    rw [get]
    refine ⟨v0,xs,rfl,len,(List.getElem?_eq_some_iff.mp hu).choose,?_,?_⟩
    · rw [← plain]
      exact le 0
    intro i hi
    rw [← (change i hi).1,← (change i hi).2]
    exact ⟨le _,le _⟩

#print axioms first_bound
end Uniform2752InteriorBandFirstTerms
