import Uniform2752InteriorBandTariff
import Mathlib

/-! Exact binomial and count-vector operations used in parts. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem exact_binom (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    unfold binom at ih ⊢
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    dsimp only
    rw [ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

theorem take_counts (rs : List (ℕ × ℕ)) (j : ℕ → ℕ)
    (le : ∀ p ∈ rs, j p.1 ≤ p.2) :
    rs.map (fun p => j p.1) ∈ takes (rs.map Prod.snd) := by
  induction rs with
  | nil => simp [takes]
  | cons p rs ih =>
    rw [List.map_cons,List.map_cons,takes,List.mem_flatMap]
    exact ⟨j p.1,List.mem_range.mpr (Nat.lt_succ_of_le (le p (by simp))),
      List.mem_map.mpr ⟨_,ih (fun q h => le q (List.mem_cons_of_mem _ h)),rfl⟩⟩

theorem first_counts (xs : List ℕ) :
    ∃ rest, takes xs = List.replicate xs.length 0 :: rest := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨rest,h⟩ := ih
    rw [takes,h,List.range_succ_eq_map,List.flatMap_cons,List.map_cons,List.cons_append,
      List.length_cons,List.replicate_succ]
    exact ⟨_,rfl⟩

#print axioms exact_binom
#print axioms take_counts
#print axioms first_counts
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
