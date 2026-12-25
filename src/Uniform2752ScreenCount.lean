import Uniform2752Screen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
/-! The screen on a digit list: with a constant top digit `a` the number of positions of the word
`fun c => v.getD c 0` at their top digit is `v.count a`, so `Screened bound v.length (fun _ => a)` is
the legacy count `v.count a ≤ bound` (the form of `skipOK_iff`, with `a = htW l - 1`). -/
namespace Uniform2752.Screen
open Finset
open scoped BigOperators

theorem count_eq_sum (v : List ℕ) (a : ℕ) :
    v.count a = ∑ c ∈ range v.length, if v.getD c 0 = a then 1 else 0 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons, ih]
    simp [List.getD_cons_succ, List.getD_cons_zero]

theorem card_tops_eq_count (v : List ℕ) (a : ℕ) :
    (tops v.length (fun _ => a) (fun c => v.getD c 0)).card = v.count a := by
  rw [count_eq_sum]
  simp only [tops, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem screened_list_iff (bound a : ℕ) (v : List ℕ) :
    Screened bound v.length (fun _ => a) (fun c => v.getD c 0) ↔ v.count a ≤ bound := by
  unfold Screened
  rw [card_tops_eq_count]

#print axioms count_eq_sum
#print axioms card_tops_eq_count
#print axioms screened_list_iff
end Uniform2752.Screen
