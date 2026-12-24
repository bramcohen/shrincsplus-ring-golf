import Uniform2753Screen
set_option autoImplicit false
/-! The screen on a digit list: with a constant top digit `a` the number of positions of the word
`fun c => v.getD c 0` at their top digit is `v.count a`, so `Screened bound v.length (fun _ => a)` is
the legacy count `v.count a ≤ bound` (the form of `skipOK_iff`, with `a = htW l - 1`). -/
namespace Uniform2753.Screen
open Finset

theorem count_eq_sum (v : List ℕ) (a : ℕ) :
    v.count a = ∑ c ∈ range v.length, if v.getD c 0 = a then 1 else 0 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.count_cons, ih]
    simp [List.getD_cons_succ, List.getD_cons_zero]

theorem card_tops_eq_count (v : List ℕ) (a : ℕ) :
    (tops v.length (fun _ => a) (fun c => v.getD c 0)).card = v.count a := by
  rw [count_eq_sum, tops, Finset.card_filter]

theorem screened_list_iff (bound a : ℕ) (v : List ℕ) :
    Screened bound v.length (fun _ => a) (fun c => v.getD c 0) ↔ v.count a ≤ bound := by
  unfold Screened
  rw [card_tops_eq_count]

end Uniform2753.Screen
