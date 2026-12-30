import Uniform2752LargePort
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer totals for the large-load ports

The 78 ceilings printed by docs/reduction/scripts/deep_sweep_forward.py
start at load 46. Outside the printed range use zero. The comparison to
these integers is required on every live sweep row.

For the last eight dates use the two tick columns of docs/reduction/DeepFinal.md
§4 together. The hypothesis is one estimate per date after summing over
widths and loads, with all nine labels priced together.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section

def sweepTicks (k : Fin 3) (q : ℕ) : ℕ :=
  let ticks : List ℕ :=
    if k = 0 then
      [663483, 296685, 128678, 58216, 27965, 12753, 6016, 2849, 1357, 671,
       344, 202, 125, 85, 71, 67, 45, 30, 21, 16, 14, 9, 5]
    else if k = 1 then
      [2203894, 960682, 446355, 208922, 102982, 51268, 26993, 13593, 7205,
       4298, 2492, 1607, 1237, 977, 880, 869, 667, 544, 412, 362, 360, 340,
       261, 153, 69, 28, 9]
    else
      [25944, 11113, 5152, 2397, 1191, 591, 322, 161, 80, 48, 29, 18, 13, 11,
       10, 11, 8, 8, 6, 6, 6, 7, 7, 5, 3, 1, 1, 1]
  if q < 46 then 0 else ticks[q-46]?.getD 0

private def sweepTotal (k : Fin 3) : ℕ :=
  ∑ i ∈ range 98, sweepTicks k (i+1)

private theorem sweepTotals :
    sweepTotal 0 = 1199707 ∧ sweepTotal 1 = 4037459 ∧ sweepTotal 2 = 47150 := by
  decide +kernel

theorem sweepCaps {p : Row}
    (h : ∀ k i, i ∈ range 98 → live k i → 46 ≤ i+1 →
      p k (i+1) ≤ sweepTicks k (i+1)) :
    above p 0 ≤ 1199707 ∧ above p 1 ≤ 4037459 ∧ above p 2 ≤ 47150 := by
  have bound (k : Fin 3) : above p k ≤ sweepTotal k := by
    unfold above sweepTotal
    rw [Nat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    split_ifs with e
    · exact h k i hi e.1 e.2
    · positivity
  obtain ⟨a,b,c⟩ := sweepTotals
  constructor
  · simpa only [a, Nat.cast_ofNat] using bound 0
  constructor
  · simpa only [b, Nat.cast_ofNat] using bound 1
  · simpa only [c, Nat.cast_ofNat] using bound 2

def dateTicks (j : ℕ) : ℕ :=
  if j < 36 then 0 else
    [39501534 + 52, 20972542 + 51, 11118289 + 51, 8579348 + 51, 16184995,
     8411261, 5758921, 4434841][j-36]?.getD 0

private theorem dateTotal : ∑ j ∈ Ico 36 44, dateTicks j = 114961936 := by
  decide +kernel

theorem finalCap (p : Prices)
    (h : ∀ j ∈ Ico 36 44, below (fun k q => last p k q j) ≤ dateTicks j) :
    below (tailRow p) ≤ 114961936 := by
  have total : ∑ j ∈ Ico 36 44, below (fun k q => last p k q j) ≤ (114961936 : ℚ) := by
    have t := sum_le_sum h
    rw [← Nat.cast_sum, dateTotal, Nat.cast_ofNat] at t
    exact t
  refine le_trans (le_of_eq ?_) total
  unfold below tailRow
  rw [sum_comm (s := Ico 36 44)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s := Ico 36 44)]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : live k i ∧ i+1 < 46 <;> simp [e]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
