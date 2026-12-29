import Uniform2752LargePortExit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Original prices before the exit change

From the repository root, run
`python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeDeepFull.py --full | python3 -IB generators/large_original_caps.py`.
The columns are successive differences of the cumulative prices, ordered
by width and then by load from 29 to 45. The two totals below are proved
independently of the physical and directed endpoint comparisons.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section

def firstOriginal (k : Fin 3) (q : ℕ) : ℕ :=
  let prices : List ℕ :=
    if k = 0 then [71332751, 46070240, 34115674, 21874593, 12704454, 8170520, 5349958, 3463406, 2281939, 1557300, 1173936, 940076, 826999, 890656, 517565, 262264, 143241]
    else if k = 1 then [48351916, 34802453, 25667309, 19023690, 12331154, 8825387, 6439088, 4638071, 3410501, 2590070, 2171587, 1927260, 1899545, 2320605, 1433958, 805113, 489313]
    else [460930, 331583, 246627, 178091, 116115, 83433, 61575, 44592, 33284, 25299, 21469, 18950, 18776, 23013, 13596, 7821, 4893]
  if q < 29 then 0 else prices.getD (q-29) 0

def middleOriginal (k : Fin 3) (q : ℕ) : ℕ :=
  let prices : List ℕ :=
    if k = 0 then [2380069, 1385769, 852558, 464526, 230906, 118692, 61549, 30405, 14242, 6610, 3167, 1496, 740, 373, 172, 93, 46]
    else if k = 1 then [1397158, 902078, 589486, 363553, 199275, 113308, 64827, 35278, 18194, 9307, 4924, 2569, 1400, 772, 391, 233, 127]
    else [12063, 7810, 5151, 3129, 1727, 986, 569, 312, 163, 84, 45, 24, 13, 8, 4, 3, 2]
  if q < 29 then 0 else prices.getD (q-29) 0

private theorem original_le (t : Fin 3 → ℕ → ℕ) :
    below (fun k q => (t k q : ℚ)) ≤ (↑(∑ k : Fin 3, ∑ i ∈ range 98, t k (i+1)) : ℚ) := by
  unfold below
  rw [Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

theorem firstOriginal_sum : below (fun k q => (firstOriginal k q : ℚ)) ≤ 390492639 := by
  have h : ∑ k : Fin 3, ∑ i ∈ range 98, firstOriginal k (i+1) = 390492639 := by decide +kernel
  simpa only [h, Nat.cast_ofNat] using original_le firstOriginal

theorem middleOriginal_sum : below (fun k q => (middleOriginal k q : ℚ)) ≤ 9286386 := by
  have h : ∑ k : Fin 3, ∑ i ∈ range 98, middleOriginal k (i+1) = 9286386 := by decide +kernel
  simpa only [h, Nat.cast_ofNat] using original_le middleOriginal

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
