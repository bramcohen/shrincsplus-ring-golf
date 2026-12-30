import HeavyRankRuns2752
import Uniform2754IncompleteD1RankNormalize

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LastRank
open LoadFamily
open _root_.Uniform2754.SideEval.Wide.RankColumn

theorem run_eq (ms : List ℕ) (small : ∀ m ∈ ms, m < 16) :
    runCost runCount8 runData8 ms = maskCost 8 ms := by
  rw [runCostEq runDataEq8 (by decide) (by decide) ms,
    totalCostEq (by decide) (by decide) _ ms small,maskCost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rw [indexedBelowEq (List.mem_range.mp hi)]
  exact rankLookup8 i m (List.mem_range.mp hi) (small m hm)

def cost (ms : List ℕ) :=
  if ms.all (· < 16) then wordCount 8 ^ ms.count 0 * runCost runCount8 runData8 (trimmed ms)
  else maskCost 8 ms

theorem cost_eq (ms : List ℕ) : cost ms = maskCost 8 ms := by
  rw [cost]
  split
  · rename_i h
    rw [run_eq,← trimCost]
    intro m hm
    have p : (trimmed ms).Perm (ms.filter (· != 0)) := List.mergeSort_perm _ _
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_filter.mp (p.mem_iff.mp hm)).1)
  rfl

def count (fail : ℕ) (masks : List ℕ) : ℤ :=
  let required := masks.foldl (· ||| ·) 0
  let subsets := (List.range 16).filter fun d =>
    (d &&& required) == d && (d &&& fail) == 0
  (subsets.map fun d =>
    let size := ((List.range 4).filter (fun i => d.testBit i)).length
    (-1 : ℤ)^size * cost (masks.map fun m => m &&& (d ||| fail))).sum

theorem count_eq (fail : ℕ) (masks : List ℕ) :
    count fail masks = rankCount 8 fail masks := by
  rw [← fastRankEq]
  simp only [count,fastRankCount,cost_eq,maskCost,List.map_map]
  rfl

#print axioms run_eq
#print axioms cost_eq
#print axioms count_eq
end LastRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
