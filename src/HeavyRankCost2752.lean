import HeavyRankRuns2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LastRank
open LoadFamily

def cost (ms : List ℕ) := wordCount 8 ^ ms.count 0 * score8 (trimmed ms)

theorem cost_eq (ms : List ℕ) : cost ms = maskCost 8 ms := by
  rw [cost,run_eq,← trimCost]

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

#print axioms cost_eq
#print axioms count_eq
end LastRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
