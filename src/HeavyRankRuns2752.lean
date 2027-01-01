import HeavyRankData2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LastRank
open LoadFamily

def words8 := (List.range (wordCount 8)).map (_root_.Alias29.Alphabet.word (alphabet 8))

def columnValue (ms : List ℕ) (w : ℕ) :=
  (ms.map (fastBelow 8 w)).prod

def score8 (ms : List ℕ) := weightedSum (columnValue ms) (packWords words8)

theorem run_eq (ms : List ℕ) : score8 ms = maskCost 8 ms := by
  rw [score8,packWords_eq,words8,List.map_map,maskCost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,columnValue]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m _
  rw [fastBelowEq,indexedBelowEq (List.mem_range.mp hi)]

#print axioms run_eq
end LastRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
