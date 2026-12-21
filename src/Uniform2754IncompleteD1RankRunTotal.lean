import Uniform2754IncompleteD1RankRunData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.RankColumn
set_option Elab.async false

def runTotal (b : ℕ) (ms : List ℕ) :=
  if b = 0 then runCost runCount0 runData0 ms else
  if b = 1 then runCost runCount1 runData1 ms else
  runCost runCount2 runData2 ms

theorem runTotalEq {b : ℕ} (hb : b ≤ 2) (ms : List ℕ) :
    runTotal b ms = totalCost (wordCount b) (rankData b) ms := by
  interval_cases b
  · exact runCostEq runDataEq0 (by decide) (by decide) ms
  · exact runCostEq runDataEq1 (by decide) (by decide) ms
  · exact runCostEq runDataEq2 (by decide) (by decide) ms

def encodeMasks (ms : List ℕ) := ms.foldr (fun a x => a+16*x) 0

def decodeMasks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => if x = 0 then [] else x%16 :: decodeMasks n (x/16)

def evalKey (b key : ℕ) := runTotal b (decodeMasks 8 key)

#print axioms runTotalEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
