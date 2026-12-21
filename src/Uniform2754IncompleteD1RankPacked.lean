import Uniform2754IncompleteD1RankNormalize
import Uniform2754IncompleteD1RankCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.RankColumn
set_option Elab.async false

def rankData (b : ℕ) := if b = 0 then packedRank0 else if b = 1 then packedRank1 else packedRank2

theorem rankDataEq (b : ℕ) (hb : b ≤ 2) (ms : List ℕ) (small : ∀ m ∈ ms, m < 16) :
    totalCost (wordCount b) (rankData b) ms = maskCost b ms := by
  have lo : 0 < wordCount b := by unfold wordCount; split_ifs <;> decide
  have hi : wordCount b ≤ 2048 := by unfold wordCount; split_ifs <;> decide
  rw [totalCostEq lo hi _ ms small,maskCost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  rw [indexedBelow,if_pos (small m hm)]
  interval_cases b <;> rfl

def packedCost (b : ℕ) (ms : List ℕ) : ℕ :=
  if b ≤ 2 ∧ ms.all (· < 16) then
    wordCount b ^ ms.count 0 * totalCost (wordCount b) (rankData b) (trimmed ms)
  else maskCost b ms

theorem packedCostEq (b : ℕ) (ms : List ℕ) : packedCost b ms = maskCost b ms := by
  rw [packedCost]
  split
  · rename_i h
    rw [rankDataEq b h.1,←trimCost]
    intro m hm
    have p : (trimmed ms).Perm (ms.filter (· != 0)) := List.mergeSort_perm _ _
    exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.mem_filter.mp (p.mem_iff.mp hm)).1)
  rfl

#print axioms packedCostEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
