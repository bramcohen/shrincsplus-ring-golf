import Alias29ContactsPairRankEntry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

def after (i : Fin 4) : List ℕ :=
  match i.val with
  | 0 => [1,2,3,4]
  | 1 => [2,3,4]
  | 2 => [3,4]
  | _ => [4]

theorem afterStreaks : ∀ i : Fin 4, streaks (i.val+1)=after i := by decide
theorem validAfter : ∀ i : Fin 4, ∀ j ∈ after i, i.val<j ∧ j≤4 := by decide

variable (b : ℕ) (v : Bool) (t : Quad) (R : ℕ)
def offAmount (i : Fin 4) :=
  feeVisitor b t i + (feeSender b v t i + ((after i).map (feeJoin b t R i)).sum)
theorem offAmountEq (h : ∀ j,t j≤cap b+1) (i : Fin 4) :
    slotDigits b v t R i = offAmount b v t R i := by
  rw [slotDigits,slotItems,List.map_map]
  change ((inRuns i.val).map (slotFee b v t R i)).sum = _ 
  rw [inRuns,afterStreaks,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
    visitor _ _ _ _ _ h,sender _ _ _ _ _ h,offAmount]
  congr 2
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j w
  exact joinFee b v t R i j (validAfter i j w).1 (validAfter i j w).2 h
#print axioms offAmountEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
