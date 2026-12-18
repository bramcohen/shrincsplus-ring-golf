import Uniform2754ImagesBudget
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases)
variable (h : Draw)
def rootDemand (a : Table) (t : ℕ) :=
  let xs := levels w
  let τ := drawsNeeded 7 t (directList w p x a xs 0) (directList w p x a xs 1)
  τ + demands w p x a xs 0 ((τ+1)/2) + demands w p x a xs 1 (τ/2)

private theorem moveCost {s : Shp} {D : Cell → Prop} (eq : s = shape w)
    (a : Reader Cell Ans (Indexed s) D) (k t : ℕ) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (shape w) k t ((retarget eq a).get h).1 =
      Weighted.work merkleNodeOf rsd Owner.ftsWeight s k t (a.get h).1 := by
  subst s
  rfl

theorem rootCost (e : ¬exception w p x h) (t : ℕ) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (shape w) (limits w).length t (tape w p x h).1 =
      rootDemand w p x (packets h) t := by
  have j := (sizes w).2
  have ht : (limits w).length = (levels w).length + 2 + 1 := by cases w <;> decide
  refine (moveCost w h (whole_eq w) (sampleAll w p x) _ _).trans ?_
  simp only [sampleAll,branch_eq,whole,ht]
  erw [nodeCharge (s:=tree w (levels w)) 7 722181 _ _ ((levels w).length+2) t (by omega)]
  rw [listsEqual w p x h e _ 0 _ _ (by omega),listsEqual w p x h e _ 1 _ _ (by omega)]
  dsimp only
  rw [listCost w p x h e _ 0 _ _ (by omega),listCost w p x h e _ 1 _ _ (by omega)]
  rfl

def used (r : Request) (a : Table) :=
  let n := (physicalOutcome w p x r a).1
  rootDemand w p x a n + n

theorem exactCharge (e : ¬exception w p x h) (r : Request) :
    (examined w p x r h).work = used w p x r (packets h) := by
  simp only [examined,prefixVisit,Visit.work,indices_len,scanTrace,emitted]
  rw [rootCost w p x h e,identical w p x r h e]
  rfl
#print axioms rootCost
#print axioms exactCharge
end
end Uniform2754.Calls.Wire.Opening
