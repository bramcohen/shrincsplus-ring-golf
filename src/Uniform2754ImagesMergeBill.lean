import Uniform2754ImagesMergeWork
import Uniform2754ImagesRegionRoot
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
variable (h : Table) (w : Width) (p : Place) (x : Bases) (r : Request)
def searchReads (n : ℕ) :=
  let xs := levels w
  let l := directList w p x h xs 0
  let u := directList w p x h xs 1
  let k := drawsNeeded 7 n l u
  loadTree h w p x xs 0 ((k+1)/2) ++ loadTree h w p x xs 1 (k/2) ++
    (mergedPairs 7 722181 n l u).map (upperKey p .offer)

theorem searchPaid (n : ℕ) :
    (searchReads h w p x n).length ≤ rootDemand w p x h n + n := by
  let xs := levels w
  let l := directList w p x h xs 0
  let u := directList w p x h xs 1
  let k := drawsNeeded 7 n l u
  have a := paidTree h w p x xs 0 ((k+1)/2)
  have b := paidTree h w p x xs 1 (k/2)
  simp only [searchReads,rootDemand,List.length_append,List.length_map]
  rw [mergedCorrect,List.length_take]
  unfold k l u xs at a b
  omega

theorem readsBilled (x : Table → Bases) (r : Table → Request) :
    (searchReads h w p (x h) (physicalOutcome w p (x h) (r h) h).1).length ≤
      (chargeAt w p x r h).work := by
  rw [chargeAt,meterExact,(sameSearch w p (x h) (r h) h).2]
  exact searchPaid ..
#print axioms readsBilled
end
end Uniform2754.Calls.Wire.Opening
