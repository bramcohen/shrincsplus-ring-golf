import Uniform2754IncompleteD1MaskApply
import Uniform2754IncompleteD1RouteSort
import Uniform2754IncompleteD1RankAmount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def closedMarks (phase k : ℕ) (check : Check) (m : Marks) :=
  let x := m.update (min k 4) (2^phase) check
  routeSort (x.active ++ x.retired)

def maskRate (date t : ℕ) (last : Bool) (k : ℕ) (check : Check) (m : Marks) :=
  indexedQuote (date/4) (if last then 2^(date%4) else 0)
    (closedMarks (t%4) k check m)

theorem maskRateEq (date t : ℕ) (last : Bool) (k : ℕ) (check : Check) (m : Marks) :
    maskRate date t last k check m =
      let x := m.update k (2^(t%4)) check
      indexedQuote (date/4) (if last then 2^(date%4) else 0)
        (x.active ++ x.retired).mergeSort := by
  rw [maskRate,closedMarks,updateBucket m k]
  simp only [routeSortEq]

#print axioms maskRateEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
