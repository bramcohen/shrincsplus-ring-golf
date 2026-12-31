import Uniform2754OrdinaryHistoryTriple
import Alias29ContactsDrawAll
import Alias29ContactsGuardOnly
import Alias29ContactsScale
import Uniform2754OutsideTripleResidualSplit
import Uniform2754FinalBalance21
import Uniform2754OutsideTripleResidualGate
import Uniform2754FinalOccurrence21
import Uniform2754OutsideTripleReturnCoarse
import Uniform2754OutsideTripleCalendar
import Uniform2754OutsideTripleTotals
import Uniform2754OrdinaryHistoryCarrier
import Uniform2754OrdinaryHistoryProbe
import Uniform2754OrdinaryHistoryPositive
import Uniform2754OutsideTripleMajorGrid
import Uniform2754OutsideTripleMajorOther
import Uniform2754OutsideTripleSparsePoint
import Uniform2754OutsideTripleTensorAssignment
import Uniform2754OutsideTripleTensor
import Uniform2754OutsideTripleMajorGate
import Uniform2754OutsideTripleHistoricalGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Contacts Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
def active (j : Fin 44) (k : Fin 3) (i : Fin 28) :=
 inRange j ∧ 5 ≤ k.val+j.val ∧ 4 ≤ i.val+1
theorem inactive {j : Fin 44} {k : Fin 3} {i : Fin 28} (h : ¬ active j k i) :
  ordered j k i = 0 := by
 by_cases e : i.val+1=3
 · have eq : i=2 := by apply Fin.ext; change i.val=2; omega
   rw [eq]
   exact (Major.tripleZero j k).2
 rw [ordered_eq,orderedRoutes]
 split
 · rw [if_neg (fun u => h ⟨u.1,u.2,by omega⟩)]
 rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
