import Uniform2754IncompleteD1ProbeRow
import Uniform2754IncompleteD1SparseShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (sparseShift)
set_option Elab.async false

def fastProbePrice (r : Row) (t k h a : ℕ) (test : Check) (m : Marks) (i : ℕ) :=
  if i < 2 ∧ (test = .old → h = a) then
    a.choose h * probePrice r (t+1) i (m.update k (2^(t%4)) test)
  else
    ((maskRoutes (t%4) (min k 4) h test m).map
      (fun z => probePrice r (t+1) i (routeSorted z))).sum

def fastProbe (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ) :=
  let ms := maskDict (t%4) a
  sparseShift w cols ms.length x (fun l => fastProbePrice r t k h a test (ms.getD l {}) i)

theorem fastProbeOld (r : Row) (t k h a : ℕ) (test : Check) (m : Marks) (i : ℕ)
    (hi : 2 ≤ i) :
    fastProbePrice r t k h a test m i =
      ((maskRoutes (t%4) (min k 4) h test m).map
        (fun z => probePrice r (t+1) i z.sort)).sum := by
  simp only [fastProbePrice,if_neg (by omega : ¬ (i < 2 ∧ (test = .old → h = a))),routeSortedEq]

#print axioms fastProbeOld
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
