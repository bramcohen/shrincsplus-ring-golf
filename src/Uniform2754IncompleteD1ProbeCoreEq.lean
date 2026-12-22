import Uniform2754IncompleteD1ProbeCore
import Uniform2754IncompleteD1ProbeSelect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem fastProbeEq (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ) :
    fastProbe r t k h a test w cols x i = sparseProbe r t k h a test w cols x i := by
  simp only [fastProbe,sparseProbe,fastProbePrice,probeShortRate,routeProbe,pullPrice,routeSortedEq]

theorem fastProbeDot (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ)
    (ha : a ≤ activeLimit (t%4)) :
    fastProbe r t k h a test w cols x i = probeDot r t k h a test w cols x i := by
  rw [fastProbeEq,sparseProbeEq _ _ _ _ _ _ _ _ _ _ ha]

#print axioms fastProbeDot
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
