import Uniform2754IncompleteD1ProbeDot
import Uniform2754IncompleteD1ProbeUnion
import Uniform2754IncompleteD1SparseShift

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (sparseShift sparseShiftEq shiftDot foldNatSum)
set_option Elab.async false

def probeShortRate (r : Row) (t k h a : ℕ) (test : Check) (m : Marks) (i : ℕ) :=
  if i < 2 ∧ (test = .old → h = a) then
    a.choose h * probePrice r (t+1) i (m.update k (2^(t%4)) test)
  else routeProbe r t k h test m i

theorem probeShortRateEq (r : Row) (t k h a : ℕ) (test : Check) (m : Marks) (i : ℕ)
    (len : m.active.length = a) :
    probeShortRate r t k h a test m i = routeProbe r t k h test m i := by
  rw [probeShortRate]
  split
  next yes =>
    rw [routeGeneric r t k h test m (by rw [len]; exact yes.2) i yes.1,
      partitionCount,len]
  rfl

def sparseProbe (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ) :=
  let ms := maskDict (t%4) a
  sparseShift w cols ms.length x (fun l => probeShortRate r t k h a test (ms.getD l {}) i)

theorem sparseProbeEq (r : Row) (t k h a : ℕ) (test : Check) (w cols x i : ℕ)
    (ha : a ≤ activeLimit (t%4)) :
    sparseProbe r t k h a test w cols x i = probeDot r t k h a test w cols x i := by
  simp only [sparseProbe,sparseShiftEq,probeDot,shiftDot,foldNatSum]
  apply sum_congr rfl
  intro l hl
  rw [probeShortRateEq _ _ _ _ _ _ _ _ (dictLength (Nat.mod_lt _ (by decide)) ha (mem_range.mp hl))]

#print axioms sparseProbeEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
