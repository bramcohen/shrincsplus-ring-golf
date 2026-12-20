import Uniform2754HighSourceOrderedEventOrdGuardKernel
import Uniform2754HighSourceOrderedEventOrdGuardLane
import Uniform2754HighSourceOrderedEventOrdGuardInteger

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29.FastPairs (cell)

theorem eight (f : Atoms → ℤ) :
    (∑ J, f J) = f ∅ + (f {0} + (f {1} + (f {2} + (f {0,1} +
      (f {0,2} + (f {1,2} + f {0,1,2})))))) := by
  have h : (univ : Finset Atoms) = {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} :=
    by decide +kernel
  rw [h,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]

#print axioms eight
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
