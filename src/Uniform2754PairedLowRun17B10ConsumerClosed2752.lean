import Uniform2754PairedLowRun17B10CheckedClosed2752
import Uniform2754PairedLowCompactEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowProfile17B9OK

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 17 8 1) result := by
  refine layerLe (q:=17) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (stageLe (q:=17) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) localOK broadOK
#print axioms bounded
#print axioms below

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
