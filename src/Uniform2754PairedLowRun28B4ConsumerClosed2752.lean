import Uniform2754PairedLowRun28B4CheckedClosed2752
import Uniform2754PairedLowRun28Done

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

def schedule := slot Run28B5.schedule 4 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 7) result := by
  refine layerLe (q:=28) (D:=9) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run28B5.schedule) (by decide) Run28B5.below
    (trimLe (q:=28) (D:=9) (B:=source) Profile28B7.at4 (by decide) (by decide) (fun _ => Run28B5.bounded)) localOK broadOK
#print axioms bounded
#print axioms below

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
