import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun11B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun11B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 11 8 result ≤ 1829151520226718329433 * 16^11 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 11 8 result ≤ 415341579790836685594 * 32^11 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 11 8 result ≤ 110819360133013704746 * 64^11 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun11B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun11B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 1) result := by
  refine layerLe (q:=11) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=11) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (part0)
end WidthRun11B10
namespace WidthRun11B9
def schedule := slot WidthRun11B10.schedule 9 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 2) result :=
  stepBelow WidthRun11B10.below Profile17B9.checked WidthRun11B10.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun11B9
namespace WidthRun11B8
def schedule := slot WidthRun11B9.schedule 8 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 3) result :=
  stepBelow WidthRun11B9.below Profile17B9.at8 WidthRun11B9.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun11B8
namespace WidthRun11B7
def schedule := slot WidthRun11B8.schedule 7 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 4) result :=
  stepBelow WidthRun11B8.below Profile17B7.checked WidthRun11B8.bounded (cut_all (tm (part0) part3)) broadOK
end WidthRun11B7
namespace WidthRun11B6
def schedule := slot WidthRun11B7.schedule 6 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 5) result :=
  stepBelow WidthRun11B7.below Profile17B7.at6 WidthRun11B7.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun11B6
namespace WidthRun11B5
def schedule := slot WidthRun11B6.schedule 5 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 6) result :=
  stepBelow WidthRun11B6.below Profile17B7.at5 WidthRun11B6.bounded (cut_all (tm (tm (part0) part2) part5)) broadOK
end WidthRun11B5
namespace WidthRun11B4
def schedule := slot WidthRun11B5.schedule 4 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 7) result :=
  stepBelow WidthRun11B5.below Profile17B7.at4 WidthRun11B5.bounded (cut_all (tm (tm (part0) part2) part5)) broadOK
end WidthRun11B4
namespace WidthRun11B3
def schedule := slot WidthRun11B4.schedule 3 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 8) result :=
  stepBelow WidthRun11B4.below Profile17B7.at3 WidthRun11B4.bounded (cut_all (tm (part0) part3)) broadOK
end WidthRun11B3
namespace WidthRun11B2
def schedule := slot WidthRun11B3.schedule 2 offers
theorem bounded : Bounded result 11 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 11 8 9) result :=
  stepBelow WidthRun11B3.below Profile17B7.at2 WidthRun11B3.bounded (cut_all (part0)) broadOK
end WidthRun11B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun11B2
theorem replay11 : ReplayBound 11 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun11B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun11B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun11B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay11
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
