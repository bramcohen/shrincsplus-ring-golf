import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun9B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 9 8 result ≤ 325946827647861056077 * 16^9 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 9 8 result ≤ 75965713743600042149 * 32^9 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 9 8 result ≤ 20630613142305512681 * 64^9 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun9B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 1) result := by
  refine layerLe (q:=9) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=9) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (part0)
end WidthRun9B10
namespace WidthRun9B9
def schedule := slot WidthRun9B10.schedule 9 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 2) result :=
  stepBelow WidthRun9B10.below Profile17B9.checked WidthRun9B10.bounded (cut_all (part0)) broadOK
end WidthRun9B9
namespace WidthRun9B8
def schedule := slot WidthRun9B9.schedule 8 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 3) result :=
  stepBelow WidthRun9B9.below Profile17B9.at8 WidthRun9B9.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun9B8
namespace WidthRun9B7
def schedule := slot WidthRun9B8.schedule 7 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 4) result :=
  stepBelow WidthRun9B8.below Profile17B7.checked WidthRun9B8.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun9B7
namespace WidthRun9B6
def schedule := slot WidthRun9B7.schedule 6 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 5) result :=
  stepBelow WidthRun9B7.below Profile17B7.at6 WidthRun9B7.bounded (cut_all (tm (part0) part3)) broadOK
end WidthRun9B6
namespace WidthRun9B5
def schedule := slot WidthRun9B6.schedule 5 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 6) result :=
  stepBelow WidthRun9B6.below Profile17B7.at5 WidthRun9B6.bounded (cut_all (tm (part0) part2)) broadOK
end WidthRun9B5
namespace WidthRun9B4
def schedule := slot WidthRun9B5.schedule 4 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 7) result :=
  stepBelow WidthRun9B5.below Profile17B7.at4 WidthRun9B5.bounded (cut_all (tm (part0) part2)) broadOK
end WidthRun9B4
namespace WidthRun9B3
def schedule := slot WidthRun9B4.schedule 3 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 8) result :=
  stepBelow WidthRun9B4.below Profile17B7.at3 WidthRun9B4.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun9B3
namespace WidthRun9B2
def schedule := slot WidthRun9B3.schedule 2 offers
theorem bounded : Bounded result 9 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 9 8 9) result :=
  stepBelow WidthRun9B3.below Profile17B7.at2 WidthRun9B3.bounded (cut_all (part0)) broadOK
end WidthRun9B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun9B2
theorem replay9 : ReplayBound 9 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun9B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun9B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun9B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay9
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
