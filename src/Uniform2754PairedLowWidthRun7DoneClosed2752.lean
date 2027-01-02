import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun7B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 7 8 result ≤ 40926278667237361655 * 16^7 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 7 8 result ≤ 9868594418877929369 * 32^7 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 7 8 result ≤ 2754030940138199445 * 64^7 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun7B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 1) result := by
  refine layerLe (q:=7) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=7) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (part0)
end WidthRun7B10
namespace WidthRun7B9
def schedule := slot WidthRun7B10.schedule 9 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 2) result :=
  stepBelow WidthRun7B10.below Profile17B9.checked WidthRun7B10.bounded (cut_all (part0)) broadOK
end WidthRun7B9
namespace WidthRun7B8
def schedule := slot WidthRun7B9.schedule 8 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 3) result :=
  stepBelow WidthRun7B9.below Profile17B9.at8 WidthRun7B9.bounded (cut_all (part0)) broadOK
end WidthRun7B8
namespace WidthRun7B7
def schedule := slot WidthRun7B8.schedule 7 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 4) result :=
  stepBelow WidthRun7B8.below Profile17B7.checked WidthRun7B8.bounded (cut_all (part0)) broadOK
end WidthRun7B7
namespace WidthRun7B6
def schedule := slot WidthRun7B7.schedule 6 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 5) result :=
  stepBelow WidthRun7B7.below Profile17B7.at6 WidthRun7B7.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun7B6
namespace WidthRun7B5
def schedule := slot WidthRun7B6.schedule 5 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 6) result :=
  stepBelow WidthRun7B6.below Profile17B7.at5 WidthRun7B6.bounded (cut_all (tm (part0) part3)) broadOK
end WidthRun7B5
namespace WidthRun7B4
def schedule := slot WidthRun7B5.schedule 4 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 7) result :=
  stepBelow WidthRun7B5.below Profile17B7.at4 WidthRun7B5.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun7B4
namespace WidthRun7B3
def schedule := slot WidthRun7B4.schedule 3 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 8) result :=
  stepBelow WidthRun7B4.below Profile17B7.at3 WidthRun7B4.bounded (cut_all (tm (part0) part5)) broadOK
end WidthRun7B3
namespace WidthRun7B2
def schedule := slot WidthRun7B3.schedule 2 offers
theorem bounded : Bounded result 7 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 7 8 9) result :=
  stepBelow WidthRun7B3.below Profile17B7.at2 WidthRun7B3.bounded (cut_all (part0)) broadOK
end WidthRun7B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun7B2
theorem replay7 : ReplayBound 7 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun7B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun7B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun7B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay7
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
