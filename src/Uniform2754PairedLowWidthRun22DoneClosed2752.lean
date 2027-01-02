import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun22B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun22B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 22 8 result ≤ 1599083399733989092328807 * 16^22 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 22 8 result ≤ 304543444775922198376947 * 32^22 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 22 8 result ≤ 76974485289885978483391 * 64^22 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun22B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun22B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 1) result := by
  refine layerLe (q:=22) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=22) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (part0) part3)
end WidthRun22B10
namespace WidthRun22B9
def schedule := slot WidthRun22B10.schedule 9 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 2) result :=
  stepBelow WidthRun22B10.below Profile28B9.checked WidthRun22B10.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun22B9
namespace WidthRun22B8
def schedule := slot WidthRun22B9.schedule 8 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 3) result :=
  stepBelow WidthRun22B9.below Profile28B9.at8 WidthRun22B9.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun22B8
namespace WidthRun22B7
def schedule := slot WidthRun22B8.schedule 7 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 4) result :=
  stepBelow WidthRun22B8.below Profile28B7.checked WidthRun22B8.bounded (cut_all (tm (tm (tm (part0) part1) part3) part5)) broadOK
end WidthRun22B7
namespace WidthRun22B6
def schedule := slot WidthRun22B7.schedule 6 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 5) result :=
  stepBelow WidthRun22B7.below Profile28B7.at6 WidthRun22B7.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun22B6
namespace WidthRun22B5
def schedule := slot WidthRun22B6.schedule 5 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 6) result :=
  stepBelow WidthRun22B6.below Profile28B7.at5 WidthRun22B6.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun22B5
namespace WidthRun22B4
def schedule := slot WidthRun22B5.schedule 4 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 7) result :=
  stepBelow WidthRun22B5.below Profile28B7.at4 WidthRun22B5.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun22B4
namespace WidthRun22B3
def schedule := slot WidthRun22B4.schedule 3 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 8) result :=
  stepBelow WidthRun22B4.below Profile28B7.at3 WidthRun22B4.bounded (cut_all (tm (tm (tm (tm (part0) part2) part4) part6) part8)) broadOK
end WidthRun22B3
namespace WidthRun22B2
def schedule := slot WidthRun22B3.schedule 2 offers
theorem bounded : Bounded result 22 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 22 8 9) result :=
  stepBelow WidthRun22B3.below Profile28B7.at2 WidthRun22B3.bounded (cut_all (part0)) broadOK
end WidthRun22B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun22B2
theorem replay22 : ReplayBound 22 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun22B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun22B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun22B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
