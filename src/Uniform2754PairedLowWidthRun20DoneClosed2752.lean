import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun20B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun20B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 20 8 result ≤ 566437163820129619955500 * 16^20 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 20 8 result ≤ 112941064988399826446073 * 32^20 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 20 8 result ≤ 28800669652783350977961 * 64^20 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun20B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun20B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 1) result := by
  refine layerLe (q:=20) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=20) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (part0) part4)
end WidthRun20B10
namespace WidthRun20B9
def schedule := slot WidthRun20B10.schedule 9 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 2) result :=
  stepBelow WidthRun20B10.below Profile28B9.checked WidthRun20B10.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun20B9
namespace WidthRun20B8
def schedule := slot WidthRun20B9.schedule 8 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 3) result :=
  stepBelow WidthRun20B9.below Profile28B9.at8 WidthRun20B9.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun20B8
namespace WidthRun20B7
def schedule := slot WidthRun20B8.schedule 7 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 4) result :=
  stepBelow WidthRun20B8.below Profile28B7.checked WidthRun20B8.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun20B7
namespace WidthRun20B6
def schedule := slot WidthRun20B7.schedule 6 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 5) result :=
  stepBelow WidthRun20B7.below Profile28B7.at6 WidthRun20B7.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun20B6
namespace WidthRun20B5
def schedule := slot WidthRun20B6.schedule 5 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 6) result :=
  stepBelow WidthRun20B6.below Profile28B7.at5 WidthRun20B6.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun20B5
namespace WidthRun20B4
def schedule := slot WidthRun20B5.schedule 4 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 7) result :=
  stepBelow WidthRun20B5.below Profile28B7.at4 WidthRun20B5.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun20B4
namespace WidthRun20B3
def schedule := slot WidthRun20B4.schedule 3 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 8) result :=
  stepBelow WidthRun20B4.below Profile28B7.at3 WidthRun20B4.bounded (cut_all (tm (tm (tm (part0) part2) part5) part8)) broadOK
end WidthRun20B3
namespace WidthRun20B2
def schedule := slot WidthRun20B3.schedule 2 offers
theorem bounded : Bounded result 20 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 20 8 9) result :=
  stepBelow WidthRun20B3.below Profile28B7.at2 WidthRun20B3.bounded (cut_all (part0)) broadOK
end WidthRun20B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun20B2
theorem replay20 : ReplayBound 20 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun20B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun20B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun20B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay20
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
