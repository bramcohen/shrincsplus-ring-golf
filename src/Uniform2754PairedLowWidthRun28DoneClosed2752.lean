import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun28B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 28 9 result ≤ 27781366232334212577332587 * 16^28 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 28 9 result ≤ 4375535129671579929686071 * 32^28 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 28 9 result ≤ 1067607806413527155889053 * 64^28 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun28B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 1) result := by
  refine layerLe (q:=28) (D:=9) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=28) (D:=9) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (tm (part0) part2) part6)
end WidthRun28B10
namespace WidthRun28B9
def schedule := slot WidthRun28B10.schedule 9 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 2) result :=
  stepBelow WidthRun28B10.below Profile28B9.checked WidthRun28B10.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun28B9
namespace WidthRun28B8
def schedule := slot WidthRun28B9.schedule 8 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 3) result :=
  stepBelow WidthRun28B9.below Profile28B9.at8 WidthRun28B9.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun28B8
namespace WidthRun28B7
def schedule := slot WidthRun28B8.schedule 7 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 4) result :=
  stepBelow WidthRun28B8.below Profile28B7.checked WidthRun28B8.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part6) part8)) broadOK
end WidthRun28B7
namespace WidthRun28B6
def schedule := slot WidthRun28B7.schedule 6 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 5) result :=
  stepBelow WidthRun28B7.below Profile28B7.at6 WidthRun28B7.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun28B6
namespace WidthRun28B5
def schedule := slot WidthRun28B6.schedule 5 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 6) result :=
  stepBelow WidthRun28B6.below Profile28B7.at5 WidthRun28B6.bounded (cut_all (tm (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7) part8)) broadOK
end WidthRun28B5
namespace WidthRun28B4
def schedule := slot WidthRun28B5.schedule 4 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 7) result :=
  stepBelow WidthRun28B5.below Profile28B7.at4 WidthRun28B5.bounded (cut_all (tm (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7) part8)) broadOK
end WidthRun28B4
namespace WidthRun28B3
def schedule := slot WidthRun28B4.schedule 3 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 8) result :=
  stepBelow WidthRun28B4.below Profile28B7.at3 WidthRun28B4.bounded (cut_all (tm (tm (tm (tm (part0) part2) part4) part6) part8)) broadOK
end WidthRun28B3
namespace WidthRun28B2
def schedule := slot WidthRun28B3.schedule 2 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 28 9 9) result :=
  stepBelow WidthRun28B3.below Profile28B7.at2 WidthRun28B3.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun28B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2
theorem replay28 : ReplayBound 28 := by
  refine ⟨9,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun28B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
