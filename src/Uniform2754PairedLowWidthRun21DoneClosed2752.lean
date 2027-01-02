import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun21B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 21 8 result ≤ 957931848783187779537242 * 16^21 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 21 8 result ≤ 186880016633323913852995 * 32^21 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 21 8 result ≤ 47439624163223409758640 * 64^21 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun21B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 1) result := by
  refine layerLe (q:=21) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (part0) part3)
end WidthRun21B10
namespace WidthRun21B9
def schedule := slot WidthRun21B10.schedule 9 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 2) result :=
  stepBelow WidthRun21B10.below Profile28B9.checked WidthRun21B10.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun21B9
namespace WidthRun21B8
def schedule := slot WidthRun21B9.schedule 8 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 3) result :=
  stepBelow WidthRun21B9.below Profile28B9.at8 WidthRun21B9.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun21B8
namespace WidthRun21B7
def schedule := slot WidthRun21B8.schedule 7 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 4) result :=
  stepBelow WidthRun21B8.below Profile28B7.checked WidthRun21B8.bounded (cut_all (tm (tm (tm (part0) part1) part3) part5)) broadOK
end WidthRun21B7
namespace WidthRun21B6
def schedule := slot WidthRun21B7.schedule 6 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 5) result :=
  stepBelow WidthRun21B7.below Profile28B7.at6 WidthRun21B7.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun21B6
namespace WidthRun21B5
def schedule := slot WidthRun21B6.schedule 5 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 6) result :=
  stepBelow WidthRun21B6.below Profile28B7.at5 WidthRun21B6.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun21B5
namespace WidthRun21B4
def schedule := slot WidthRun21B5.schedule 4 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 7) result :=
  stepBelow WidthRun21B5.below Profile28B7.at4 WidthRun21B5.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun21B4
namespace WidthRun21B3
def schedule := slot WidthRun21B4.schedule 3 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 8) result :=
  stepBelow WidthRun21B4.below Profile28B7.at3 WidthRun21B4.bounded (cut_all (tm (tm (tm (part0) part2) part4) part6)) broadOK
end WidthRun21B3
namespace WidthRun21B2
def schedule := slot WidthRun21B3.schedule 2 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 9) result :=
  stepBelow WidthRun21B3.below Profile28B7.at2 WidthRun21B3.bounded (cut_all (part0)) broadOK
end WidthRun21B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun21B2
theorem replay21 : ReplayBound 21 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun21B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun21B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun21B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay21
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
