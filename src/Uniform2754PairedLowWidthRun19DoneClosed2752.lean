import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun19B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 19 8 result ≤ 330007429150988624473691 * 16^19 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 19 8 result ≤ 67107273569471554996336 * 32^19 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 19 8 result ≤ 17187106248018010795218 * 64^19 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun19B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 1) result := by
  refine layerLe (q:=19) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=19) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (part0) part4)
end WidthRun19B10
namespace WidthRun19B9
def schedule := slot WidthRun19B10.schedule 9 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 2) result :=
  stepBelow WidthRun19B10.below Profile28B9.checked WidthRun19B10.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun19B9
namespace WidthRun19B8
def schedule := slot WidthRun19B9.schedule 8 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 3) result :=
  stepBelow WidthRun19B9.below Profile28B9.at8 WidthRun19B9.bounded (cut_all (tm (tm (part0) part2) part5)) broadOK
end WidthRun19B8
namespace WidthRun19B7
def schedule := slot WidthRun19B8.schedule 7 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 4) result :=
  stepBelow WidthRun19B8.below Profile28B7.checked WidthRun19B8.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun19B7
namespace WidthRun19B6
def schedule := slot WidthRun19B7.schedule 6 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 5) result :=
  stepBelow WidthRun19B7.below Profile28B7.at6 WidthRun19B7.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun19B6
namespace WidthRun19B5
def schedule := slot WidthRun19B6.schedule 5 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 6) result :=
  stepBelow WidthRun19B6.below Profile28B7.at5 WidthRun19B6.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun19B5
namespace WidthRun19B4
def schedule := slot WidthRun19B5.schedule 4 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 7) result :=
  stepBelow WidthRun19B5.below Profile28B7.at4 WidthRun19B5.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part6) part8)) broadOK
end WidthRun19B4
namespace WidthRun19B3
def schedule := slot WidthRun19B4.schedule 3 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 8) result :=
  stepBelow WidthRun19B4.below Profile28B7.at3 WidthRun19B4.bounded (cut_all (tm (tm (tm (part0) part2) part5) part8)) broadOK
end WidthRun19B3
namespace WidthRun19B2
def schedule := slot WidthRun19B3.schedule 2 offers
theorem bounded : Bounded result 19 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 19 8 9) result :=
  stepBelow WidthRun19B3.below Profile28B7.at2 WidthRun19B3.bounded (cut_all (part0)) broadOK
end WidthRun19B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun19B2
theorem replay19 : ReplayBound 19 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun19B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun19B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun19B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay19
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
