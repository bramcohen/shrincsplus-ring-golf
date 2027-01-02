import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun26B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 26 9 result ≤ 11063234639598400984553195 * 16^26 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 26 9 result ≤ 1876747877594391814725860 * 32^26 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 26 9 result ≤ 464378379576858773585072 * 64^26 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun26B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 1) result := by
  refine layerLe (q:=26) (D:=9) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=26) (D:=9) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (tm (part0) part2) part6)
end WidthRun26B10
namespace WidthRun26B9
def schedule := slot WidthRun26B10.schedule 9 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 2) result :=
  stepBelow WidthRun26B10.below Profile28B9.checked WidthRun26B10.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun26B9
namespace WidthRun26B8
def schedule := slot WidthRun26B9.schedule 8 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 3) result :=
  stepBelow WidthRun26B9.below Profile28B9.at8 WidthRun26B9.bounded (cut_all (tm (tm (tm (part0) part1) part3) part5)) broadOK
end WidthRun26B8
namespace WidthRun26B7
def schedule := slot WidthRun26B8.schedule 7 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 4) result :=
  stepBelow WidthRun26B8.below Profile28B7.checked WidthRun26B8.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun26B7
namespace WidthRun26B6
def schedule := slot WidthRun26B7.schedule 6 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 5) result :=
  stepBelow WidthRun26B7.below Profile28B7.at6 WidthRun26B7.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun26B6
namespace WidthRun26B5
def schedule := slot WidthRun26B6.schedule 5 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 6) result :=
  stepBelow WidthRun26B6.below Profile28B7.at5 WidthRun26B6.bounded (cut_all (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7)) broadOK
end WidthRun26B5
namespace WidthRun26B4
def schedule := slot WidthRun26B5.schedule 4 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 7) result :=
  stepBelow WidthRun26B5.below Profile28B7.at4 WidthRun26B5.bounded (cut_all (tm (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7) part8)) broadOK
end WidthRun26B4
namespace WidthRun26B3
def schedule := slot WidthRun26B4.schedule 3 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 8) result :=
  stepBelow WidthRun26B4.below Profile28B7.at3 WidthRun26B4.bounded (cut_all (tm (tm (tm (tm (part0) part2) part4) part6) part8)) broadOK
end WidthRun26B3
namespace WidthRun26B2
def schedule := slot WidthRun26B3.schedule 2 offers
theorem bounded : Bounded result 26 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 26 9 9) result :=
  stepBelow WidthRun26B3.below Profile28B7.at2 WidthRun26B3.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun26B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun26B2
theorem replay26 : ReplayBound 26 := by
  refine ⟨9,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun26B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun26B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun26B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay26
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
