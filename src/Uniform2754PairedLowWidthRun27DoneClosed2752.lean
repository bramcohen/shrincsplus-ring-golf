import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowWidthRun27B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
set_option maxRecDepth 66000
set_option maxHeartbeats 450000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 27 9 result ≤ 17587511640728945981153377 * 16^27 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 27 9 result ≤ 2879046777733278586519100 * 32^27 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 27 9 result ≤ 707702512419456595576260 * 64^27 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun27B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 1) result := by
  refine layerLe (q:=27) (D:=9) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=27) (D:=9) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (tm (tm (part0) part2) part6)
end WidthRun27B10
namespace WidthRun27B9
def schedule := slot WidthRun27B10.schedule 9 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 2) result :=
  stepBelow WidthRun27B10.below Profile28B9.checked WidthRun27B10.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun27B9
namespace WidthRun27B8
def schedule := slot WidthRun27B9.schedule 8 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 3) result :=
  stepBelow WidthRun27B9.below Profile28B9.at8 WidthRun27B9.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun27B8
namespace WidthRun27B7
def schedule := slot WidthRun27B8.schedule 7 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 4) result :=
  stepBelow WidthRun27B8.below Profile28B7.checked WidthRun27B8.bounded (cut_all (tm (tm (tm (tm (part0) part1) part2) part4) part6)) broadOK
end WidthRun27B7
namespace WidthRun27B6
def schedule := slot WidthRun27B7.schedule 6 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 5) result :=
  stepBelow WidthRun27B7.below Profile28B7.at6 WidthRun27B7.bounded (cut_all (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part7)) broadOK
end WidthRun27B6
namespace WidthRun27B5
def schedule := slot WidthRun27B6.schedule 5 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 6) result :=
  stepBelow WidthRun27B6.below Profile28B7.at5 WidthRun27B6.bounded (cut_all (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7)) broadOK
end WidthRun27B5
namespace WidthRun27B4
def schedule := slot WidthRun27B5.schedule 4 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 7) result :=
  stepBelow WidthRun27B5.below Profile28B7.at4 WidthRun27B5.bounded (cut_all (tm (tm (tm (tm (tm (tm (tm (part0) part1) part2) part4) part5) part6) part7) part8)) broadOK
end WidthRun27B4
namespace WidthRun27B3
def schedule := slot WidthRun27B4.schedule 3 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 8) result :=
  stepBelow WidthRun27B4.below Profile28B7.at3 WidthRun27B4.bounded (cut_all (tm (tm (tm (tm (part0) part2) part4) part6) part8)) broadOK
end WidthRun27B3
namespace WidthRun27B2
def schedule := slot WidthRun27B3.schedule 2 offers
theorem bounded : Bounded result 27 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 27 9 9) result :=
  stepBelow WidthRun27B3.below Profile28B7.at2 WidthRun27B3.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun27B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun27B2
theorem replay27 : ReplayBound 27 := by
  refine ⟨9,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun27B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun27B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun27B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay27
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
