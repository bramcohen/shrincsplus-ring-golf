import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OK
import Uniform2754PairedLowProfile17B7OK
import Uniform2754PairedLowWidthRun14B2Closed2752
namespace Alias29.PairLite.Tape.P1.Compact.WidthRun14B2
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
theorem at16 : opening 16 14 8 result ≤ 16268503960072780838645 * 16^14 := by decide +kernel
#print axioms at16
theorem at32 : opening 32 14 8 result ≤ 3565191121716042243856 * 32^14 := by decide +kernel
#print axioms at32
theorem at64 : opening 64 14 8 result ≤ 933783594913294896225 * 64^14 := by decide +kernel
#print axioms at64
end Alias29.PairLite.Tape.P1.Compact.WidthRun14B2
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace WidthRun14B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 1) result := by
  refine layerLe (q:=14) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=14) (D:=8) (B:=source) Profile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  exact cut_all (part0)
end WidthRun14B10
namespace WidthRun14B9
def schedule := slot WidthRun14B10.schedule 9 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 2) result :=
  stepBelow WidthRun14B10.below Profile17B9.checked WidthRun14B10.bounded (cut_all (tm (part0) part4)) broadOK
end WidthRun14B9
namespace WidthRun14B8
def schedule := slot WidthRun14B9.schedule 8 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 3) result :=
  stepBelow WidthRun14B9.below Profile17B9.at8 WidthRun14B9.bounded (cut_all (tm (part0) part2)) broadOK
end WidthRun14B8
namespace WidthRun14B7
def schedule := slot WidthRun14B8.schedule 7 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 4) result :=
  stepBelow WidthRun14B8.below Profile17B7.checked WidthRun14B8.bounded (cut_all (tm (tm (part0) part2) part6)) broadOK
end WidthRun14B7
namespace WidthRun14B6
def schedule := slot WidthRun14B7.schedule 6 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 5) result :=
  stepBelow WidthRun14B7.below Profile17B7.at6 WidthRun14B7.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun14B6
namespace WidthRun14B5
def schedule := slot WidthRun14B6.schedule 5 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 6) result :=
  stepBelow WidthRun14B6.below Profile17B7.at5 WidthRun14B6.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun14B5
namespace WidthRun14B4
def schedule := slot WidthRun14B5.schedule 4 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 7) result :=
  stepBelow WidthRun14B5.below Profile17B7.at4 WidthRun14B5.bounded (cut_all (tm (tm (tm (part0) part1) part3) part6)) broadOK
end WidthRun14B4
namespace WidthRun14B3
def schedule := slot WidthRun14B4.schedule 3 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 8) result :=
  stepBelow WidthRun14B4.below Profile17B7.at3 WidthRun14B4.bounded (cut_all (tm (tm (part0) part2) part5)) broadOK
end WidthRun14B3
namespace WidthRun14B2
def schedule := slot WidthRun14B3.schedule 2 offers
theorem bounded : Bounded result 14 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 14 8 9) result :=
  stepBelow WidthRun14B3.below Profile17B7.at2 WidthRun14B3.bounded (cut_all (part0)) broadOK
end WidthRun14B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun14B2
theorem replay14 : ReplayBound 14 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.WidthRun14B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun14B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.WidthRun14B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay14
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
