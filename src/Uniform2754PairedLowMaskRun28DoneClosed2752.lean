import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OKClosed2752
import Uniform2754PairedLowProfile28B7OKClosed2752
import Uniform2754PairedLowMaskRun28B2OpenClosed2752
import Uniform2754PairedLowMaskRun28B10X0Closed2752
import Uniform2754PairedLowMaskRun28B10X2Closed2752
import Uniform2754PairedLowMaskRun28B10X6Closed2752
import Uniform2754PairedLowMaskRun28B9X0Closed2752
import Uniform2754PairedLowMaskRun28B9X1Closed2752
import Uniform2754PairedLowMaskRun28B9X3Closed2752
import Uniform2754PairedLowMaskRun28B9X6Closed2752
import Uniform2754PairedLowMaskRun28B8X0Closed2752
import Uniform2754PairedLowMaskRun28B8X1Closed2752
import Uniform2754PairedLowMaskRun28B8X2Closed2752
import Uniform2754PairedLowMaskRun28B8X4Closed2752
import Uniform2754PairedLowMaskRun28B8X6Closed2752
import Uniform2754PairedLowMaskRun28B7X0Closed2752
import Uniform2754PairedLowMaskRun28B7X1Closed2752
import Uniform2754PairedLowMaskRun28B7X2Closed2752
import Uniform2754PairedLowMaskRun28B7X4Closed2752
import Uniform2754PairedLowMaskRun28B7X6Closed2752
import Uniform2754PairedLowMaskRun28B7X8Closed2752
import Uniform2754PairedLowMaskRun28B6X0Closed2752
import Uniform2754PairedLowMaskRun28B6X1Closed2752
import Uniform2754PairedLowMaskRun28B6X2Closed2752
import Uniform2754PairedLowMaskRun28B6X4Closed2752
import Uniform2754PairedLowMaskRun28B6X5Closed2752
import Uniform2754PairedLowMaskRun28B6X7Closed2752
import Uniform2754PairedLowMaskRun28B5X0Closed2752
import Uniform2754PairedLowMaskRun28B5X1Closed2752
import Uniform2754PairedLowMaskRun28B5X2Closed2752
import Uniform2754PairedLowMaskRun28B5X4Closed2752
import Uniform2754PairedLowMaskRun28B5X5Closed2752
import Uniform2754PairedLowMaskRun28B5X6Closed2752
import Uniform2754PairedLowMaskRun28B5X7Closed2752
import Uniform2754PairedLowMaskRun28B5X8Closed2752
import Uniform2754PairedLowMaskRun28B4X0Closed2752
import Uniform2754PairedLowMaskRun28B4X1Closed2752
import Uniform2754PairedLowMaskRun28B4X2Closed2752
import Uniform2754PairedLowMaskRun28B4X4Closed2752
import Uniform2754PairedLowMaskRun28B4X5Closed2752
import Uniform2754PairedLowMaskRun28B4X6Closed2752
import Uniform2754PairedLowMaskRun28B4X7Closed2752
import Uniform2754PairedLowMaskRun28B4X8Closed2752
import Uniform2754PairedLowMaskRun28B3X0Closed2752
import Uniform2754PairedLowMaskRun28B3X2Closed2752
import Uniform2754PairedLowMaskRun28B3X4Closed2752
import Uniform2754PairedLowMaskRun28B3X6Closed2752
import Uniform2754PairedLowMaskRun28B3X8Closed2752
import Uniform2754PairedLowMaskRun28B2X0Closed2752
import Uniform2754PairedLowMaskRun28B2X4Closed2752
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace MaskRun28B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 1) result := by
  refine layerLe (q:=28) (D:=9) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun28B10
namespace MaskRun28B9
def schedule := slot MaskRun28B10.schedule 9 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 2) result := by
  refine layerLe (q:=28) (D:=9) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B10.schedule) (by decide) MaskRun28B10.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.checked (by decide) (by decide) (fun _ => MaskRun28B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun28B9
namespace MaskRun28B8
def schedule := slot MaskRun28B9.schedule 8 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 3) result := by
  refine layerLe (q:=28) (D:=9) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B9.schedule) (by decide) MaskRun28B9.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B9.at8 (by decide) (by decide) (fun _ => MaskRun28B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun28B8
namespace MaskRun28B7
def schedule := slot MaskRun28B8.schedule 7 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 4) result := by
  refine layerLe (q:=28) (D:=9) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B8.schedule) (by decide) MaskRun28B8.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.checked (by decide) (by decide) (fun _ => MaskRun28B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  by_cases h6 : i.val < 8
  · exact cut part6 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end MaskRun28B7
namespace MaskRun28B6
def schedule := slot MaskRun28B7.schedule 6 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 5) result := by
  refine layerLe (q:=28) (D:=9) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B7.schedule) (by decide) MaskRun28B7.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at6 (by decide) (by decide) (fun _ => MaskRun28B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 7
  · exact cut part5 _ (by omega) (by omega)
  exact cut part7 _ (by omega) (by omega)
#print axioms below
end MaskRun28B6
namespace MaskRun28B5
def schedule := slot MaskRun28B6.schedule 5 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 6) result := by
  refine layerLe (q:=28) (D:=9) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B6.schedule) (by decide) MaskRun28B6.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at5 (by decide) (by decide) (fun _ => MaskRun28B6.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 6
  · exact cut part5 _ (by omega) (by omega)
  by_cases h6 : i.val < 7
  · exact cut part6 _ (by omega) (by omega)
  by_cases h7 : i.val < 8
  · exact cut part7 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end MaskRun28B5
namespace MaskRun28B4
def schedule := slot MaskRun28B5.schedule 4 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 7) result := by
  refine layerLe (q:=28) (D:=9) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B5.schedule) (by decide) MaskRun28B5.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at4 (by decide) (by decide) (fun _ => MaskRun28B5.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 6
  · exact cut part5 _ (by omega) (by omega)
  by_cases h6 : i.val < 7
  · exact cut part6 _ (by omega) (by omega)
  by_cases h7 : i.val < 8
  · exact cut part7 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end MaskRun28B4
namespace MaskRun28B3
def schedule := slot MaskRun28B4.schedule 3 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 8) result := by
  refine layerLe (q:=28) (D:=9) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B4.schedule) (by decide) MaskRun28B4.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at3 (by decide) (by decide) (fun _ => MaskRun28B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  by_cases h6 : i.val < 8
  · exact cut part6 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end MaskRun28B3
namespace MaskRun28B2
def schedule := slot MaskRun28B3.schedule 2 offers
theorem bounded : Bounded result 28 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 28 9 9) result := by
  refine layerLe (q:=28) (D:=9) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun28B3.schedule) (by decide) MaskRun28B3.below
    (trimLe (q:=28) (D:=9) (B:=source) ClosedProfile28B7.at2 (by decide) (by decide) (fun _ => MaskRun28B3.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end MaskRun28B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.MaskReplay
open _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun28B2
theorem replay28 : ReplayBound 28 := by
  refine ⟨9,_root_.Alias29.PairLite.Tape.P1.Compact.MaskRun28B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun28B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun28B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.MaskReplay
