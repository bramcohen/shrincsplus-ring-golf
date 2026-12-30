import Uniform2754PairedLowCompactEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile17B9OKClosed2752
import Uniform2754PairedLowProfile17B7OKClosed2752
import Uniform2754PairedLowMaskRun17B2OpenClosed2752
import Uniform2754PairedLowMaskRun17B10WClosed2752
import Uniform2754PairedLowMaskRun17B10X0Closed2752
import Uniform2754PairedLowMaskRun17B10X4Closed2752
import Uniform2754PairedLowMaskRun17B9WClosed2752
import Uniform2754PairedLowMaskRun17B9X0Closed2752
import Uniform2754PairedLowMaskRun17B9X3Closed2752
import Uniform2754PairedLowMaskRun17B8WClosed2752
import Uniform2754PairedLowMaskRun17B8X0Closed2752
import Uniform2754PairedLowMaskRun17B8X2Closed2752
import Uniform2754PairedLowMaskRun17B8X6Closed2752
import Uniform2754PairedLowMaskRun17B7WClosed2752
import Uniform2754PairedLowMaskRun17B7X0Closed2752
import Uniform2754PairedLowMaskRun17B7X1Closed2752
import Uniform2754PairedLowMaskRun17B7X3Closed2752
import Uniform2754PairedLowMaskRun17B7X6Closed2752
import Uniform2754PairedLowMaskRun17B6WClosed2752
import Uniform2754PairedLowMaskRun17B6X0Closed2752
import Uniform2754PairedLowMaskRun17B6X1Closed2752
import Uniform2754PairedLowMaskRun17B6X3Closed2752
import Uniform2754PairedLowMaskRun17B6X6Closed2752
import Uniform2754PairedLowMaskRun17B5WClosed2752
import Uniform2754PairedLowMaskRun17B5X0Closed2752
import Uniform2754PairedLowMaskRun17B5X1Closed2752
import Uniform2754PairedLowMaskRun17B5X2Closed2752
import Uniform2754PairedLowMaskRun17B5X4Closed2752
import Uniform2754PairedLowMaskRun17B5X6Closed2752
import Uniform2754PairedLowMaskRun17B4WClosed2752
import Uniform2754PairedLowMaskRun17B4X0Closed2752
import Uniform2754PairedLowMaskRun17B4X1Closed2752
import Uniform2754PairedLowMaskRun17B4X2Closed2752
import Uniform2754PairedLowMaskRun17B4X4Closed2752
import Uniform2754PairedLowMaskRun17B4X6Closed2752
import Uniform2754PairedLowMaskRun17B3WClosed2752
import Uniform2754PairedLowMaskRun17B3X0Closed2752
import Uniform2754PairedLowMaskRun17B3X2Closed2752
import Uniform2754PairedLowMaskRun17B3X5Closed2752
import Uniform2754PairedLowMaskRun17B3X8Closed2752
import Uniform2754PairedLowMaskRun17B2WClosed2752
import Uniform2754PairedLowMaskRun17B2X0Closed2752
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace MaskRun17B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 1) result := by
  refine layerLe (q:=17) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms below
end MaskRun17B10
namespace MaskRun17B9
def schedule := slot MaskRun17B10.schedule 9 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 2) result := by
  refine layerLe (q:=17) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B10.schedule) (by decide) MaskRun17B10.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B9.checked (by decide) (by decide) (fun _ => MaskRun17B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
#print axioms below
end MaskRun17B9
namespace MaskRun17B8
def schedule := slot MaskRun17B9.schedule 8 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 3) result := by
  refine layerLe (q:=17) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B9.schedule) (by decide) MaskRun17B9.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B9.at8 (by decide) (by decide) (fun _ => MaskRun17B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun17B8
namespace MaskRun17B7
def schedule := slot MaskRun17B8.schedule 7 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 4) result := by
  refine layerLe (q:=17) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B8.schedule) (by decide) MaskRun17B8.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.checked (by decide) (by decide) (fun _ => MaskRun17B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun17B7
namespace MaskRun17B6
def schedule := slot MaskRun17B7.schedule 6 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 5) result := by
  refine layerLe (q:=17) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B7.schedule) (by decide) MaskRun17B7.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.at6 (by decide) (by decide) (fun _ => MaskRun17B7.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
#print axioms below
end MaskRun17B6
namespace MaskRun17B5
def schedule := slot MaskRun17B6.schedule 5 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 6) result := by
  refine layerLe (q:=17) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B6.schedule) (by decide) MaskRun17B6.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.at5 (by decide) (by decide) (fun _ => MaskRun17B6.bounded)) ?_ broadOK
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
end MaskRun17B5
namespace MaskRun17B4
def schedule := slot MaskRun17B5.schedule 4 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 7) result := by
  refine layerLe (q:=17) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B5.schedule) (by decide) MaskRun17B5.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.at4 (by decide) (by decide) (fun _ => MaskRun17B5.bounded)) ?_ broadOK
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
end MaskRun17B4
namespace MaskRun17B3
def schedule := slot MaskRun17B4.schedule 3 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 8) result := by
  refine layerLe (q:=17) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B4.schedule) (by decide) MaskRun17B4.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.at3 (by decide) (by decide) (fun _ => MaskRun17B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 5
  · exact cut part2 _ (by omega) (by omega)
  by_cases h5 : i.val < 8
  · exact cut part5 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms below
end MaskRun17B3
namespace MaskRun17B2
def schedule := slot MaskRun17B3.schedule 2 offers
theorem bounded : Bounded result 17 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
#print axioms bounded
theorem below : Below (play schedule 17 8 9) result := by
  refine layerLe (q:=17) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=MaskRun17B3.schedule) (by decide) MaskRun17B3.below
    (stageLe (q:=17) (D:=8) (B:=source) ClosedProfile17B7.at2 (by decide) (by decide) (fun _ => MaskRun17B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
#print axioms below
end MaskRun17B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.MaskReplay
open _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun17B2
theorem replay17 : ReplayBound 17 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.MaskRun17B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun17B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.MaskRun17B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay17
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow.MaskReplay
