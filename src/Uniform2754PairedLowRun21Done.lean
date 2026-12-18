import Uniform2754PairedLowTrimEq
import Uniform2754PairedLowRaisedPrice
import Uniform2754PairedLowCut
import Uniform2754PairedLowProfile28B9OK
import Uniform2754PairedLowProfile28B7OK
import Uniform2754PairedLowRun21B2Open
import Uniform2754PairedLowRun21B10X0
import Uniform2754PairedLowRun21B10X3
import Uniform2754PairedLowRun21B9X0
import Uniform2754PairedLowRun21B9X2
import Uniform2754PairedLowRun21B9X6
import Uniform2754PairedLowRun21B8X0
import Uniform2754PairedLowRun21B8X1
import Uniform2754PairedLowRun21B8X3
import Uniform2754PairedLowRun21B8X6
import Uniform2754PairedLowRun21B7X0
import Uniform2754PairedLowRun21B7X1
import Uniform2754PairedLowRun21B7X3
import Uniform2754PairedLowRun21B7X5
import Uniform2754PairedLowRun21B6X0
import Uniform2754PairedLowRun21B6X1
import Uniform2754PairedLowRun21B6X2
import Uniform2754PairedLowRun21B6X4
import Uniform2754PairedLowRun21B6X6
import Uniform2754PairedLowRun21B5X0
import Uniform2754PairedLowRun21B5X1
import Uniform2754PairedLowRun21B5X2
import Uniform2754PairedLowRun21B5X4
import Uniform2754PairedLowRun21B5X5
import Uniform2754PairedLowRun21B5X7
import Uniform2754PairedLowRun21B4X0
import Uniform2754PairedLowRun21B4X1
import Uniform2754PairedLowRun21B4X2
import Uniform2754PairedLowRun21B4X4
import Uniform2754PairedLowRun21B4X5
import Uniform2754PairedLowRun21B4X7
import Uniform2754PairedLowRun21B3X0
import Uniform2754PairedLowRun21B3X2
import Uniform2754PairedLowRun21B3X4
import Uniform2754PairedLowRun21B3X6
import Uniform2754PairedLowRun21B2X0
namespace Alias29.PairLite.Tape.P1.Compact
set_option maxRecDepth 66000
set_option maxHeartbeats 5000000
namespace Run21B10
def schedule := slot beginPlan 10 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 1) result := by
  refine layerLe (q:=21) (D:=8) (m:=0) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=beginPlan) (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B9.at10 (by decide) (by decide) (fun h => False.elim (h rfl))) ?_ broadOK
  intro i
  by_cases h0 : i.val < 3
  · exact cut part0 _ (by omega) (by omega)
  exact cut part3 _ (by omega) (by omega)
end Run21B10
namespace Run21B9
def schedule := slot Run21B10.schedule 9 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 2) result := by
  refine layerLe (q:=21) (D:=8) (m:=1) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B10.schedule) (by decide) Run21B10.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B9.checked (by decide) (by decide) (fun _ => Run21B10.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 6
  · exact cut part2 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run21B9
namespace Run21B8
def schedule := slot Run21B9.schedule 8 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 3) result := by
  refine layerLe (q:=21) (D:=8) (m:=2) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B9.schedule) (by decide) Run21B9.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B9.at8 (by decide) (by decide) (fun _ => Run21B9.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 6
  · exact cut part3 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run21B8
namespace Run21B7
def schedule := slot Run21B8.schedule 7 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 4) result := by
  refine layerLe (q:=21) (D:=8) (m:=3) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B8.schedule) (by decide) Run21B8.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.checked (by decide) (by decide) (fun _ => Run21B8.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 3
  · exact cut part1 _ (by omega) (by omega)
  by_cases h3 : i.val < 5
  · exact cut part3 _ (by omega) (by omega)
  exact cut part5 _ (by omega) (by omega)
end Run21B7
namespace Run21B6
def schedule := slot Run21B7.schedule 6 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 5) result := by
  refine layerLe (q:=21) (D:=8) (m:=4) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B7.schedule) (by decide) Run21B7.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.at6 (by decide) (by decide) (fun _ => Run21B7.bounded)) ?_ broadOK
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
end Run21B6
namespace Run21B5
def schedule := slot Run21B6.schedule 5 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 6) result := by
  refine layerLe (q:=21) (D:=8) (m:=5) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B6.schedule) (by decide) Run21B6.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.at5 (by decide) (by decide) (fun _ => Run21B6.bounded)) ?_ broadOK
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
end Run21B5
namespace Run21B4
def schedule := slot Run21B5.schedule 4 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 7) result := by
  refine layerLe (q:=21) (D:=8) (m:=6) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B5.schedule) (by decide) Run21B5.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.at4 (by decide) (by decide) (fun _ => Run21B5.bounded)) ?_ broadOK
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
end Run21B4
namespace Run21B3
def schedule := slot Run21B4.schedule 3 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 8) result := by
  refine layerLe (q:=21) (D:=8) (m:=7) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B4.schedule) (by decide) Run21B4.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.at3 (by decide) (by decide) (fun _ => Run21B4.bounded)) ?_ broadOK
  intro i
  by_cases h0 : i.val < 2
  · exact cut part0 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 6
  · exact cut part4 _ (by omega) (by omega)
  exact cut part6 _ (by omega) (by omega)
end Run21B3
namespace Run21B2
def schedule := slot Run21B3.schedule 2 offers
theorem bounded : Bounded result 21 :=
  layerBound _ _ _ _ (coherentOfCheck digits)
theorem below : Below (play schedule 21 8 9) result := by
  refine layerLe (q:=21) (D:=8) (m:=8) (V:=enormous) (B:=source)
    (E:=raw) (C:=offers) (K:=Run21B3.schedule) (by decide) Run21B3.below
    (trimLe (q:=21) (D:=8) (B:=source) Profile28B7.at2 (by decide) (by decide) (fun _ => Run21B3.bounded)) ?_ broadOK
  intro i
  exact cut part0 _ (by omega) (by omega)
end Run21B2
end Alias29.PairLite.Tape.P1.Compact
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open _root_.Alias29.PairLite.Tape.P1.Compact.Run21B2
theorem replay21 : ReplayBound 21 := by
  refine ⟨8,_root_.Alias29.PairLite.Tape.P1.Compact.Run21B2.result,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run21B2.schedule,
    _root_.Alias29.PairLite.Tape.P1.Compact.Run21B2.below,?_⟩
  intro k
  fin_cases k
  · exact at16
  · exact at32
  · exact at64
#print axioms replay21
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
